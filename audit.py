# Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
"""Audit the archived verification records using only the Python standard library."""
from collections import Counter
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPORTS = ROOT / 'reports'
CERT = REPORTS
KERNELS = {'Lean default', 'Lean paranoid', 'lean4lean', 'con-ron', 'con-leche', 'nanoda'}
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
INPUT = '4634a1ab12975e62f68d3b737bf26834effc8f892a381ed59610c53c506f83eb'


def require(ok, label):
    if not ok:
        raise ValueError(str(label))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def verify_report(path):
    data = read(path)
    r = data['report']
    require(data['judgement'] == 'accepted' and data['sandboxed'] is True, path)
    ks = r['kernel_reports']
    require(set(ks) == KERNELS and all(v['judgement'] == 'success' for v in ks.values()), path)
    require(r['check_axioms']['judgement'] == 'success', path)
    if path.name == 'comparison.json':
        require(r['compare_statements']['judgement'] == 'success', path)
        cfg = read(path.with_name('config.json'))
        require(r['config'] == cfg and set(cfg['permitted_axioms']) == AXIOMS, path)
    else:
        text = r['check_axioms']['output']['str']['string']
        require(text.startswith('Uses axioms: ') and set(text[13:].split(', ')) <= AXIOMS, path)


def verify():
    index = ROOT / 'SHA256SUMS'
    lines = [line.split('  ', 1) for line in index.read_text().splitlines()]
    for expected, name in lines:
        p = (ROOT / name).resolve()
        require(p.is_relative_to(ROOT) and digest(p) == expected, name)

    summary = read(CERT / 'REPORT.json')
    require(summary['finished'] and not summary['issues'] and summary['whole_export_accepted']
            and summary['audit_state'] == 'checks_finished' and summary['inventory_match']
            and summary['input_audit'] == 'matched' and summary['compiled'] == summary['planned'] == 966, 'summary')
    checks = list(REPORTS.rglob('check.json'))
    comparisons = list(REPORTS.rglob('comparison.json'))
    require(len(checks) == 619 and len(comparisons) == 8, 'report counts')
    for path in checks + comparisons:
        verify_report(path)

    analytical = ROOT / 'replay/analytical'
    cfg = read(analytical / 'config.json')
    require(cfg == read(REPORTS / 'config.json'), 'analytical configuration')
    require(cfg['solution_module'] == 'LiteratureChecked' and cfg['theorem_names'] == [
        'Frankl.Literature.V3.discharge_' + suffix
        for suffix in ('seven', 'main', 'margin', 'padding')
    ], 'analytical targets')
    row_c = ROOT / 'replay/stronger_c'
    for f in ('check.json', 'comparison.json'):
        verify_report(row_c / f)
    require(read(row_c / 'config.json')['theorem_names'] == [
        'Frankl.Literature.LongAudit.' + name for name in
        ('tableC_five_over_thirty_six', 'weighted_tableC', 'tableC_aggregation')
    ], 'sharper row C targets')

    final = CERT / 'checks' / 'final'
    for tag, names in [('six_exact', ['LongCertificateAudit.checked']),
                       ('long_results', ['Frankl.Literature.longMain', 'Frankl.Literature.longMargin',
                                         'Frankl.Literature.longPadding'])]:
        require(read(final / tag / 'config.json')['theorem_names'] == names, tag)
        require('section8_sixCovered' in (final / tag / 'Solution.lean').read_text(), tag)
    groups = read(CERT / 'control' / 'parallel.json')
    require(not groups['pending'] and not groups['failed'] and not groups['jobs']
            and len(groups['completed']) == groups['queue_size'] == 99, 'parallel runs')
    declarations = []
    for group, expected in groups['completed'].items():
        folder = final / ('parallel' + group)
        done = read(folder / 'done.json')
        require(done['tag'] == group and digest(folder / 'check.json') == done['report'] == expected, group)
        declarations.extend(done['names'])
    require(len(declarations) == len(set(declarations)) == 474, 'additional declarations')

    base = ROOT / 'original'
    audit = read(base / 'inputs-audit.json')
    inv = read(base / 'inventory.json')
    source = read(CERT / 'control' / 'source-check.json')
    require(audit['certificate'] == inv['certificate'] == source['inputs'] == INPUT, 'certificate digest')
    require(audit['inventory'] == digest(base / 'inventory.json'), 'inventory digest')
    require(len(inv['batches']) == 512 and len(inv['rows']) == audit['rows'] == 58, 'inventory size')
    require(digest(base/'certificate.json') == INPUT and digest(base/'check.py') == inv['checker'], 'input files')
    proofs = ROOT / 'Proofs'
    modules = {}
    for path in proofs.rglob('*.lean'):
        require(path.stem not in modules, f'Duplicate module {path.stem}')
        modules[path.stem] = path
    alternative = set((proofs / 'Analytical').rglob('*.lean'))
    require(len(alternative) == 177, 'analytical sources')
    require(modules['LiteratureChecked'] in alternative, 'analytical entry point')
    for f in alternative:
        for line in f.read_text().splitlines():
            if line.startswith('import '):
                mod = line.split()[1]
                require(mod in modules or mod.split('.')[0] in ('Init', 'Lean', 'Mathlib'),
                        f'Missing dependency in {f.name}: {mod}')
    compiled = read(ROOT / 'replay/compiled-sources.json')
    require(len(compiled)==966, 'compiled count')
    for name,value in compiled.items():
        require(name in modules and digest(modules[name]) == value, name)
    for tag in ['dp_exact','six_exact','long_results']:
        for f in ['Challenge.lean','Solution.lean','config.json']:
            require(digest(ROOT/'replay'/tag/f)==digest(final/tag/f),tag)
    present = {p.stem for p in (proofs / 'Generated').glob('Block*.lean')}
    require(not present or present == {b['module'] for b in inv['batches']}, 'partial block set')
    ids = []
    for batch in inv['batches']:
        folder = CERT / 'checks' / 'tables' / batch['module']
        block = read(folder / 'report.json')
        require(batch['keys'] == block['keys'] and batch['sha'] == block['source']
                and digest(folder / 'check.json') == block['check'], folder)
        generated = proofs / 'Generated' / (batch['module'] + '.lean')
        if generated.exists():require(digest(generated)==batch['sha'],generated)
        ids.extend(block['keys'])
    require(len(set(ids)) == len(ids) == summary['scaled_leaves'] == audit['leaves'] == 2573, 'leaf count')
    require(Counter(ids) == Counter(v['key'] for v in inv['leaves']), 'leaf inventory')
    require(Counter(v['row'] for v in inv['leaves']) == source['groups'], 'range counts')
    require(Counter(k[0] for k in ids) == summary['matrix_checks']['per_table'], 'table counts')
    print('Analytical sources and four-target configuration passed.')
    print('Sharper row C passed: three targets, six checkers and statement comparison.')
    print('Archived reports passed: 619 proof checks, 8 statement comparisons, 99 groups, 512 blocks, 2573 leaves.')


if __name__ == '__main__':
    verify()
