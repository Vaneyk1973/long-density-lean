# Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
"""List the six proof steps in the pinned leanexport 3.1 solution."""
import json
from pathlib import Path
import sys

STEPS = {
    'A': 'long_analytic_table_a_tail_and_covered_of_all_ordered_trial_blocks',
    'B': 'long_analytical_table_b_tail',
    'C': 'long_analytic_table_c_full_cap_and_covered',
    'D': 'long_table_d_two_analytic_bit_sum_caps',
    'E': 'long_analytic_table_e_caps_and_e_c_residual_tails',
    'G': 'long_analytic_table_g_full_cap',
}


def theorem_names(path):
    names = {0: ''}
    with path.open('rb') as stream:
        for line in stream:
            # The pinned NDJSON exporter puts "in" or "thm" first in these records.
            if not line.startswith((b'{"in":', b'{"thm":')):
                continue
            obj = json.loads(line)
            if 'thm' in obj:
                yield names[obj['thm']['name']]
            else:
                key = 'str' if 'str' in obj else 'num'
                part = obj[key]
                prefix = names[part['pre']]
                names[obj['in']] = (prefix + '.' if prefix else '') + str(part['i'] if key == 'num' else part['str'])


if __name__ == '__main__':
    found = set(theorem_names(Path(sys.argv[1])))
    for label, name in STEPS.items():
        full = 'Frankl.Literature.' + name
        if full not in found:
            raise SystemExit(f'Expected theorem missing: {full}')
        print(label, full)
