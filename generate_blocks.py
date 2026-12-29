#!/usr/bin/env python3
# Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
"""Regenerate the 512 omitted blocks in isolation. Never replace a differing file."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root=Path(__file__).resolve().parent
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def require(ok,where):
    if not ok: raise ValueError(where)
def run():
    data=root/'original'
    base=root/'Proofs'/'Foundations'/'LongDP.lean'
    output=root/'Proofs'/'Generated'
    manifest=json.loads((data/'inventory.json').read_text())
    require(len(manifest['batches'])==512 and len(manifest['leaves'])==2573,'unexpected inventory')
    require(sha(data/'certificate.json')==manifest['certificate']=='4634a1ab12975e62f68d3b737bf26834effc8f892a381ed59610c53c506f83eb','input')
    require(sha(data/'check.py')==manifest['checker'] and sha(base)==manifest['base'],'dependency hashes')
    with tempfile.TemporaryDirectory(dir=root) as temp:
        t=Path(temp)
        for f in ['certificate.json','check.py','generate.py','audit_inputs.py']:
            shutil.copyfile(data/f,t/f)
        shutil.copyfile(base,t/'LongDP.lean')
        subprocess.run([sys.executable,'-B','generate.py'],cwd=t,check=True)
        require(sha(t/'inventory.json')==sha(data/'inventory.json'),'inventory drift')
        subprocess.run([sys.executable,'-B','audit_inputs.py'],cwd=t,check=True)
        require(json.loads((t/'inputs-audit.json').read_text())==json.loads((data/'inputs-audit.json').read_text()),'input audit')
        files=[]
        output.mkdir(exist_ok=True)
        for entry in manifest['batches']:
            name=entry['module']+'.lean'
            require(Path(name).name==name and name.startswith('Block'),name)
            require(sha(t/name)==entry['sha'],name)
            if (output/name).exists():
                require(sha(output/name)==entry['sha'],'local changes in '+name)
            else:files.append(name)
        for name in files:(t/name).rename(output/name)
    print('All 512 regenerated Lean blocks match the checked sources byte for byte.')
if __name__=='__main__':run()
