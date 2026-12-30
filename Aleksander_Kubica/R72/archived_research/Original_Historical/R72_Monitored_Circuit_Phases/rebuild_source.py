#!/usr/bin/env python3
"""Rebuild the reconstructed (not lost original) V12 source from preserved V6 and supplements."""
from pathlib import Path
import hashlib, json, subprocess, tempfile, sys
root=Path(__file__).resolve().parent
recipe=json.loads((root/'reconstruction_recipe.json').read_text())
def digest(s): return hashlib.sha256(s.encode('utf-8')).hexdigest()
def apply_patch(source, patch):
    if not patch: return source
    with tempfile.TemporaryDirectory() as tmp:
        f=Path(tmp)/'text.tex'; f.write_text(source,encoding='utf-8')
        subprocess.run(['patch','--batch','--silent','--no-backup-if-mismatch',str(f)],input=patch,text=True,check=True)
        return f.read_text(encoding='utf-8')
base=(root/'v6_original/Monitored_Circuit_Phases_v6.tex').read_text(encoding='utf-8')
assert digest(base)==recipe['base_sha256'],'V6 source differs'
body,bib=base.split('\\begin{thebibliography}{99}',1)
parts=[apply_patch(body,recipe['prefix_patch'])]
for record in recipe['sections']:
    s=(root/'supplements'/record['name']).read_text(encoding='utf-8')
    assert digest(s)==record['sha256'],f"Supplement differs: {record['name']}"
    parts.append(apply_patch(s,record['patch']))
    parts.append(record['after'])
parts.append('\\begin{thebibliography}{99}'+bib)
result=''.join(parts)
assert digest(result)==recipe['final_sha256'],'Final reconstructed source hash differs'
out=Path(sys.argv[1]) if len(sys.argv)>1 else root/'Monitored_Circuit_Phases_v12_Reconstructed.tex'
out.write_text(result,encoding='utf-8')
print('EXACT RECONSTRUCTED SOURCE SHA256',digest(result))
