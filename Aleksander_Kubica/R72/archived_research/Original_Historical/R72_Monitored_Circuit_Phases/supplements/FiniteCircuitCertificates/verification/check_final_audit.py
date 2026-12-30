"""Check current canonical strict and independent kernel replay coverage."""
import re
from pathlib import Path
D=Path(__file__).resolve().parent.parent; V=D/'verification'; files=sorted((D/'lean').glob('*.lean'))
expected=[n for p in files for n in re.findall(r'^#print axioms (\w+)',p.read_text(),re.M)]
s=(V/'axiom-audit.log').read_text()
entries=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$",s,re.M)
empty=re.findall(r"^'([^']+)' does not depend on any axioms$",s,re.M)
actual=[n.rsplit('.',1)[-1] for n,_ in entries]+[n.rsplit('.',1)[-1] for n in empty]
assert len(actual)==len(set(actual))==len(expected)==len(set(expected)),(len(actual),len(expected))
assert set(actual)==set(expected)
assert 'sorryAx' not in s and 'error:' not in s
for _,ax in entries:assert not ({a.strip() for a in ax.split(',') if a.strip()}-{'propext','Classical.choice','Quot.sound'})
kern=re.findall(r'^replaying (\w+)$',(V/'kernel-replay.log').read_text(),re.M)
assert len(kern)==len(set(kern))==len(files)
assert set(kern)=={p.stem for p in files}
succ=set(re.findall(r'^(\w+) strict=0 kernel=0$',(V/'final-resume-success.log').read_text(),re.M))
assert succ=={'AllQubitTagMasks','PairExpansion','ShardExpansion','TagScalarBounds','V8ScalarBounds'}
gen=sum(p.read_text().count('#print axioms ') for p in files if p.name.startswith('TagMask'))
print(f'PASS: {len(expected)} declarations use only standard Lean axioms; {gen} generated mask transcript checks + {len(expected)-gen} other supporting declarations; all {len(files)} strict module and separate kernel replays.')
