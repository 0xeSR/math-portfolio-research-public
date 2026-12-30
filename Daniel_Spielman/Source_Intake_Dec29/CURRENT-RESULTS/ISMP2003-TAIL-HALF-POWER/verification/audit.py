"""Reject proof placeholders or new project axioms in the delivered import closure."""
import re, pathlib
root=pathlib.Path(__file__).resolve().parent.parent
files=list((root/'source').glob('*.lean'))
allowed={'propext','Classical.choice','choice','Quot.sound'}
for f in files:
    # Comments are not definitions and #print axioms is intentional.
    text=f.read_text();prev=None
    while text!=prev:
        prev=text;text=re.sub(r'/-(?:(?!/-|-/)[\s\S])*?-/','',text)
    text=re.sub(r'--[^\n]*','',text)
    if re.search(r'\b(sorry|admit|axiom|native_decide)\b',text):
        raise SystemExit('Unpermitted declaration/tactic in '+f.name)
logs=root/'verification'/'clean-replay'
for f in files:
    if not (logs/(f.stem+'.log')).is_file(): raise SystemExit('Missing fresh replay log for '+f.name)
for f in logs.glob('*.log'):
    s=f.read_text()
    if re.search(r'\bsorryAx\b|error[:(]|declaration uses .sorry.',s):
        raise SystemExit('Failed check: '+f.name)
    for name,axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s):
        extra={w.strip() for w in axioms.split(',') if w.strip()}-allowed
        if extra: raise SystemExit(f'Unexpected axioms {extra} for {name}')
main=(logs/'LPVerifiedEndpoint.log').read_text()
for n in ['sourceEvent_measurable','verified_gaussian_source']:
    assert re.search(rf"'LPLine\.{n}' depends on axioms:\s*\[([^\]]*)\]",main), f'Missing endpoint audit: {n}'
print(f'PASS | {len(files)} sources | no local axioms or proof placeholders | endpoint logical axioms: propext, Classical.choice, Quot.sound')
