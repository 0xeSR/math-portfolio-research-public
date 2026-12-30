"""Compare Lean's module and whole-source reports, including the selected types."""
from pathlib import Path
import argparse
import hashlib
import re
import sys
import audit

def dependencies(log):
    if re.search(r"error:|error\(|sorryAx|uses 'sorry'", log):
        sys.exit("A Lean error or unfinished proof was found.")
    result = {}
    for name, body in re.findall(
            r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log):
        deps = frozenset(w.strip() for w in body.split(',') if w.strip())
        if deps - {'propext', 'Classical.choice', 'Quot.sound'}:
            sys.exit("Unexpected dependency for " + name)
        if result.setdefault(name, deps) != deps:
            sys.exit("Conflicting dependency reports for " + name)
    return result

def signatures(log):
    first = 'Gilbert.' + audit.CLAIMS[0][0]
    start = log.rfind('\n' + first)
    if start < 0:
        sys.exit("No selected statements in report.")
    block = log[start:]
    expected = [item for group in audit.CLAIMS for item in group]
    found = re.findall(r'^Gilbert\.([A-Za-z0-9_]+\.[A-Za-z0-9_]+)', block, re.M)
    if found != expected:
        sys.exit("Missing, unordered or duplicate theorem statements.")
    return ' '.join(block.split())

def sources():
    manifest = {}
    for line in Path('logs/sources.sha256').read_text().splitlines():
        checksum, fname = line.split('  ', 1)
        if fname in manifest:
            sys.exit('Duplicate source entry ' + fname)
        manifest[fname] = checksum
    actual = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in Path('.').glob('*.lean')}
    if actual != manifest or Path('Audit.lean').read_text() != audit.generate():
        sys.exit("The source files and audit do not match the manifest.")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-log', type=Path, default=Path('logs/one_pass.txt'))
    args = parser.parse_args()
    sources()
    modules = Path('logs/Audit.txt').read_text()
    merged = args.source_log.read_text()
    decls = audit.declarations()
    a, b = dependencies(modules), dependencies(merged)
    if a.keys() != decls.keys() or b != a:
        sys.exit("The proof lists or their axiom sets differ.")
    if signatures(modules) != signatures(merged):
        sys.exit("The selected statements differ.")
    print('PASS source manifest and generated audit.')
    print('PASS identical transitive axiom sets for all', len(a), 'proofs.')
    print('PASS matching signatures for', sum(map(len, audit.CLAIMS)), 'selected statements.')

if __name__ == '__main__':
    main()
