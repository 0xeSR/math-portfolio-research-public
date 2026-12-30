# K154/K155/K156 proof supplements, December 30

Read THERMODYNAMIC_PROOFS.md. The mathematical statements are effective pressure formulas, not closed-form formulas; they are not a universal arbitrary-lattice solution. K155 covers mixed trimers and bent-only; STRAIGHT_ONLY_OBSTRUCTION.md proves that sublinear repairs cannot work for all straight-only patches (the straight-only pressure remains unresolved). K154 and K155 remain scoped answers rather than universal arbitrary-lattice or closed-form solutions. K154 prior effective entropy work is credited to Friedland–Peled; K156 computations are credited as standard or to Abért–Csikvári–Hubai.

Verification:
- Python 3 stdlib: run `python check_certificates.py`, `python construct_frame.py`, `python dimer_cap.py`; these independently verify physical tile witnesses/automata, 900 assembled tilings and 2,046 symmetric cap instances respectively. The Bent9 certificate can be checked with `check_certificates.verify_partition(json.load(open('bent9.json')), [(x,y) for y in range(9) for x in range(9)], set(range(81)), True)`.
- Lean 4.37.0: set LEAN_PATH=. then run:
  - `lean --trust=0 -o TrimerFrameBase.olean TrimerFrameBase.lean`
  - `lean --trust=0 -o TrimerFrameMixed.olean TrimerFrameMixed.lean`
  - `lean --trust=0 -o TrimerFrameBent.olean TrimerFrameBent.lean`
  - `lean --trust=0 -o Bent9.olean Bent9.lean`
  - `leanchecker TrimerFrameMixed && leanchecker TrimerFrameBent && leanchecker Bent9`
All commands passed. Lean checks are finite exact certificates; large-scale mathematical assembly and pressure inequalities are written proofs. A separate AI-assisted source-level written review passed; see K154_K155_independent_review.md and the independent physical assembly recheck. These proofs and verification materials were developed with AI assistance and are not specialist peer review. K156 is superseded by the new general periodic-network edition.
