# David Aldous (Berkeley), with Lando

| Question | Answer |
|---|---|
| Open problem 2.3 on his list: is there an exponent in the stretch-length tradeoff for road networks, and what is it? | Yes, 3/4, for random and for worst-case cities |

Manuscript: [stretch_length_exponent.pdf](stretch_length_exponent.pdf) (LaTeX in `source/`).


[Canonical manuscript](BE-ALD-01.pdf) ([TeX](BE-ALD-01.tex)); original PDF and source preserved.

## Formal verification and scope

Written exponent 3/4 in the Steiner road-network model; random-case upper bound credited. Audited boundary overlap corrected to 64, conservative explicit asymptotic bounds added in canonical A4; sharp optimal constants/all-range broader question remains incomplete. Three fresh strict and independently kernel-checked Std modules (13 reports) cover exact weighted charging, dyadic/coarsening arithmetic and finite geometry counts. Full real geometry and asymptotic formalization remain pending.

[Lean support](BE-ALD-01-Strict-Support.zip) · [Canonical archive and originals](BE-ALD-01-Canonical.zip).
