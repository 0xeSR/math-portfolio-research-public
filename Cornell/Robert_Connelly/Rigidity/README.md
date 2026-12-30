# Robert Connelly (Cornell) and coauthors

| Question | Answer |
|---|---|
| Thoughts on globally rigid tensegrities (2009), Question 3: which two edges can be the only struts? | Exactly those with a condition on two pairs of disjoint paths |
| Question 4: can the edges of any triangle be the only struts? | Yes, always. But sign-preserving edge additions/splittings with strict planar equilibrium cannot always reach it, even allowing temporary triangle removal |
| arXiv 2409.09465, Question 4.2: a strictly convex realisation of the braced octagon that is not globally rigid? | Yes, with integer coordinates |
| Question 4.3: is each such realisation an average? | No |
| Question 4.7: a braced polygon that is generically rigid but flexible? | Yes, a strictly convex octagon |
| arXiv 2206.07165, Question 8.2: does local rigidity imply second-order rigidity? | No |
| Question 8.3: do local maxima always have 3n-m-3 disks of radius 1? | No |
| arXiv 1809.02006, Question 5.5: do the results hold without the packing condition? | No |

Manuscript: [connelly_tensegrity_questions.pdf](connelly_tensegrity_questions.pdf), [convex_octagon.pdf](convex_octagon.pdf), [disk_packing_examples.pdf](disk_packing_examples.pdf) (LaTeX in `source/`).

[Q4 scope correction and stronger written proof](Q4_SOURCE_CORRECTION.md): geometric existence is affirmative; the stated sign-preserving construction is impossible for a specific graph. Arbitrary re-signing is not ruled out. The new scalar rational specialization passed fresh Lean 4.37.0 trust-zero and separate checker; the real geometry and broader proof are not end-to-end formalized.

## Checked in Lean

Lean checks Question 4.2 completely (`question_4_2`); Question 4.7 except the generic rigidity of the graph (`question_4_7`); the example for 5.5 (`question_5_5`). Questions 3, 4, 4.3, 8.2 and 8.3 are not in Lean. Uses only Lean's three standard axioms.
Lean 4.37.0 with Mathlib v4.37.0. With Lean installed: `cd lean`, `lake exe cache get`, `lake build`.

## Programs

In `code/`; the last section of each manuscript says what they check.

## Limits

8.2 and 8.3 use interval arithmetic. For 4.7 the case where every node has degree at least 3 is open, for 5.5 the case of planar graphs. The first manuscript also treats Question 1 of 2009, which is settled only in the plane and is not counted here.

Not refereed. Results, proofs, programs and text were produced by AI systems.

**Zenodo preprint:** [10.5281/zenodo.25792643](https://doi.org/10.5281/zenodo.25792643).
