# Lean files

Lean 4.37.0 with Mathlib v4.37.0. All files compile without `sorry`, and every listed theorem uses only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The last run is in `check.log`.

**Only one of the 28 answers is proved completely in Lean: the example for Question 5.5 (No. 10).** For the others Lean checks single steps, or a conclusion from formulas in the papers. The parts in the last column were not checked by a computer.

| File | No. | What Lean proves | What it does not prove |
|---|---|---|---|
| `TightMaps.lean` | 10 | `question_5_5`: in every dimension there is a smooth tight map of the open unit cube for which each set S_1, ..., S_n has interior. `tight_of_segments`: a sufficient condition for tightness | nothing is missing for the example. The general criterion with curves (file 06) is not covered |
| `ApollonianCurve.lean` | 14 | `no_polynomial`: a polynomial that vanishes on a piece of the curve is zero. `curve_of_G`: the formula satisfies the relations of the curve | that the Stern distribution exists with its functional equation, and the statement on tangents |
| `Inradius.lean` | 22 | `inradius`: the formula for H in the paper gives the inradius exp(-(log 2d + c_0)/2) | the formula for H (from the paper), and that log 2d + c_0 is the spanning tree constant |
| `SmallSteps.lean` | 4 | `payoff_modulus`: a modulus of continuity of the solution on all scales forces one for the payoff | the converse, which is the longer part |
| `HexagonalWords.lean` | 17 | the lemmas on words (`triangle`, `reduce_iff`, `reduce_form`) and the matrix identities | the topology of the tiles, the last sections, and Theorem 1.3 of the paper |
| `ScalingExponents.lean` | 5 | the proof from inequality (5) to the theorem, and that both exponents cannot be small | inequality (5), which needs viscosity solutions |
| `SandpileAreas.lean` | 20, 21 | `total_area`: the areas of all patches add up to one | the description of the sandpile |
| `KeySteps.lean` | 1, 6, 9, 11, 12 | one short step each: no strict extrema for functions with a rotational symmetry; completing the square and the affine minorants; the combination of networks; the comparison of two exponents; the inequality in the trap | the rest of these proofs |
| `TightComb.lean` | 29 (open) | `no_tight_extension`: on an infinite comb graph some boundary data have no tight extension | the question itself, which is about bounded open sets |

There is no Lean file for No. 2, 3, 7, 8, 13, 15, 16, 18, 19, 23, 24, 25, 26, 27 and 28.

## Checking

In the original project folder: `./check_all.sh` (about one minute).

On another computer with `elan`: run `lake exe cache get` and then `lake build` in this folder. `./check_all.sh` also works there and prints the axioms. The first command downloads Mathlib (several gigabytes).
