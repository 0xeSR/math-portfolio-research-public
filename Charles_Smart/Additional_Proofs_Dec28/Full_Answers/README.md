# Questions of Charles K. Smart (Yale) and coauthors

15 answered questions. The numbers are those of our list of 31.

| No. | Question | Answer | Manuscript | Limits |
|---|---|---|---|---|
| 2 | 0906.2871, OP 7.3: do the extremal discrete solutions converge to the extremal continuous ones? | Not always | [02](02_infinity_laplace_two_answers.pdf) | The source in the example changes sign |
| 3 | 0906.2871, OP 7.4: is the power 1/3 optimal? | No. The error is at most of order γ log(1/γ) | [02](02_infinity_laplace_two_answers.pdf) | It is not known if the logarithm is needed |
| 4 | 0906.2871, OP 7.5: can a running payoff create uncontrolled small oscillations? | Only as far as the payoff itself oscillates | [03](03_two_short_answers.pdf) | Convex domains for the converse direction |
| 5 | 0910.4002, Section 4: can both scaling exponents be negative? | No | [04](04_scaling_exponents.pdf) |  |
| 6 | 1003.3171, Introduction: are solutions of the Aronsson equation absolutely minimizing? | Yes | [05](05_aronsson_converse.pdf) | Uses Morfe's theorem (2405.05684, preprint) |
| 7 | 1006.1741, Q5.2: fans of non-smooth infinity harmonic functions | Still tight | [06](06_tight_functions.pdf) |  |
| 12 | 1208.4570, Section 5: linear homogenization below the d-th moment | Can fail for every p < d | [10](10_linear_homogenization_traps.pdf) | Coefficients with long correlations |
| 15 | 1306.5340, Q7.1: does the exponent depend only on the effective ellipticity? | Yes | [13](13_effective_ellipticity.pdf) | It must also depend on the tail parameter p, which is proved |
| 17 | 1309.3267, Conjecture 1.4: hexagonal tilings by symmetric tiles | True | [14](14_hexagonal_tilings.pdf) |  |
| 20 | 1708.09432, OP 2: rate of pattern convergence for the sandpile | True, with an exact description | [15](15_sandpile_square.pdf) |  |
| 21 | 1708.09432, OP 3: no defects if the size is a power of three | True | [15](15_sandpile_square.pdf), [16](16_sandpile_powers_of_three.pdf) |  |
| 22 | 1711.00965, Remark 2.16: formula for an inradius | exp(-z/2), z the spanning tree constant | [03](03_two_short_answers.pdf) | For d >= 4 the constant is a one-dimensional integral |
| 23 | 1805.08278, Problem 1.5: scaling limit of the peeling fluctuations | No non-zero limit for typical continuous densities | [17](17_peeling_fluctuations.pdf) | Smooth densities are a further question |
| 24 | 1805.08278, Problem 1.6: uniqueness if f >= 0 | False | [18](18_peeling_nonuniqueness.pdf) | The density is Hölder continuous with exponent below 1/2 |
| 26 | 2206.06439, Conjecture 1.10: variance of the log norm | True | [20](20_band_norm_fluctuations.pdf) | Uses cited theorems on random matrices |

## Lean

Only single steps are in Lean: `ScalingExponents` (No. 5, from the main inequality to the theorem), `HexagonalWords` (No. 17, lemmas on words), `Inradius` (No. 22, from the formula in the paper), `SandpileAreas` (No. 20, 21), `SmallSteps` (No. 4), `KeySteps` (No. 6, 12). Nothing for No. 2, 3, 7, 15, 23, 24 and 26. Uses only Lean's three standard axioms.
Lean 4.37.0 with Mathlib v4.37.0. With Lean installed: `cd lean`, `lake exe cache get`, `lake build`.

## Origin

Found by Claude, except No. 6, 12, 15 and 23, which were found by a second AI system (Codex, also called Astra), and No. 17, found by both. Each proof was read by the AI system that did not find it. `cited_drafts/` has two drafts that file 18 mentions.

Not refereed. Results, proofs, programs and text were produced by AI systems.
