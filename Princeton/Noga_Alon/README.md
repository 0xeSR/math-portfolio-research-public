# Noga Alon · Research collection
[← Princeton University](../README.md) · [Portfolio](../../README.md) · [Zenodo register](../../ADDITIONAL_ZENODO_REGISTER.csv)

**16 indexed manuscripts · 15 public Zenodo papers.**

**12 complete written answers · 3 partial answers · 1 related research entry.**

Lean verification links distinguish fresh principal proof checks from supplied verification receipts. Publication does not imply peer review.

| ID | Research problem | Answer status | Lean verified | Manuscript | Zenodo DOI |
| :--- | :--- | :--- | :---: | :---: | :---: |
| **PR-ALON-01** | [Fair necklace splitting with valued beads](Necklaces) | Complete resolution | [✅ Yes](Necklaces/lean) | [Paper](Necklaces/three_thieves.pdf) | [10.5281/zenodo.25733528](https://doi.org/10.5281/zenodo.25733528) |
| **PR-ALON-03** | [Exact-color necklace splitting with bounded value discrepancy (Q6.1(ii))](Necklace_Discrepancy) | Complete resolution | [✅ Yes](Necklace_Discrepancy/Alon_Q6_1ii_Lean_and_Source.zip) | [Paper](Necklace_Discrepancy/necklace-discrepancy.pdf) | [10.5281/zenodo.25793178](https://doi.org/10.5281/zenodo.25793178) |
| **PR-ALON-04** | [No constant additive cut bound for exactly-once fair necklace flips (Q4.11(ii))](Unbounded_Flipping_Excess) | Complete resolution | [✅ Yes](Unbounded_Flipping_Excess/Alon_Q4_11ii_Lean_and_Source.zip) | [Paper](Unbounded_Flipping_Excess/unbounded-flipping-excess.pdf) | [10.5281/zenodo.25793099](https://doi.org/10.5281/zenodo.25793099) |
| **PR-ALON-05** | [Uniform-cover width is unbounded for graphs of maximum degree two](Uniform_Cover_Width/README.md) | Complete resolution | [✅ Yes](Uniform_Cover_Width/Lean_Source_and_Verification.zip) | [Paper](Uniform_Cover_Width/PR-ALON-05.pdf) | [10.5281/zenodo.25792592](https://doi.org/10.5281/zenodo.25792592) |
| **PR-ALON-06** | [The limiting cut density of a random double-occurrence necklace](Random_Necklace_Limit/README.md) | Complete resolution | [Yes (historical principal)](Random_Necklace_Limit/Lean_Source_and_Verification.zip) | [Paper](Random_Necklace_Limit/PR-ALON-06.pdf) | [10.5281/zenodo.25749090](https://doi.org/10.5281/zenodo.25749090) |
| **PR-ALON-07** | [Monotone polynomial-time algorithm for Alon’s forbidden-degree problem](Forbidden_Degrees/README.md) | Complete resolution | [Yes (historical principal)](Forbidden_Degrees/PR-ALON-07-Lean-Source-and-Verification.zip) | [Paper](Forbidden_Degrees/PR-ALON-07.pdf) | [10.5281/zenodo.25751210](https://doi.org/10.5281/zenodo.25751210) |
| **PR-ALON-08** | [Classification of the generalized boundary pivot property for lattice colorings](Boundary_Pivot/README.md) | Complete resolution | [✅ Yes](Boundary_Pivot/PR-ALON-08-Lean-Source-and-Verification.zip) | [Paper](Boundary_Pivot/PR-ALON-08.pdf) | [10.5281/zenodo.25791377](https://doi.org/10.5281/zenodo.25791377) |
| **PR-ALON-02** | [Tripartite 3-graph factors and half-integral rounding](Tripartite_Factors) | Partial resolution | [Supporting checks](Tripartite_Factors/PR-ALON-02-supporting-verified-v2.zip) | [Paper](Tripartite_Factors/half_integral_rounding.pdf) | — |

## Evidence and scope

- **PR-ALON-06:** Complete answer to exact limit-existence assertion in Fair Partitions (2022), §4 p16 bullet 2, for uniform open necklaces with two beads per type: optimal cut density converges in probability and expectation to a deterministic constant; value not evaluated. 46 historical trust-zero source replays (29 new and 17 exact prior dependencies), each source hash independently matched; 73 standard-axiom reports, actual balanced-word principal alon_fair_partitions_limit. Supplied original verified; fresh local replay not performed. Prior interpolation credited; not broader parameters or complexity claim.

- **PR-ALON-01:** arXiv:2612.09956 Conjecture 1.2; reported conjecture_false; sharp three-thief bound written topological proof.
- **PR-ALON-02:** Special cases of arXiv:2609.13002 Conjecture 1.5, general conjecture open. Strict + independent kernel exact relaxed-rounding obstruction: all 128 masks, original integer weights and block sums, direct Boolean impossibility. The source half-integral rounding theorem still pending fresh replay; general conjecture remains open. Fresh strict+kernel relaxed-rounding obstruction and exact scaled rational local heavy-edge/support reduction. Global rounding theorem draft awaits compilation.

- **PR-ALON-03:** arXiv:2612.09956 Question 6.1(ii); full affirmative resolution with paper constant 2(t−1), unconditional Lean constant 2t; 21-module supplied trust-zero check with standard axioms. Separate from PR-ALON-01.

- **PR-ALON-04:** arXiv:2612.09956 Q4.11(ii); complete negative answer, arbitrary additive excess, 10-module supplied trust-zero replay, independent endpoint audit, 3,840 ordered-choice diagnostic rerun. First-part prior credited.

- **PR-ALON-05:** Complete negative answer to Noga Alon, Fair Partitions (2022), Definition 3.4 and §4 final open bullet, distinct from Conjecture 4.1. Path with m edges plus isolates has no uniform cover of width<m; maximum degree exactly 2, lower Θ(√n), sharp upper m by all relabelings. Exact original 4.19 trust-zero receipts; byte-identical full principal endpoint freshly compiled on pinned 4.29.0-rc4 and independent leanchecker PASS. Seven standard-axiom reports; matching upper proof written, not needed for source negative proposition. Priority not asserted.

- **PR-ALON-07:** Complete deterministic polynomial-time solution to Alon 2016 Combinatorial Nullstellensatz slide 11 graph corollary / 2022 UCI question: perfectly matchable bipartite graph, arbitrary prescribed integer forbidden degree at each right vertex; choose left subset avoiding each degree. At most n threshold additions, O(n+|E|) postmatching queue. Actual bounded algorithm and correctness proved with supplied matching, exact Lean 4.19 source and two matching trust-zero receipts, four standard-only axiom reports per run; no fresh compiler replay. Executable test suite independently rerun, 28196 passes. Complexity and standard initial matching finder written; not arbitrary-field permanent lemma.

- **PR-ALON-08:** Complete classification answering Alon–Briceño–Chandgotia–Magazinov–Spinka, arXiv:1903.11685, Question 5.3: holds iff q≤3 or q≥d+2 (q≥2,d≥1). New negative range 4≤q≤d+1 established on actual infinite integer lattice by capped corner wire; principal BoundaryPivot.no_box_moves. Three exact source modules independently matched to two supplied Lean4.19 trust-zero logs, fresh Lean4.29.0-rc4 trust-zero and leanchecker all PASS, six standard-only axiom reports. Positive cases credited; no Kempe connectivity claim.

## Additional published manuscripts

The written-answer categories are included above; linked proof archives document exact formal coverage.

| ID | Manuscript | Answer status | Lean evidence | Zenodo DOI |
| :--- | :--- | :--- | :--- | :--- |
| **PR-ALON-09** | [Fair EF1 necklace splitting with constant additive cut overhead](EF1_Necklace_Constant_Overhead/PR-ALON-09.pdf) | Complete resolution (written answer) | [Scope / files](EF1_Necklace_Constant_Overhead/README.md) | [10.5281/zenodo.25791380](https://doi.org/10.5281/zenodo.25791380) |
| **PR-ALON-10** | [The complexity of fair EF1 necklace bisection](EF1_Bisection_PPA_Complete/PR-ALON-10.pdf) | Complete resolution (written answer) | [Scope / files](EF1_Bisection_PPA_Complete/README.md) | [10.5281/zenodo.25791378](https://doi.org/10.5281/zenodo.25791378) |
| **PR-ALON-11** | [A counterexample to the finite conjecture on maximum shattering](Maximum_Shattering_Refutation/PR-ALON-11.pdf) | Complete resolution (written answer) | [Scope / files](Maximum_Shattering_Refutation/README.md) | [10.5281/zenodo.25791397](https://doi.org/10.5281/zenodo.25791397) |
| **PR-ALON-12** | [Full logarithmic expansion for expected dice rolls to k primes](Dice_And_Primes_Expectation/PR-ALON-12.pdf) | Complete resolution (written answer) | [Scope / files](Dice_And_Primes_Expectation/README.md) | [10.5281/zenodo.25791406](https://doi.org/10.5281/zenodo.25791406) |
| **PR-ALON-14** | [Full multiplicative asymptotic for fixed-order binary sumsets (upgrade)](Zamir_Binary_Sumsets_Full_Asymptotic/PR-ALON-14.pdf) | Complete resolution (written answer) | [Scope / files](Zamir_Binary_Sumsets_Full_Asymptotic/README.md) | [10.5281/zenodo.25791460](https://doi.org/10.5281/zenodo.25791460) |
| **PR-ALON-13** | [Explicit circular-sort lower-bound permutations for every n](Circular_Sorting_Explicit_Construct/PR-ALON-13.pdf) | Related research | [Scope / files](Circular_Sorting_Explicit_Construct/README.md) | [10.5281/zenodo.25791449](https://doi.org/10.5281/zenodo.25791449) |
| **PR-ALON-16** | [The space-restricted Erdős--Lovász covering problem in uniformity four](Space_Restricted_Cover_Uniformity_Four/PR-ALON-16.pdf) | Partial resolution (written answer) | [Scope / files](Space_Restricted_Cover_Uniformity_Four/README.md) | [10.5281/zenodo.25791535](https://doi.org/10.5281/zenodo.25791535) |
| **PR-ALON-15** | [Counting double sumsets in odd-characteristic vector spaces](Zamir_Odd_Prime_Sumsets/PR-ALON-15.pdf) | Partial resolution (written answer) | [Scope / files](Zamir_Odd_Prime_Sumsets/README.md) | [10.5281/zenodo.25791503](https://doi.org/10.5281/zenodo.25791503) |
