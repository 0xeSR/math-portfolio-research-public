# Metric repair approximation and one-cycle deficits

**Research record R200** · Yale research correspondence · Anna C. Gilbert

Faculty research matches: Anna C. Gilbert, Jamie Tucker-Foltz

**Research target.** Metric repair approximation obstruction with one positive cycle deficit and signed-deficit greedy counterexample

[Read the paper](Manuscript/R200_Signed_Deficit_Tractability_and_Positive_Deficit_Hardness.pdf) · **[Published preprint (Zenodo DOI 10.5281/zenodo.25733477)](https://doi.org/10.5281/zenodo.25733477)** · [Published source and verification package](Published_Verification/R200_Lean_Source_and_Verification.zip)

[Formal proof and mathematical evidence](frozen_reviewed/) · [Historical research archive](archived_research/) · [Supporting source documents](frozen_attachment/)

**Original-question coverage:** Gilbert Q5 · Full negative answer to the original positive-deficit approximation question under NP not subset ZPP; unconditional explicit counterexample to Algorithm 4 and Remark 6.9 in both deficit conventions. Exact positive-weight signed-deficit FPT and zero-weight hardness.

Planar series-parallel family with exactly four signed and one positive deficits, optimum two, tie-independent greedy k, ratio Θ(√N). Root strict/kernel replay of 55 named graph and exact greedy declarations, independent all-simple-cycle enumeration k=2..6 and shortest-path greedy counts k=2..15. Original positive-deficit universal/polylog approximation impossible under NP⊄ZPP; signed-independent and subexponential-in-log(signed count) factors likewise excluded. Intermediate power dependence on signed count remains open.

[Additional proof verification](Proof_Updates/)

## Formal verification and reproducibility

**Formal result:** EXACT FINITE REDUCTION AND GREEDY FAMILY

Actual finite DAG-to-metric repair iff, one positive deficit, cost-preserving projection and explicit all-pairs witness both modes. New GreedyFamily.lean proves 55 named declarations for valid graph walks, violation unit gap, exact incidence, strict greedy maxima, k selections and optimum cover two. Strict Lean 4.33 compilation and separate kernel checks passed.

**Assumptions and remaining formalization:** External directed multicut hardness and algorithmic bit complexity; exhaustive simple-cycle classification and exact graph-to-cycle-descriptor correspondence remain written. Arbitrary intermediate signed-parameter power dependence is not settled.

**Archive classification:** REVIEWED SCOPED

## Subsequent research and verification

Planar series-parallel family with exactly four signed and one positive deficits, optimum two, tie-independent greedy k, ratio Θ(√N). Root strict/kernel replay of 55 named graph and exact greedy declarations, independent all-simple-cycle enumeration k=2..6 and shortest-path greedy counts k=2..15. Original positive-deficit universal/polylog approximation impossible under NP⊄ZPP; signed-independent and subexponential-in-log(signed count) factors likewise excluded. Intermediate power dependence on signed count remains open.

Historical versions are retained for provenance; each accompanying receipt records its own proof coverage.
