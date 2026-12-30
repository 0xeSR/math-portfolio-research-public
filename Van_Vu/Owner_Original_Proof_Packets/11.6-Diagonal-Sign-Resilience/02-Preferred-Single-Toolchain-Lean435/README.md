# Vu 11.6 — single-toolchain reproducibility supplement 

This source-only supplement is a migration of the already delivered diagonal-switch proof to the exact Lean 4.35.0 toolchain of the BooleanThreshold source. It is **not a second mathematical result** and does not change the count of unresolved problems. The complete endpoint was rebuilt and passed at 08:16 EST on 25 December 2026. All 79 local dependency modules and all 173 upstream source modules were independently compiled in Lean 4.35.0. The final axiom report lists only propext, Classical.choice and Quot.sound.

## Contents

- `Vu/`: the dependency closure of the migrated local argument.
- `BooleanThreshold/` and `Solution.lean`: exact source at commit c9a7b6da42ab9ed711530831add1cac2e5467627, including the author's license.
- `XieInputs435Public.lean`: exact quantitative inputs, exported from those author theorems and definitionally matched to the local interfaces.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: pinned Lean and dependencies.
- `audits/`: verification logs and hashes.

The target declaration proves `Tendsto Vu.Stubborn.failureProbability atTop (𝓝 0)` with no additional theorem assumptions. The definition is the finite uniform off-diagonal sign distribution and the event that at least one diagonal sign choice is singular.

Install elan (Lean toolchain manager), then from this directory run `lake exe cache get` to obtain the pinned mathlib cache and `lake build Vu.StubbornCompleteModule435`. The build may take substantial time because it checks the author's proof as well as ours. The package does not include downloaded dependency caches or compiled artifacts. The endpoint contains `#print axioms fully_solved`. See the earlier separate submission ZIP for the mathematical proof and priority assessment.
