# Reconstruction verification

Fresh pinned Lean 4.29.0-rc4 commit 95583d74bd14ff8cc2b789347d15dfdad1259f97 and mathlib commit 294b7c26a7cac74c34b43ddace82c85ebff331b1: 5/5 source modules exit 0 in ORDER.txt order.

Printed theorem axioms are exactly subsets of propext, Classical.choice and Quot.sound, with no custom axioms or placeholders. The prior manifest hash is historical; this tree was reconstructed and independently replayed.

Manuscript newly compiled with Tectonic, A4, embedded Latin Modern text/math fonts, no substantive layout issues on rendered pages. Logs/attempts contains non-final unsuccessful font/format sessions; typeset-final.log is the final successful compilation.

Reproduce fresh checking with the same pinned dependency environment via ./replay.sh. Current SHA256SUMS authenticates this reconstructed tree, excluding itself.

## Printed endpoint dependencies

- 'Rerand.extreme_accept_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'Rerand.extreme_robustness' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'Rerand.mah_zero_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'Rerand.actual_Mahalanobis_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'Rerand.actual_Mahalanobis_robustness' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'Rerand.actual_contrast' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'Rerand.permutation_mgf' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'Rerand.actual_permutation_log_robustness' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'Rerand.assignment_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'Rerand.projection_residual_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'Rerand.projectedAcceptance_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'Rerand.positive_threshold_extreme' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'Rerand.conditional_log_square' depends on axioms: [propext, Classical.choice, Quot.sound]
