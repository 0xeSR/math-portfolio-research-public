# Reconstruction verification

Fresh pinned Lean 4.29.0-rc4 commit 95583d74bd14ff8cc2b789347d15dfdad1259f97 and mathlib commit 294b7c26a7cac74c34b43ddace82c85ebff331b1: 8/8 source modules exit 0 in ORDER.txt order.

Printed theorem axioms are exactly subsets of propext, Classical.choice and Quot.sound, with no custom axioms or placeholders. The prior manifest hash is historical; this tree was reconstructed and independently replayed.

Manuscript newly compiled with Tectonic, A4, embedded Latin Modern text/math fonts, no substantive layout issues on rendered pages. Logs/attempts contains non-final unsuccessful font/format sessions; typeset-final.log is the final successful compilation.

Reproduce fresh checking with the same pinned dependency environment via ./replay.sh. Current SHA256SUMS authenticates this reconstructed tree, excluding itself.

## Printed endpoint dependencies

- 'GSWSeminorm.functional_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.compact_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.convex_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.attained_linear_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.htError_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.actual_finite_HT_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.actual_feasibility_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.partition_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.uniform_partition_feasibility' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.actual_partition_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.variance_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.population_atom_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.no_unequal_robust_design' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.finiteRisk_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.exact_joint_design' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.actual_joint_tradeoff' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.populationVariance_unbounded_direction' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'GSWSeminorm.actual_source_population_variance_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
