# Final reconstruction verification

Fresh pinned Lean 4.29.0-rc4 commit 95583d74bd14ff8cc2b789347d15dfdad1259f97; Mathlib commit 294b7c26a7cac74c34b43ddace82c85ebff331b1. All thirteen source modules in ORDER.txt have independently current EXIT0 builds in dependency order. Six historical source modules byte-identical, three repaired draft modules and four newly reconstructed source bridges.

No custom axioms or sorry. Printed principal endpoints: exact factor_product, factor_triangular, factor_diag, l_energy, u_energy, expected_as_paths, expected_actual_le_envelope, expected_actual_bound, expectedActual_scale, expectedGrowth_bound, terminal_le_actual, terminal_carrier_exact, actual_nonsingular_probability_one, carrier_nonsingular, fixed_p_expected_exponential_lower, fixed_p_expected_exponential_lower_all, and dimension-two unbounded_two. The upper bound is actual normalized infinity-row-norm growth on every positive-norm A (in particular nonsingular A); lower endpoint gives fixed W>1, N>0, nonsingular concrete sparse input and growth lower W^floor(m/N)/2 for every m≥0. Chronological row permutation interpretation and conversion to exp(Theta_p(n)) are elementary mathematical consequences in manuscript.

Fresh A4 three-page manuscript compiled with Tectonic, embedded Latin Modern fonts, no box overflow warnings; every rendered page visually inspected. Current manifests authenticate reconstruction, not byte identity with lost later release. Reproduce with ./replay.sh and pinned LEAN/MATHLIB_LEAN_PATH.

## Printed theorem dependencies
- 'PNormalUpper.factor_product' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.factor_triangular' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.factor_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormal.actual_exponential' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormal.carrier_schur_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormal.fresh_schur_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormal.actual_column_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormal.finalMean_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormal.initial_row_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.l_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.u_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.fixed_p_expected_exponential_lower_all' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.carrier_nonsingular' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.fixed_p_expected_exponential_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.kernelFree_schur' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.actual_nonsingular_probability_one' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.expected_as_paths' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.expected_actual_le_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.expected_actual_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormal.first_reset_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormal.exists_exp_block' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormal.exponential_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.expectedActual_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.expectedGrowth_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.terminal_le_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.terminal_carrier_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormal.small_LU' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormal.unbounded_two' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.weighted_multiplier_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.weighted_schur_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.weighted_row_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.row_norm_product' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.expected_envelope_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'PNormalUpper.expected_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
