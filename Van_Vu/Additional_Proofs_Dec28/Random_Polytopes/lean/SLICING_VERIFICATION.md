# Slicing verification, 25 December 2026

The private [integrated manuscript](../random_polytopes_all_dimensions.pdf) is a paper proof candidate for every fixed dimension at least two. Its main theorem has no end-to-end Lean proof. The formal results below cover individual steps, including implications with explicit hypotheses.

Run `./verify_slicing.sh` from this directory. The script uses the local Lean 4.37.0 toolchain and matching prebuilt modules in the workspace's lean437 folder. A relocated installation of the same layout can be selected through LEAN437_ROOT. The [captured log](verify_slicing.log) records versions and hashes. The run checks Lean source directly and audits the axioms of the listed declarations. The older HullLemmas.lean belongs to the 3D/4D companion and was checked separately with Lean 4.24.0.

| File | Lean declarations in namespace Vu | Mathematical scope |
|---|---|---|
| [CapGeometry](CapGeometry.lean) | in_polar, shared_patch | Radial rescaling into the polar and overlap implication for two slope patches, assuming the normalized functional bounds |
| CapGeometry | core_in_double, width_double | Reflection into a doubled cap and the width bound from midpoint closure |
| [SliceLift](SliceLift.lean) | lift | Symmetric tips and cone segments constructed inside the core from the horizontal correction |
| SliceLift | volume_lift | Derives the lower bound given the horizontal inclusion and a cone volume inequality. Volumes are real parameters here |
| [SliceEnergy](SliceEnergy.lean) | layer_energy, layer_count | Weighted square inequality for layers given covering, weight transfer, integration laws and the induction estimate. Counts the inputs assigned to each layer |
| SliceEnergy | dyadic_norm | Uniform double geometric sum given bounds on class norms |
| SliceEnergy | elementary_margin, coupling_rate, rates | Strictly positive margin 1/d − 2·4⁻ᵈ for the integrated paper, comparison with the fixed-sample error, and the values of the 6D and 7D exponents |
| SliceEnergy | all_dimensions | Earlier margin 2/(d+1) − 2·4⁻ᵈ in the slicing supplement only |
| SliceEnergy | weight_transfer, class_cost, join_widths | Normalized transfer before exponentiation, scalar integration bound given the integrated premises, and weighted Cauchy–Schwarz for active widths |
| [RepeatAudit](RepeatAudit.lean) | repeat_gram | Alternative proof that a nonnegative intersection matrix with bounded sums on every principal subset incurs a single maximum-load factor for repeated indices |
| [SectionPacking](SectionPacking.lean) | dimensionFive | Separate 5D linear certificate. Unused in the slicing proof |

## Remaining formal work

1. Instantiate the convex bodies, section measures and polar volumes with Lebesgue measure. Derive the cone comparison and horizontal inclusion from convexity and volume.
2. Formalize the net, test bodies, point estimate, repetition bound and active width count. In particular, the net on each slice need only yield a numerical bound before integrating in height.
3. Assemble the dimension induction with measurable sections, Fubini, weighted norms, and the limit of finite dyadic sums.
4. Formalize the probabilistic estimates in the integrated paper, including variance, Poisson differences, normal approximation and the fixed-size coupling. The rates check only evaluates expressions.
