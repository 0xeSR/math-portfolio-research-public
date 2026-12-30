# Vu 11.6: verified prefix-to-original-model and structured source bridges

25 December 2026. Original mathematical model uses N=n+1-dimensional sign columns and n-column prefixes. All displayed finite and limiting bridges in the modules below are actual Lean 4.19 proofs, not custom axioms; the final Xie-interface theorem is tracked separately while its build completes.

## Unconditional analytic input

`StubbornPrefixAssembly.lean` proves a finite Littlewood–Offord scale bound at radius ν/√N from Sperner and the exact central-binomial squared inequality. Larger windows are covered by consecutive small windows, forcing the selected concentration scale τ<ν/√N for L>4/(δν). A finite dyadic cover, actual integer-net rarity cardinal, finite tensorized Laplace bound, norm exception (K=512), and deterministic rounded-energy implication prove

    Pr[there exists a ν-incompressible unit kernel normal x to an (N−1)×N sign prefix,
       with Pr_b[x·b=0] > L N^90 2^(−N)] ≤ 4^(−N).

This is now unconditional for all sufficiently large N: `StubbornUnconditionalPrefix.eventual_prefix_bad_normal` imports the independently completed actual continuous rarity theorem, not a theorem parameter. The chosen constants are

    B = densityThreshold ν δ,
    L = 1 + 4/(δν) + 8 sqrt(2π) exp(18) B,
    M = 512² + 144 L netConst(ν) + 4.

B is independent of M. The fixed rate M is available from the unconditional rarity theorem.

## Exact original-model transport

`StubbornSourceGeometry.lean` chooses a genuine Euclidean unit vector x orthogonal to every prefix column: the linear map from R^(n+1) into R^n has nontrivial kernel by dimension; then normalize. The actual geometry is

    normal(a)(y) = x(a)·y,
    incomp(a) iff every y with support ≤ floor(δN) has ∑(x_i−y_i)^2>ν²,
    cap(a) = ceil(L N^90).

The prefix transpose is an explicit equivalence of finite uniform spaces, and `geometry_hits_mass` identifies the exact sign-cube zero atom with hits.card / 2^N. Thus `atom_failure_of_prefix_bound` proves card(atomFailure)/prefixSize ≤4^(−N), and `geometry_atom_unconditional` proves card(atomFailure)*colSize/prefixSize→0. The exact cap is bounded by (L+1)N^90. No normal measurability assumption is hidden: the original sample space is finite.

## Structured event

`StubbornStructuredTwins.lean` independently checks the exact signed-column twin union lower bound. Index by an unordered two-element subset and one Boolean sign; each event has exactly 2^(N(N−1)) matrices. Two distinct pairs have at least one private column each, so after restricting to the complement of those two, both deleted columns are forced. An overlap has at most 2^(N(N−2)) matrices; opposite signs on the same pair have empty intersection. Finite Bonferroni implies

    2 choose(N,2) 2^(N(N−1)) ≤ card(actualTwinUnion)
      + [2 choose(N,2)]² 2^(N(N−2)).

The actual twin union is contained in Xie's almost-constant right-null event if ηN≥2, by a two-supported unit null vector centered at zero. The separate theorem `compFailure_transpose_mem` proves that an original compressible residual matrix transposes into the exact structured-null event minus actual signed-column twins. This uses the verified sparse-approximation coordinate count: at most (δ+ν²/ρ²)N entries have |x_i|≥ρ/√N. A full prefix and determinant zero imply the selected unit normal also kills the final column. Pair stability rules out actual column twins of the transpose. All this holds for the chosen geometry, not generic abstract event labels.

The one-sided source structured residual estimate is independently exported in `proofs/external/XieInputs435.lean` in the author's source Lean version 4.35. The mathematically identical set definitions are mirrored in `StubbornVu116Assembly.lean` (right-null dot products, free center, unit squared norm, one-sided signed-column pair collision). The final theorem consumes the three exact source interfaces: span (exponent 99), rectangular nonpair rank failure, and structured-null minus actual column-pair event. It selects δ=η/4, ν=ηρ/4 so δ+ν²/ρ²≤η, uses cap exponent 90 and residual factor N^−9, and proves `Tendsto failureProbability atTop (𝓝 0)` through the earlier checked all-diagonal-mask reduction. A single kernel replay across both Lean versions remains a separate portability task; do not conflate successful checking of mirrored interfaces with a one-version replay until it is observed.
