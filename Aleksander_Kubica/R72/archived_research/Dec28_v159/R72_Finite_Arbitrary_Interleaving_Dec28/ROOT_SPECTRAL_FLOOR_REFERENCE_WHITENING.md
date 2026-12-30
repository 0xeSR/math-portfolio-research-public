# Spectral-floor reference whitening without entropy loss
Dec 28 independent root theorem, unifies relative output marginal/order with an analytic complete operational forgetting step. Applies all finite dimensions; no physical filter performed.

Use normalized Choi order J_C=(C⊗id)(|Ω⟩⟨Ω|), τ=I/D. For arbitrary CP C, put σ=C(τ) (possibly subnormalized). Suppose J_C≤r I and σ trace-close τ. The adjoint Choi has the same operator norm and reference marginal σ^T because J_C† is the swap/conjugate of J_C (Kraus vectorized adjoints). Define

    ω = max(σ^T,τ) = τ+(σ^T−τ)_+ = σ^T+(τ−σ^T)_+,
    F = I⊗(Dω)^−1/2.

Unlike additive regularization σ^T+ετ, this gives an EXACT contraction 0<F≤I, since ω≥τ. So the positive J̃=F J_C† F obeys J̃≤r I (no cap or entropy penalty) and its reference marginal≤τ because ω≥σ^T. Further, ω−τ≥0 and

    Δ := Tr(ω−τ) = Tr(σ−τ)_+ ≤ ||σ−τ||_1.

For normalized σ, Δ=||σ−τ||_1/2. Among all positive ω' satisfying ω'≥σ^T and ω'≥τ, ω has the least possible trace: in the σ^T eigenbasis each diagonal ω'_{ii}≥max(λ_i,1/D), so sum is at least Tr ω. The spectral floor attains this, and does so without any assumptions on ω' commuting with σ. Thus among exact contraction whiteners formed as these inverse reference congruences this is optimal for trace overhead at uniform target. More generally the floor ετ gives exact constrained trace optimum Tr σ+Tr(ετ−σ)_+, but ε=1 already suffices here.

Let A be any CP map acting in reverse chronology whose adjoint Choi action acts on the output system, independent of the analytic F if stochastic. Suppose the actual reverse dynamics yields

    (A†⊗id) J̃ ≤ (u/q) I,    q=D², u≥1,

and the actual forward kept map M=C A has effect M†I≥(1−η)I, η≥0. Because F is on reference only, it commutes EXACTLY with A†⊗id. Undo the invertible congruence:

    J_(A† C†) ≤ (u/q) F^-2 = u τ⊗ω,
    J_(C A) ≤ u ω^T⊗τ.

Thus M≤_CP u R_(ω^T) where R_s(X)=Tr(X)s even for subnormalized s. CP difference's diamond norm is its effect norm:

    ||uR_ω^T−M||_diamond ≤ u Tr ω −1+η = (u−1)+uΔ+η.

And uω^T−τ≥0, so ||uR_ω^T−Rτ||_diamond=Tr(uω^T−τ)=(u−1)+uΔ. Exact triangle:

    ||M−Rτ||_diamond ≤ 2(u−1)+2uΔ+η.

If M is an actual CP subchannel of Φ with ||Φ−M||_diamond≤ε_tail, add ε_tail. The argument never asserts diamond invariance under adjoints or implements F on the physical channel. If the reverse cap theorem gives J̃_final≤(a/q+b r) I, u=max(1,a+qbr), so the initial entropy exponent r is preserved EXACTLY. This is an operator-order sharpening of the worker's additive ε-whitening, and provides a clean dimensional-free marginal penalty. If a reverse stage is bistochastic or has effect≤(1+o)I, the reference marginal remains ≤(1+o)τ for subsequent cap recursion by positivity. The proof does not assume ordinary-stage output operator norm close to unity.

Applications: in R72 finite arbitrary interleaving, the one-sided physical cap retained from the ordinary-containing suffix may have spiked output σ but trace-close τ. The spectral floor handles precomposition by arbitrarily ultraweak rare-leading CP patterns, enabling exact arbitrary-order β>1 profile. In general R03/R155 comparison terms, the rule distinguishes the equality of an observable marginal and exact CP order relative to a common output cap; not claiming it proves the separate quantum comparator conjectures. The congruence and normalized Choi adjoint identities are standard; exact floor and quantitative use here is the mechanism, no historical priority assertion. Recent primary Go et al. arXiv:2612.34989 concerns random-circuit sampling thresholds and single-qubit dissipative/bias parameters; Hexagon 2612.03973v2 fixed nonunitary 1D logarithmic suffix diamond approximation, not our vanishing-noise entropy-spectrum profile. Gour arXiv:2609.15004 studies nearby CPTNI smoothing/relative entropy AEP, not necessarily actual CP suborder. Watrous finite CP diamond identity is standard.
