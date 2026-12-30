# Resolvent-dissipative transport and the complete arbitrary CPTP entropy cutoff for every fixed β>1

December 28, 2026. Standalone new operational upgrade lemma, using the existing centered Choi entropy theorem and distinguished pair fault lemma, whose exact scopes are stated below. This is not a fixed-noise theorem, nor a claim of historical priority, formal verification, or external peer review.

## Theorem and hypotheses

Fix local dimension d≥2 and even n. On a connected interaction graph of n sites, take a deterministic sequence of full perfect matchings, with every graph edge occurring in every window of b layers for a fixed b. Every pair gate is independent and has exact unitary two-design law on its d²-dimensional pair (laws may vary). Every layer is followed by the same arbitrary local CPTP noise N_n on each site. Let J_N denote its normalized maximally entangled Choi state, p=1−λ_max(J_N)>0, a=ln(1/p), with a/ln n→β for fixed β>1. Let Φ_t be the resulting random t-layer channel, τ=I/d^n, and R_σ the replacement channel with output σ. Write δ_min = (1/2) inf_σ ||Φ_t−R_σ||_diamond, δ_restart = (1/2)||Φ_t−R_{Φ_t(τ)}||_diamond, δ_τ=(1/2)||Φ_t−R_τ||_diamond. For t p a→c∈(0,∞), c≠2 ln d, the limits in probability are all 1 below 2 ln d; above 2 ln d, all tend to 0. Equivalently the location is t*=2 ln d/S(J_N), because fixed d implies S(J_N)=p[a+O_d(1)]. No assertion at the critical point. In particular arbitrary nonunital noise and nonidentity dominant unitary carrier are included.

Prior written notes already establish the lower bound for every comparator (typical Kraus support dimension e^{(c+o(1))n} versus Bell dimension d^{2n}); the centered and noncentered Choi upper beyond the entropy threshold for all fixed β>1 (GHOST_CLUSTER_REFINEMENT_CHOI_BETA_ONE.md); and full upper for β>5/4 (DISSIPATIVE_FREEDMAN_PAIR_TWIRL_BETA_FIVE_FOUR.md, independently audited internally). The new operation below closes the entire fixed β>1 range. The details below use the previously established spectral/canonical reduction, Choi upper, and pair-Weyl smoothing lemma as explicit inputs, rather than claiming these earlier long proofs are reproduced here.

## 1. Actual sequential pair maps and their local Loewner variance

Use the prior polar-carrier reduction: after absorbing the dominant polar unitary into the independent gates, the residual noise has N−Id=O_d(p) in all induced local norms, F_e(N)=1−p+O_d(p²). This is an equality of circuit laws with right/left-multiplied exact-design gates, not a Haar invariance assumption. In backward interaction coordinates, start with X_0=N†⊗n(X_in), where the PSD terminal witness X_in, cap one, is independent of the prefix gates. Reveal backwards the T−1 layers sequentially, one disjoint pair gate at a time. The actual fresh pair adjoint L_j is the conjugate of U(N†⊗N†)U† as a superoperator, embedded in the pair and conjugated by the known previous ideal frame. More explicitly, L_j=Ad_V Ad_U (N†⊗N†) Ad_U† Ad_V†, with V the ideal frame fixed by the gates already exposed (and U the fresh pair gate). X_j=L_j X_{j−1}. Both L_j and its predictable mean B_j are CP and unital. Exact two-design twirl gives

    B_j=(1−δ)Id+δ E_j,

where E_j is normalized partial-trace conditional expectation on the pair complement, in this frame, and δ=(1−F_e(N)^2)d^4/(d^4−1)=Θ_d(p), with 0<δ<1 for small p. B_j is also trace-preserving. This is precisely the predictable frame comparison in PREDICTABLE_PAIR_TWIRL_FULL_SPECTRAL_RANGE.md; the original terminal noise acting on X_in is retained, and the final ideal conjugation preserves operator norm. Product of the B_j in this same frame corresponds in physical coordinates to the ideal first gate layer, followed by ideal layers with pair depolarization after each subsequent gate layer.

For a fixed Hermitian X, 0≤X≤I, abbreviate X'=L_j X, Y=B_j X, D_j=X'−Y, and V_j=B_j(X²)−Y². All conditional expectations are over the fresh gate given the preceding backward exposure. In particular E[D_j|past]=0, ||D_j||≤C_d p. In local pair coordinates, Δ=L_j−B_j kills the pair identity, has local coefficients O_d(p) and annihilates E_j X, so D_j=Δ(X−E_j X). The matrix-unit block expansion, for a vector ψ with pair-indexed components ψ_b, gives

    ||D_j ψ||² ≤ C_d p² Σ_{b,c,e} ||(X−E_j X)_{ce} ψ_b||²
                 = C'_d p² <ψ,E_j[(X−E_j X)²]ψ>.

Here Cauchy–Schwarz is only over the fixed number of pair matrix indices; the complement dimension does not enter. Hermiticity makes the sum of block-adjoint products precisely the partial trace of the square. Thus in Loewner order D_j²≤C_d p² E_j[(X−E_j X)²]. Bimodule conditional expectation and direct expansion give

    V_j=δ(E_j X²−(E_j X)²)+δ(1−δ)(X−E_j X)²
       ≥ δ E_j[(X−E_j X)²].

Consequently E[D_j²|past]≤C_d p V_j. This holds for arbitrary globally entangled X. It is the only local variance input needed below.

## 2. Resolvent Jensen gap and conditional fluctuations

Let λ=1/2 and f(X)=(I−λ X)^−1. On 0≤X≤I, I≤f(X)≤2I, and X/2≤f(X)−I≤X by scalar functional calculus. Fix any fresh pair step from section 1, omit j. With a Stinespring isometry W for unital B, write T=X⊗I in the decomposition range W ⊕ its orthogonal complement:

    T = [[Y, K*],[K,T_22]].

Then K*K=B(X²)−Y²=V, and 0≤T≤I. Block inversion (Schur complement) gives exactly

    B f(X)=(I−λY−λ²K*(I−λT_22)^−1 K)^−1.

This Schur denominator is positive definite because I−λT≥I/2. Put C=I−λY and E=λ² K*(I−λT_22)^−1 K≥λ²V. Then C−E>0, and

    (C−E)^−1−C^−1
      =C^−1/2 [(I−C^−1/2 E C^−1/2)^−1−I] C^−1/2
      ≥ C^−1 E C^−1 ≥ λ² f(Y) V f(Y).

The scalar inequality (1−u)^−1−1≥u on [0,1) applies by functional calculus. Thus B f(X)−f(Y)≥λ² f(Y) V f(Y), in Loewner order.

Now X'=Y+D. Two applications of the resolvent identity yield exactly

    f(X')=f(Y)+λ f(Y) D f(Y)+λ² f(Y) D f(X') D f(Y).

Since E[D|past]=0 and f(X')≤2I, this gives

    E[f(X')|past]−f(Y) ≤ 2λ² f(Y) E[D²|past] f(Y).

Define the actual predictable resolvent dissipation

    H=B f(X)−E[f(X')|past].

By the two preceding inequalities and section 1,

    H ≥ (1−C_d p) λ² f(Y) V f(Y)
      ≥ (λ²/2) f(Y) V f(Y) ≥0

for sufficiently small p. Alternatively H≥0 directly by operator convexity of the resolvent and each unital L. Set F=f(X')−E[f(X')|past], so F has conditional mean zero. Centering decreases the expected Loewner square: for any fixed Hermitian C0, E[(A−C0)²]−E[(A−EA)²]=(EA−C0)²≥0; no commutation is assumed. Take A=f(X'), C0=f(Y). The first resolvent identity f(X')−f(Y)=λ f(X') D f(Y) is Hermitian, so its square is

    λ² f(Y) D f(X')² D f(Y) ≤4λ² f(Y) D² f(Y).

Taking expectation and comparing with H above shows

    E[F²|past] ≤ C_d p H.

Also ||F||≤C_d p uniformly because the first resolvent identity and ||D||≤C_d p give ||f(X')−f(Y)||≤C'_d p. These are dimension-independent operator bounds; in particular there is no attempted Loewner comparison of V with its noncommuting congruence.

## 3. Self-bounding transported log-mgf, uniform in depth

Initialize PSD S_0=0, Hermitian Z_0=0, and define

    S_j=B_j(S_{j−1})+H_j,
    Z_j=B_j(Z_{j−1})+F_j.

The exact definition H_j=B_j f(X_{j−1})−E[f(X_j)|past] gives, pathwise,

    S_j+f(X_j)=B_j(S_{j−1}+f(X_{j−1}))+F_j,
    S_j+f(X_j)=B_j…B_1 f(X_0)+Z_j.

In particular since B_j unital and I≤f(X_j)≤2I,

    0≤S_j≤I+Z_j

for every realization. This is a transported operator dissipation telescope, not a bound on an untransported sum of conditional variances.

For θ>0 with θ C_d p≤1, let W_j=log E[e^{θ F_j}|past]. Scalar functional calculus Taylor, conditional mean zero, and log operator monotonicity imply

    I≤E[e^{θF_j}|past]≤I+C θ² E[F_j²|past],
    0≤W_j≤ C θ² E[F_j²|past]≤C_d θ² p H_j.

The first lower bound uses e^x≥1+x; log(I+A)≤A for A≥0. Define C_0=0 and C_j=B_j C_{j−1}+W_j. Then C_j≥0, C_j≤C_d θ² p S_j. Let Q_j=θ Z_j−C_j. Its exact recursion is

    Q_j=B_j Q_{j−1}+θ F_j−W_j.

Conditional Lieb trace log-mgf Jensen gives

    E Tr exp Q_j ≤ E Tr exp(B_j Q_{j−1}) ≤ E Tr exp Q_{j−1}.

For the first conditional inequality apply E Tr exp(R+Z)≤Tr exp(R+log E exp Z) with predictable R=B_j Q_{j−1}−W_j, Z=θF_j. Standard source: Tropp, Matrix Freedman's inequality, arXiv:1101.3039, Corollary 1.5, https://arxiv.org/abs/1101.3039. For the second use scalar convex Jensen in each eigenvector of B_j Q_{j−1}, and trace preservation plus unitality of B_j to sum; no operator convexity of exponential is assumed. Thus E Tr exp Q_J≤d^n for every finite deterministic J. No independence of future mean maps from current fluctuations is required.

Pathwise C_J≤C_d θ² p(I+Z_J), so

    Q_J ≥ (θ−C_d θ² p) Z_J−C_d θ² p I.

For 0<ε≤1 choose θ=c0 ε/p with sufficiently small fixed c0>0. This ensures θ C_d p≤1, θ−C_d θ²p≥θ/2, and on λ_max Z_J>ε the Rayleigh bound gives λ_max Q_J≥c_d ε²/p. Markov therefore proves the uniform-depth one-sided estimate

    Pr[λ_max Z_J>ε] ≤ d^n exp(−c_d ε²/p).

If np→0, take ε=(np)^{1/4}. Then ε→0 and ε²/p divided by n is (np)^−1/2→∞. The right side tends to zero. This is self-bounding compensation: it does not involve the number of pair steps J at all.

## 4. The nonlinear one-sided witness transport

The exact dissipation identity with S_J≥0 implies

    X_J/2 ≤ f(X_J)−I
          ≤ B_J…B_1[f(X_0)−I]+Z_J.

Hence for the actual physical backward-evolved witness (the final ideal conjugation does not change operator norm),

    ||X_J|| ≤ 2||B_J…B_1[f(X_0)−I]|| + 2 max(0,λ_max Z_J).

The transformed comparison witness f(X_0)−I is PSD, cap one, and normalized trace at most τ(X_0). It is independent of the prefix gates, since X_0 comes from the suffix witness followed backwards through the deterministic terminal prefix noise. It does not matter that f and B do not commute. We are not claiming additive comparison of actual and twirled channels, nor any diamond norm approximation of the twirled channel.

## 5. Exact operational cutoff linkage

For β>5/4 the already audited full theorem applies. For the new range 1<β≤5/4 choose prefix T=ceil(n (ln n)^2). Then with a∼β ln n,

    T/(na)→∞,   npT→∞,   T/t=O(np a ln² n)→0,   np→0.

The remaining t−T suffix is still above entropy threshold with fixed slack. Its actual centered normalized Choi trace norm against replacement by its output on τ is exp(−Ω(S)) with probability tending to one, where S=n/a, by GHOST_CLUSTER_REFINEMENT_CHOI_BETA_ONE.md. The same note provides the noncentered output-on-τ trace convergence. Use the previously proved Uhlmann witness lemma on the pair of actual suffix channels, obtaining a PSD witness M of cap four, normalized trace exp(−Ω(S)), such that every prefix input preparation (including its reference system) has resulting half trace distance bounded by a constant times the square root of the operator norm of the prefix adjoint applied to M. This is the exact complete-reference witness mechanism from the prior PREDICTABLE_PAIR_TWIRL_FULL_SPECTRAL_RANGE.md and BINARY_SPECTRAL_TREE_FULL_LOG_BOUNDARY.md; it requires no fixed-probe restriction. Rescale to cap one. Conditioning on the suffix gates fixes M independently of the prefix.

Start section 1 with this M followed by the terminal actual N†⊗n. It remains PSD cap one after rescaling; its normalized trace is at most exp(C_d np) times its earlier trace because N(I)≤(1+C_d p)I, so the exponential smallness remains. The resolvent transform f(X_0)−I preserves the cap and does not increase its normalized trace.

The product of B_j in physical coordinates is the exact pair-depolarizing comparison circuit as in the prior predictable pair-twirl lemma. Each pair depolarization can be represented by identity with probability 1−η and otherwise a uniformly chosen nonidentity pair Weyl, where η=1−F_e(N)^2=2p+O(p²). Independent iid faults permit selection of a distinguished nonidentity pair Weyl fault, conditional on total K≥1, by choosing one uniformly among them. Conditional on the locations and marks of all the other K−1 faults, the selected location is uniform among all remaining pair slots, and its mark is uniform nonidentity. The probability K=0 tends to zero as npT→∞; expected excluded fraction O(p) tends to zero. All other fixed Weyl faults can be absorbed into the independent exact two-design gates; right or left deterministic factors preserve exact design moments, without any distributional invariance assumption. The prior distinguished-fault smoothing estimate is uniform over these absorbed faults and over the PSD cap-one witness with normalized trace exp(−Ω(S)); its large Chernoff parameter θ of order S is allowed because T/(na)→∞, using second-moment mixing L=C n and residue sample count T/L≫a. Thus the comparison term ||B_J…B_1[f(X_0)−I]|| tends to zero in probability (in final physical coordinates), exactly as proved in UNITAL_DISTINGUISHED_FAULT_FULL_RANGE.md and the operational section of PREDICTABLE_PAIR_TWIRL_FULL_SPECTRAL_RANGE.md.

Section 3 now gives max(0,λ_max Z_J)→0 in probability, conditionally on each good suffix, uniformly in its witness and in J=(T−1)n/2. By section 4 the actual prefix adjoint witness tends to zero in operator norm. The cited Uhlmann lemma therefore gives complete-reference upper distance to the actual suffix restart output. The triangle inequality, applying this same comparison on τ, replaces that output by the actual full-channel restart output Φ_t(τ). The noncentered suffix Choi bound gives its output on τ close to τ, so the τ comparator also follows by the triangle inequality. The infimum over comparators is no larger than the restart distance. Prior entropy converse gives the below-cutoff limit for arbitrary comparator, so all three curves have the stated common exact location.

## Scope, limitations, and credit

The new resolvent-dissipative one-sided transport lemma only requires np→0 after the local full-matching pair twirl. The complete sharp entropy theorem still invokes the prior centered Choi result and full-prefix geometry, which are established here only for fixed β>1. No statement for β≤1, all fixed noise, idle sites, arbitrary non-design gates, growing local dimension, or the critical window follows. Standard Stinespring, Schur complement, resolvent identities, Lieb and Tropp trace log-mgf machinery are credited, together with earlier BHH moment mixing (arXiv:1208.0692), Mele et al. complete forgetting upper (hexagonmath.org/pdf/2612.03973v2), and Dalzell–Hunter-Jones–Brandão (arXiv:2111.14907) measured-output results. The current exact entropy threshold for this fixed polynomial weak-noise regime is a mathematical candidate supported by internal independent proof audits of its prior components; external review and priority remain unconfirmed. AI-assisted research.

