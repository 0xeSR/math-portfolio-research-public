# R72: entropy and fluctuation cutoff for weighted Gaussian random channels

Prepared 2026-12-27. Full reference / minimum over replacers, not arbitrary spatially local circuits. Written proof, pending root audit and primary literature overlap check.

## 1. Ensemble and theorem

Let A=A_n, B=B_n→∞ be integer input/output dimensions, D=AB. Let the finite probability weights p_i=p_{i,n} sum to one. Independently sample B×A standard complex Gaussian matrices G_i (entries mean zero, E|G_{ixy}|²=1) and form the CP map
    L(X)= (1/B) Σ_i p_i G_i X G_i†.
Let S=L†(I_B). When S is invertible put Φ(X)=L(S^(−1/2) X S^(−1/2)), a CPTP map. Assume
    (A/B) max_i p_i →0.                                  (1)
Let Δ=inf_ω ½||Φ−R_ω||_diamond. For an arbitrary diverging sequence w_n→∞, partition the indices into:
    H={i:p_i> e^{w_n}/D},   Lgt={i:p_i<e^(−w_n)/D},
    M=remaining indices.
Write h,l,m for their total masses. Then, in probability,
    h−o(1) ≤ Δ ≤ h+m+o(1).                              (2)
The upper bound also holds against the deterministic tracial replacer on B. More precisely the o(1) terms are random quantities converging to zero in probability. Thus whenever middle mass m→0, both minimum-replacer and tracial-replacer half diamond converge to h (interpreted as a difference Δ−h→0 even when h varies).

In particular, p_i are the probabilities of n i.i.d. letters of a fixed finite probability distribution p, excluding zero entries. Suppose p has positive Shannon entropy H, variance V=Var(−ln p_I)>0, and (1) holds. If (ln D−nH)/sqrt(nV)→z in the extended reals, the limit of Δ is the standard Gaussian cdf Φ_std(z) (z=±∞ gives 0 or 1). Take w_n=n^(1/4). This includes exact critical limit 1/2, and entropy-rate threshold H versus lim ln D/n with strict margins. Criterion (1) for A=exp(an+o(n)), B=exp(bn+o(n)) is ensured by a−b<H∞(p). If V=0 the information spectrum is a point; (2) resolves strict exponential rates and the intermediate flat finite-ratio MP law is covered by the prior strict rectangular single-layer theorem. No claim made here for positive middle mass absent further spectral analysis.

## 2. Gaussian weighted sample bound (elementary net)

For independent standard complex Gaussian vectors z_i in C^d and nonnegative weights c_i summing at most one, write Q=Σ_i c_i z_i z_i†, q=Σ_i c_i, c*=max c_i. If d c*→0, then ||Q−qI||op→0 in probability. If there are no positive weights this is immediate. For a fixed unit vector v, the variables |v† z_i|² are independent unit exponentials. For |t|c*≤1/2,
    ln E exp[t(v†Qv−q)] = Σ_i (−t c_i−ln(1−t c_i))
      ≤ t² Σ_i c_i² ≤ t² c*.
For any fixed δ∈(0,1), Chernoff with ±δ/(2c*) gives two-sided probability ≤2 exp(−δ²/(4c*)). A real 1/4 net of the complex unit sphere has cardinality at most 9^(2d), and the Hermitian operator norm is at most twice the maximal absolute quadratic form on that net (approximate a maximizing eigenvector, two error terms of total ≤||Q−qI||/2). Under d c*→0 the net event tends to zero for every fixed δ, proving the assertion. This argument handles arbitrarily many (finite) weighted vectors and does not need a union over their number.

Apply it to each of the three fixed submaps L_T, T∈{H,M,Lgt}, whose effects are sums of independent row vectors in C^A with weights p_i/B, each repeated B times. Equation (1) implies
    ||S_T−mass(T) I_A||op=o_P(1),    ||S−I_A||op=o_P(1).
In particular S invertible w.h.p. and the overall Gaussian prefilter changes the CP map by o_P(1) diamond: for F=S^(−1/2),
    ||L∘Ad_F−L||diamond ≤ ||S||op ||Ad_F−id||diamond
      ≤ ||S||op ||F−I||op (||F||op+1).
Here the diamond norm of a CP map is the op norm of its effect, and the filter inequality follows by writing FXF−X=(F−I)XF+X(F−I) also with an ancilla. Thus we may bound Δ using the unnormalized Gaussian CP map plus these negligible errors.

## 3. Light part

Use normalized Bell state on A⊗A and let J_T=(L_T⊗id)(Bell). Vectorization of G_i gives standard Gaussian z_i∈C^D, with J_T=(1/D)Σ_T p_i z_i z_i†. The light weights satisfy D max_{Lgt} p_i ≤ e^(−w_n)→0, hence by Section 2
    ||D J_Lgt−l I_D||op = o_P(1).
Let ε be that norm. The Choi criterion for CP gives
    −ε R_τB ≤_CP L_Lgt − l R_τB ≤_CP ε R_τB.
We explicitly justify diamond control: for any state ρ_AR, output difference X satisfies −Y≤X≤Y with Y=ε τ_B⊗ρ_R PSD. For every Hermitian X with these inequalities, ||X||1≤Tr Y because the positive and negative spectral projections P_+,P_- obey Tr P_+X≤Tr P_+Y and −Tr P_-X≤Tr P_-Y, and P_++P_-≤I. The diamond norm of a Hermiticity-preserving map equals the supremum over density inputs with unrestricted finite ancilla (standard channel discrimination identity, also valid for HP differences by Hermitian dilation and Jordan decomposition). Consequently
    ||L_Lgt−l R_τB||diamond ≤ ε=o_P(1).
For H and M together, CP norm gives
    ||L_H+L_M−(h+m) R_τB||diamond
       ≤ ||S_H+S_M||op+h+m =2(h+m)+o_P(1).
Triangle and the prefilter estimate establish the upper bound in (2) for the tracial comparator.

## 4. Heavy part: uniform lower bound against arbitrary replacers

Let r=|H|≤D e^(−w_n) since each weight exceeds e^w/D. If r=0 the lower bound is trivial. Otherwise let P be the orthogonal projector onto span of its r Gaussian Choi columns and Z the D×r matrix of those columns. The nonzero spectrum of D^(−1)Z†Z concentrates at one: apply Section 2 in dimension r to the D independent rows with weight 1/D, since r/D→0. With probability→1,
    P=Z(Z†Z)^(−1)Z† ≤ 2 ZZ†/D.
Partial trace over the input reference turns ZZ† into WW†, where W is the B×(rA) matrix obtained by stacking the A columns of each reshaped z_i. Its entries are independent standard Gaussians. A fixed-vector scalar argument bounds ||WW†||op ≤ C(B+rA) with probability→1 for a universal C: for any fixed v, v†WW†v is Gamma(rA,1), and exponential Markov at t=1/2 gives Pr(v†WW†v>T)≤exp(−T/2+rA ln2). Take T=20(B+rA), union over 9^(2B) net points, then op norm ≤2T. Thus
    sup_ω Tr[P(ω⊗τ_A)] = (1/A)||Tr_R P||op
      ≤ 2C(B+rA)/(AD)
      = 2C(1/A²+r/D) = o_P(1).
This step holds simultaneously for all density ω on B, including comparator chosen after all matrices are observed.

On the other hand Tr[P J_L] ≥ Tr J_H = (1/A)Tr S_H = h+o_P(1) with J_L the total Gaussian Choi. Passing to normalized TP Φ changes Choi trace norm by o_P(1). Test on P yields trace distance between J_Φ and ω⊗τ_A at least h−o_P(1), uniformly over ω (trace distance is the maximum over effect tests for states). Maximally entangled input is admissible for diamond, proving lower bound (2). In all-r=0 subsequences choose P=0; upper/lower estimates remain valid.

## 5. Product spectrum, critical scale, interpretation

For independently drawn letters with law p, the mass of any set of indices equals probability for the corresponding n-letter sequence. Define L_n=Σ_{j=1}^n (−ln p_{I_j}). Then
    h=Pr(L_n<ln D−w_n),
    m=Pr(ln D−w_n≤L_n≤ln D+w_n)
up to immaterial endpoint convention (write strict heavy, strict light). For positive V the iid CLT and w_n=o(sqrt n) establish h→Φ_std(z), m→0 whenever standardized center converges to finite z, by continuity of the Gaussian CDF. For z→±∞ the tightness of centered standardized sum implies h→1/0, m→0. Plugging into (2) proves the full minimum-replacer limit and equal tracial limit. In contrast to averaging over uncontrolled comparator orientations, the lower-rank test holds uniformly over all reference-independent density comparators.

The theorem concerns the exact ensemble defined above, which is a nonuniform random Kraus model made TP by global input normalization. It is not a generic Stinespring dilation with a fixed mixed environment and a Haar unitary, because those Kraus blocks are correlated; nor is it a statement about arbitrary local noisy circuits or nonunital tensor-product physical noise. Weight distribution influences the full-diamond forgetting threshold through its information spectrum, not its collision entropy, and the exact critical Gaussian profile is distinct from the flat-rank MP crossover. Primary related work includes weighted random covariance matrices, random quantum channels and one-shot decoupling / channel resolvability. Historical priority is not asserted. AI-assisted research and writing.
