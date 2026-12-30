# Exact actual-Born global-Haar memory and purification law with fluctuating Bernoulli masks

Sai Suhas Rangineeni, December 24, 2026. Supporting TOY MODEL, NOT spatially local native Haar. Complete written proof; independent mathematical audit PASS (including actual Born weighting, lower spectral bins, arbitrary CPTP encoding, and entropy curve); root audit PASS. No full Lean verification or external priority claim. Disclosure: Developed with AI assistance.

## 1. Model and exact exponent

Fix local dimension d≥2, system size L, D=d^L, and 0<p<1. At each integer layer apply one independent GLOBAL Haar unitary on U(D), not a brickwork local matching. Then independently monitor each of the L physical sites in the computational basis with probability p, retaining gates, masks, and actual efficient Born outcomes. Let m be number of monitored sites in that layer; m~Bin(L,p) independently across layers. The measurement is a family of D/R orthogonal projectors of equal rank R=d^{L−m}; the mask specifies their positions. No feedback or intermediate recovery.

All logarithms in this note are NATURAL. Logical dimension K_L≥2, rate r=lim ln K_L/L, assume 0≤r≤ln d and K_L≤D. For r=0 we allow fixed K≥2 or any subexponential K. A passive code is an initial isometry with maximally entangled logical-reference input and a decoder on the physical output plus complete fine classical record at the chosen terminal time. Reliability means entanglement fidelity of the averaged logical channel tends to one. An arbitrary CPTP encoder without a quantum bypass obeys the same converse by §5. The same exponent is achievable in diamond norm after deterministic subcode expurgation, simultaneously for every prefix, as detailed below.

Define
f_L(K)=E_{m~Bin(L,p)} [1{m≥1} min(1,K/d^{L−m})].
Then for deterministic horizons T_L=exp(α L+o(L)), α≥0, the exact threshold exponent (strict inequalities) is

A(r,p)=inf_{0≤x≤1} { D_bin(x||p) + [(1−x) ln d−r]_+ },

where D_bin=x ln(x/p)+(1−x)ln((1−x)/(1−p)) with endpoint conventions.

- If α<A(r,p), a passive code of rate r (including fixed K at r=0) has entanglement fidelity→1; indeed every initial isometry works for this averaged figure of merit, with a suitable record-dependent decoder.
- If α>A(r,p), no such reliable code sequence exists.
- No assertion at threshold equality, nor a strong converse making error tend to one, is needed for the exact supremum exponent.

For 0≤r<(1−p)ln d, A(r,p)>0. Write x_*=pd/(1−p+pd), r_*=(1−x_*)ln d, a_0=−ln[p+(1−p)/d]. Explicitly

A(r,p)=a_0−r                        for 0≤r≤r_*,
A(r,p)=D_bin(1−r/ln d||p)           for r_*≤r≤(1−p)ln d,
A(r,p)=0                           for r≥(1−p)ln d.

At fixed nonfluctuating fraction m/L→p (m≥1), the same proof gives exponent [(1−p)ln d−r]_+. The distinction is the Bernoulli mask large deviations, not a replacement of local Haar by global Haar. The edge cases p=0 (unitary, perfect indefinitely) and p=1 (rank-one measurement after every unitary, no qubit memory after one layer) are separate trivial cases.

We also prove exact exponential-time mean entropy law of maximally mixed input, and actual mean purification threshold, in §§6–7.

## 2. Actual one-step conditional Haar compression

Condition on any prior complete-history branch with pure reference/physical state; its reference density is ρ of rank k≤K. Identify its support with C^k and write the pure state using a Schmidt isometry W:C^k→C^D into physical space. For a fixed nontrivial mask rank 1≤R≤D/d≤D/2, write Q for one output measurement projector, U fresh global Haar. The compressed effect, rescaled to mean identity, is

Z=(D/R) W† U† Q U W,   θ=Tr(ρ Z),

choosing the transpose/conjugation convention in the Schmidt basis so that the conditional reference density is ρ'=√ρ Z √ρ / θ (the transpose has identical Haar compression law). The actual probability of that outcome is (R/D) θ. Haar transitivity makes all D/R outcomes have identical distribution; summing actual probabilities cancels the factor R/D. Thus the exact expected entropy loss conditioned on prior ρ and mask is

ℓ_R(ρ)=E_U θ D(√ρ Z √ρ/θ ||ρ).

Here D is quantum relative entropy. This is because the mean reference state over all outcomes for each U is ρ, and the Holevo identity gives S(ρ)−mean S(ρ'). Zero θ outcomes have weight zero; in fact θ>0 a.s. for nonzero PSD ρ and R≥1. Everything is actual Born, not uniform/postselected measurement outcomes. m=0 produces no loss exactly. Independent masks permit averaging ℓ_R over their original binomial law conditional on each prior branch.

### 2.1 Haar projector moments and concentration

For a Haar rank-R projection P on C^D, the two-copy moment is E P⊗P=A I+B F, with B=R(D−R)/(D(D²−1)) (solve two trace equations); E P=(R/D)I. The compressed rescaled matrix Z therefore has E Z=I, diagonal variance Var Z_ii=(D−R)/(R(D+1))≤1/R (also the familiar scaled Beta(R,D−R) law), and for i≠j,

E|Z_ij|² = D(D−R)/(R(D²−1)).

The latter is ≤2/R and ≥1/(2R) for R≤D/2, D≥2. Consequently E Tr ρ(Z−I)²≤2k/R. Diagonalizing ρ and Cauchy-Schwarz on diagonal-entry covariances gives Var θ≤1/R (weighted sum with weights totaling one). No independence of matrix entries assumed.

We need a uniform fourth-moment bound for the deviation on any fixed k-dimensional compression when k≤2R. For a unit vector v, v† Z v has the scaled Beta(R,D−R) law (D/R) X/S, X=sum of R unit exponential variables, S=sum of D such variables including X. For 0<t≤1, if both |X/R−1|≤t/4 and |S/D−1|≤t/4, the ratio differs from one by <t, so Gamma Chernoff gives tail ≤4exp(−c R t²). For t≥3, upper deviation by t requires either S<D/2 or X/R≥(1+t)/2, giving ≤exp(−cD)+exp(−c' R t). The deterministic bound Z≤D/R allows the first term to be absorbed into exp(−c''Rt) whenever t is within the possible deviation range; for larger t the deviation event is empty. For 1<t<3 use t=1 estimate, adjusting constants; negative deviation below −t is impossible for t≥1. Thus uniformly

Pr(|v†Z v−1|>t)≤C exp(−c R min(t²,t)), t>0.

Use a real 1/4-net of complex unit sphere, size≤9^(2k), and ||Z−I||∞≤2 max_v_net |v†(Z−I)v|. Consequently

Pr(||Z−I||∞>t)≤min(1,C exp(C'k−c'R min(t²,t))).

Integrating fourth tail yields E||Z−I||∞⁴≤C''(k/R)² for k≤2R: choose t0 large constant times sqrt(k/R)+k/R so the exponent above t0 is ≤−c'' R min(t²,t), integrate 4t³ times this tail, bounded by O(R^−2+R^−4), and t0⁴=O((k/R)²) when k/R≤2. Constants universal. All these bounds apply equally to any fixed subspace in prior Schmidt coordinates independent of fresh U.

Let B_k=Z−(Tr Z/k)I on such a k-dimensional compression. For k≥2 and k≤2R, Tr B_k² includes offdiagonal entries, so

E Tr B_k²≥k(k−1)/(2R)≥k²/(4R),
E Tr B_k⁴≤16 k E||Z−I||∞⁴≤C k³/R².

The norm inequality uses ||B_k||∞≤2||Z−I||∞. By Hölder applied jointly to probability and counting over singular values,

E||B_k||_1 ≥ (E Tr B_k²)^(3/2)/(E Tr B_k⁴)^(1/2) ≥ c k^(3/2)/√R.

These are exact probabilistic estimates with uniform numerical constants, not a Ginibre asymptotic approximation.

## 3. Uniform upper bound on entropy leakage

Use natural-log Petz Rényi order-two divergence upper bound D(σ||ρ)≤ln Tr σ² ρ^−1≤Tr σ²ρ^−1−1, on support of ρ. This standard monotonicity of relative Rényi order (or quantum χ² bound) applies even if σ singular. For σ'=√ρ Z √ρ/θ,

θ D(σ'||ρ)≤[Trρ Z²−θ²]/θ
=[Trρ(Z−I)²−(θ−1)²]/θ.

On θ≥1/2 this is at most 2Trρ(Z−I)². On θ<1/2 use Z≤(D/R)I, so σ'≤(D/R)ρ/θ, and operator logarithm monotonicity implies D(σ'||ρ)≤ln(D/R)−ln θ. Weighted by θ, this is at most L ln d+1/e (θ ln(1/θ)≤1/e). Chebyshev Pr(θ<1/2)≤4/R. Thus for k≤K,

ℓ_R(ρ)≤4k/R +4(L ln d+1)/R.

It also satisfies ℓ_R≤S(ρ)≤ln K. Combining, for all prior states of rank≤K, all R≤D/2, there is C_d such that

ℓ_R(ρ)≤ C_d L min(1,K/R).

The constant need not be optimized; the polynomial L factor is harmless for the exponential rate.

## 4. Uniform lower leakage from a spectral bin

This lemma is general and will serve the converse and entropy law. Suppose ρ has a spectral subspace E of dimension k≥2, on which all eigenvalues lie in [w,2w], with bin mass s∈[kw,2kw]. For any fresh global Haar projector measurement rank R≤D/2,

ℓ_R(ρ) ≥ c s² min(1,k/R).

Case R<k/2: every conditional σ' has rank≤R. Its compression to E has kernel of dimension ≥k−R within E. The projector on that kernel has zero expectation under σ' and ≥w(k−R)≥s/4 under ρ. Hence half trace distance≥s/4; quantum Pinsker D≥2 TD² gives a branch lower c s², valid under Born average. This argument only needs a lower eigenvalue bound and does not assume τ normalization.

Case R≥k/2: write Z_E for the fresh Haar projector compressed further to E. For each branch,

||σ'−ρ||_1≥||E(σ'−ρ)E||_1
=||√ρ_E (Z_E−θ I) √ρ_E||_1/θ ≥ w ||Z_E−θ I||_1/θ.

The final inequality follows by applying inverse congruence on E and spectral lower bound w. Set B_k=Z_E−Tr Z_E I/k; subtracting scalar cannot reduce the previous norm by more than factor two, since |Tr(Z_E−θI)|≤||Z_E−θI||_1. Therefore θ D(σ'||ρ)≥(w²/8)||B_k||_1²/θ by Pinsker. Weighted Cauchy-Schwarz and Eθ=1 yield E||B_k||_1²/θ≥(E||B_k||_1)². Apply §2.1 with k≤2R, to obtain ℓ_R≥c w² k³/R≥c' s² k/R. This proves bound since k/R≤2. The random θ includes the entire ρ, not merely the bin; Cauchy-Schwarz uses its exact mean and never assumes independence from the compressed B_k.

The same proof without upper bin eigenvalue assumption gives ℓ_R≥c (w k)² min(1,k/R) for every subspace E with k≥2 and eigenvalues≥w. In particular, when half-trace distance of ρ to π_K is ≤η0=1/16, let E contain all eigenvalues≥1/(2K). Since the total deficit below 1/K is at most η0, at most 2η0 K eigenvalues can be below 1/(2K). Thus k≥(1−2η0)K and w=1/(2K). For K≥2 the integer dimension k≥2, and the inequality yields

ℓ_R(ρ)≥c min(1,K/R)

uniformly on this trace-close set. This covers fixed logical K and growing K.

## 5. Achievability and converse of the passive rate exponent

Let ρ_t be conditional reference density following t layers, starting from π_K through any deterministic initial isometry. The trajectories remain pure on R+physical output. Entropy loss telescopes:

ln K−E S(ρ_T)=Σ_{t=0}^{T−1} E_{history,mask} ℓ_R(ρ_t).

By §3 each term ≤C_d L f_L(K); m=0 contributes zero. Thus if T L f_L→0, the Holevo information of complete record about logical reference E D(ρ_T||π_K)=ln K−E S(ρ_T)→0. Pinsker and Jensen give E||ρ_T−π_K||_1→0. For each actual recorded branch, Uhlmann (or Schmidt map) gives decoder to logical output with conditional entanglement fidelity≥(1−0.5||ρ_T−π_K||_1)^2, hence averaged entanglement fidelity→1. The same estimate holds uniformly over every earlier t≤T. All dynamics before final decoding are passive; record used only by decoder. No approximate Haar substitution is used.

Optional simultaneous diamond-norm upgrade: take terminal recovered logical channel with ent fidelity F_e→1. Its Stinespring isometry W_rec can be compared to ideal identity dilation with a fixed environment vector e such that Frobenius error squared per input dimension ≤2(1−√F_e), by Uhlmann on maximally entangled Choi vector. At least half the logical dimension lies in the spectral subspace of the positive squared-error operator where operator-norm squared error ≤4(1−√F_e). Restrict encoder to this deterministic subspace and postprocess decoded output back to it by a CPTP map fixing the ideal subspace. The Stinespring operator-norm bound yields vanishing diamond error for this subcode (rate unchanged for positive r). At earlier times the decoder can simulate fresh remaining monitored layers with classical internal randomness and then run that terminal decoder; this gives identical averaged recovered channel at every t≤T by independence of future dynamics. This is a decoder simulation, not physical intervention during storage. Fixed K ent-fidelity already suffices for diamond convergence by finite-dimension norm equivalence. The converse below requires only averaged ent fidelity, so applies also to diamond reliability.

For converse, assume terminal average ent fidelity→1 for a sequence of passive codes. In each record branch decoder acts only on the physical system (and record), so trace distance of its logical/reference output to maximally entangled target bounds that of its reference marginal to π_K. Fuchs–van de Graaf and Jensen yield E||ρ_T−π_K||_1→0. Efficient measurement evolution gives matrix martingale E[ρ_{t+1}|past]=ρ_t (average local TP operation on physical leaves reference unchanged). Hence convexity gives E||ρ_t−π_K||_1≤E||ρ_T−π_K||_1 uniformly t≤T. Markov then gives probability 1−o(1) that at each fixed prefix ρ_t is trace-close enough for §4; the o(1) uniform across prefixes, no union bound required. Since next mask independent and fresh U global Haar, E entropy loss per layer≥c(1−o(1)) f_L(K). Telescoping yields

ln K ≥ c (1−o(1)) T f_L(K).

If T f_L grows exponentially in L, this is impossible. Thus no terminal ent-fidelity reliability in that regime, and in particular no simultaneous uniform diamond reliability.

Arbitrary CPTP encoder extension: for an unassisted CPTP encoder with Kraus A_i: C^K→C^D and fixed decoder, input maximally entangled state yields mixture of pure conditional Kraus-branch states |ψ_i> with weights p_i=Tr A_i†A_i/K (ignore zero). Ent fidelity is linear in this mixture, averaged over all monitored records and decoder, so some branch has final conditional ent fidelity→1 along any successful sequence. The initial reduced reference marginal for that pure branch is already trace-close to π_K, because averaging later physically local evolution + decoder preserves it and recovered entangled state has high fidelity. Uhlmann/polar decomposition of the normalized branch coefficient matrix gives an isometry into C^D (extend its partial isometry on unused dimensions since K≤D) whose maximally entangled encoded Choi vector is trace-close to |ψ_i>. Subsequent monitored evolution and decoder are CPTP, hence fidelity remains→1 with this deterministic isometric encoder. Thus the isometric converse suffices for arbitrary CPTP encoding without external quantum memory or entanglement assistance. No “free” encoder-side flag or quantum bypass is introduced.

### Exact exponent evaluation

For K=e^(rL+o(L)), the kth binomial type m/L=x has probability exp(−L D_bin(x||p)+O(log L)) uniformly by elementary binomial type bounds (factor between 1/(L+1) and 1). The min factor is exp(−L[(1−x)ln d−r]_++o(L)) uniformly. There are at most L+1 types. The excluded m=0 cannot change the infimum since p>0 and every minimizer can be taken x≥p (divergence decreases on [0,p], while penalty nonincreasing in x). Thus −ln f_L/L→A(r,p). If α<A then T L f_L→0; if α>A then T f_L≫ln K. This proves threshold.

For r<(1−p)ln d, set x_c=1−r/ln d>p. On x≤x_c objective D_bin(x||p)+(1−x)ln d−r is strictly convex with unconstrained minimizer x_* obtained solving ln[x(1−p)/(p(1−x))]=ln d. If x_c≥x_*, value at x_* is a_0−r by the Bernoulli Laplace transform identity; if x_c<x_*, minimum occurs x_c. On x≥x_c divergence increasing so minimum x_c. For r≥(1−p)ln d objective zero at p. This gives piecewise formula in §1. A continuous strictly decreasing from A(0,p)=a_0>0 to zero on r∈[0,(1−p)ln d].

## 6. Exact global-Haar mean entropy curve at exponential times

Initialize actual system π_D (purify by full D-dimensional reference) and let H_L(T)=E S(ρ_R(T)) in nats. For T≥1 and ln T/L→α≥0,

lim H_L(T)/L = h_global(α),

where for α=0 set h_global(0)=(1−p)ln d, and for α>0 set

h_global(α)=sup({0}∪{r∈(0,(1−p)ln d): α<A(r,p)}).

In particular it is the unique inverse positive rate of A for 0<α<a_0, and zero for α≥a_0. No native local inference.

Lower: if α<A(r,p), §5 codes with rank K=e^(rL+o(L)) give coherent information E S(ρ_R^code(T))=ln K−o(1) because entropy loss tends zero even absolutely. For an efficient flagged instrument, f(ρ_input)=mean conditional physical entropy is concave by entropy perspective. The fresh FIRST global Haar U has exact right-invariance U→UW for every fixed unitary W on input, so f(WρW†)=f(ρ). Haar averaging sends ρ to π_D, hence H_L(T)=f(π_D)≥f(ρ_input). Thus liminf ≥r for every such rate. This is exact actual Born covariance, no annealed normalization.

Upper at α=0: after first layer π_D conditional state is normalized projector rank R, entropy ln R; mean exactly (1−p)L ln d. Later reference entropy is nonincreasing in mean. Together with lower at arbitrary r below this rate, fixed or diverging subexponential T≥1 gives equality.

Upper at α>0: fix r>0 and δ>0. For any prior density with S(ρ)≥(r+δ)L, the mass of eigenvalues with surprisal at least rL and at most C_1 L, C_1=ln d+1, is bounded below by a positive constant depending δ,d. Indeed low-surprisal contribution ≤rL (bound by rL times mass≤1); eigenvalues ≤e^(−C_1 L) contribute at most D·C_1 L e^(−C_1 L)=o(1) since x ln(1/x) increasing in x≤e^−1. The remaining high-surprisal mass ε_hi contributes at most C_1 L ε_hi, hence ε_hi≥δ/(2C_1) eventually. Split that spectral interval into O(L) dyadic bins of eigenvalues differing by factor≤2. Some bin has mass s≥c_{δ,d}/L and rank k≥s e^(rL) because each eigenvalue in it ≤e^(−rL). Thus k≥2 eventually. By §4, for each nontrivial mask rank R,

ℓ_R(ρ)≥c_{δ,d} L^−3 min(1,e^(rL)/R).

Here s²≥c/L² and min(1,k/R)≥min(1,s e^(rL)/R)≥(c/L)min(1,e^(rL)/R), uniformly. The same entropy loss formula applies regardless of ρ spectrum outside bin.

If along a subsequence H_L(T)/L≥r+δ, monotonicity in mean implies each earlier prefix has expected entropy at least (r+δ)L. Since 0≤S(ρ)≤L ln d, it has probability at least a constant depending δ,d of satisfying S(ρ)≥(r+δ/2)L (if r+δ exceeds ln d assertion impossible trivially). On those branches use preceding bin estimate with δ/2 and independent mask. Summation yields

L ln d≥ c_{δ,d} T L^−3 f_L(ceil(e^(rL))).

If α>A(r,p), right side grows exponentially, contradiction. Thus limsup ≤r for every r>0 with α>A(r,p). Continuity and strict monotonicity of A on positive-rate interval give claimed inverse curve by squeezing even if α happens to lie exactly on a threshold for some fixed rate: for rates strictly below its inverse α<A, strictly above α>A. At α=a_0 or larger all r>0 have α>A and entropy density zero. This does not identify boundary-error behavior of a code at exactly α=A(r,p).

## 7. Actual mean purification exponent (not just zero density)

For α>a_0, we can strengthen H_L(T)/L→0 to H_L(T)→0 in nats. For any fixed ε>0, any prior state with S(ρ)≥ε has non-leading eigenvalue mass s_tail≥c_ε/L for sufficiently large L: if leading eigenvalue is 1−s_tail, entropy≤h_2(s_tail)+s_tail ln(D−1), which is <ε when s_tail≤ε/(4L ln d) eventually. Remove eigenvalues ≤e^(−C_1 L), C_1=ln d+1; their total mass ≤e^−L, negligible relative to L^−1. Dyadically bin remaining non-leading eigenvalues into O(L) bins. Some bin has mass s≥c_ε/L².

If such bin has dimension k≥2, §4 gives ℓ_R(ρ)≥c s² min(1,k/R)≥c_ε L^−4/R for 1≤R≤D/2. If bin is a singleton, combine that eigenvector of eigenvalue s≥c_ε/L² with the leading eigenvector (eigenvalue≥s). The general w,k lower of §4 with k=2,w=s gives the same bound, even if their eigenvalues are not comparable (only lower needed). This is uniform over all ρ satisfying S≥ε.

If H_L(T)≥ε along a subsequence, each prefix mean ≥ε, and since S≤L ln d, probability of S≥ε/2 is at least c_ε/(L ln d). Independent mask then gives expected entropy loss per layer at least c'_ε L^−5 E[1{m≥1}/R]. The latter expectation is exactly

E[1{m≥1}/R]=[(1−p)/d+p]^L − [(1−p)/d]^L = exp(−a_0 L+o(L)).

Telescoping bounded by L ln d contradicts α>a_0. Therefore H_L(T)→0, and the mean of 1−λ_max(ρ_T) tends to zero (S≥−ln λ_max≥1−λ_max). For α<a_0 fixed positive, §6 gives positive entropy density, hence mean residual entropy extensive. This supplies exact exponential purification threshold in the natural mean-entropy sense for Bernoulli Model I, NOT a claim about its Lyapunov exponent (eventual complete rank collapse makes finite-L higher Lyapunov exponent ill-defined) or boundary α=a_0.

## 8. Prior-art and scope

The global Haar monitored “quantum dot” is established prior model. *Random-Matrix Models of Monitored Quantum Circuits*, arXiv:2312.09216, https://arxiv.org/abs/2312.09216, explicitly distinguishes Model I (iid per-site Bernoulli measurement count, eventual rank collapse mean p^(−L)) and Model II (fixed pL measurements; no rank collapse). Their Section II and Eq.(26)–(29) analyze fixed-rank Model II Lyapunov purification time exponent (1−p)ln 2 for qubits, and Figure 2 compares to Model I rank-collapse time −ln p. Entropy decay fits their log-rank minus log-time random matrix picture under appropriate approximations. Their subsequent analytic random-matrix treatment explicitly focuses Model II; it does not turn the fluctuating mask actual-Born operational rate exponent above into a fixed-count problem. Our exponent a_0=−ln[p+(1−p)/d] is strictly smaller than (1−p)ln d for 0<p<1 by strict Jensen, and smaller than −ln p, so rare stronger but not complete masks give a distinct earlier effect. Do not equate different definitions of purification time. The finite-dimensional mean-entropy and passive code thresholds here avoid any assumed Gaussian truncation limit or forced uniform outcomes.

Other related prior results include *Scaling Laws of Quantum Information Lifetime in Monitored Quantum Dynamics*, arXiv:2506.22755, https://arxiv.org/abs/2506.22755, exponential lifetimes for typical global Haar/bath-monitored models; and the general purification literature (Gullans–Huse arXiv:1905.05195). These established broad phenomena are not new. The specific proposed supporting result is the exact Bernoulli-mask large-deviation rate/lifetime law and actual mean entropy purification curve with direct finite-D conditional bounds. Specialist historical priority remains unverified. Scope is GLOBAL Haar fresh scrambling each layer; no claim of spatially local Haar positive-phase closure, actual native critical p, or efficient implementation of the global active gates. No broad field rewrite claim.

