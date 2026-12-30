# Sharp complete forgetting at the entropy threshold: local non-Clifford Haar and exact designs

December 27. This replaces the Clifford-only upper proof by a direct Choi operator-norm recursion, and establishes all three previously proved ultraweak profiles for genuinely interacting non-Clifford unitary circuits.

## Theorem (precise class)

Even n qubits on periodic nearest-neighbor chain; alternating full pair matchings; all two-qubit gates independent Haar or arbitrary exact unitary two-design laws (not necessarily identical). Following every layer, independent single-qubit Pauli noise on every site, total nonidentity probability p_n, homogeneous but arbitrary conditional X/Y/Z law (can vary with n). Let Φ_{n,t} be the averaged noisy channel conditional on realized gates, τ=I/2^n, and a_n=ln(1/p_n). Define d_min=inf_σ ½||Φ_{n,t}−R_σ||_diamond and d_τ=½||Φ_{n,t}−R_τ||_diamond. Both distances have the same following limits in probability over gates:

1. **Exponential weak noise / Poisson profile.** If a_n/n→α∈(0,∞), nt p_n→λ∈(0,∞), and ln4/α is not an integer, the limit is Pr[Pois(λ)<ln4/α]. At resonance α=ln4/k0 the lower/upper limits are Pr[Pois(λ)<k0] and Pr[Pois(λ)<=k0]; no finite-density profile claimed.
2. **Subexponential weak noise / entropy threshold.** If ln n=o(a_n), a_n=o(n), and t p_n a_n→c∈(0,∞) with c≠ln4, the limit is 1 if c<ln4, 0 if c>ln4. Thus exact multiplicative threshold depth ln4/(p_n ln(1/p_n)), equivalently ln4/H(Pauli error law) in natural units.
3. **Gaussian critical window.** In regime 2 additionally a_n/[n^(1/3)(ln n)^(2/3)]→∞. Set K_*=n ln4/a_n. If nt p_n=K_*+x sqrt(K_*)+o(sqrt(K_*)) for fixed real x, the limit is standard Gaussian CDF Φ_G(−x).

These are ultraweak noise and superpolynomial/exponential depth regimes. No claim for fixed noise, polynomially weak noise, non-Pauli noise, other geometries without mixing proof, or arbitrary gate schedules. All gates are native 2-site nearest-neighbor, not macro-global gates. Actual restart on τ exactly R_τ by unitality. In contrast to Clifford case, no assertion that τ minimizes at every finite n; asymptotic matching lower uniform over all comparators is proved.

## 1. Primary mixing input and Choi order

Notation D=2^n, q=D², normalized |A>=(A tensor I)|Φ_D> for operators, H0 traceless operator space, Π0 its projector. Let R_0 be uniform conjugation by q−1 nonidentity n-qubit Paulis, so
    J(R_0)=Π0/(q−1),    R_0=(q R_τ−Id)/(q−1).
From BHH arXiv:1208.0692 Lemmas17–18 fixed second-moment gap and alternating-projection estimate proved in NONCLIFFORD_ONE_FAULT_COMPLETE_PROFILE.md Section1, any stretch W of L>=L_n=ceil(C n²) independent alternating full pair layers satisfies
    || E J(Ad_(W† P W)) − Π0/(q−1) ||op <= q^-2
for any fixed site Pauli P≠I; both matrices supported on H0. The proof contracts the full second-moment representation in Euclidean norm and then uses HS dominance of op norm. Thus with δ=(q−1)q^-2<=q^-1,
    E Ad_(W† P W) <=_CP (1+δ) R_0.                     (1)
Composing conjugations of W† P W by any fixed unitary leaves H0 projector and R_0 invariant, so same CP inequality holds. Conditional versions apply when W is fresh independent gate stretch. Here CP order is equivalent to positive-semidefinite Choi order by Choi's theorem. Exact designs suffice because only the conjugated rank-one Choi projector (two-copy unitary moments) is averaged.

For any density J on system/reference D×D with reference marginal τ, (1) implies
    E[(Ad_(W† P W) tensor id)(J)] <= (1+δ)(R_0 tensor id)(J)
      = (1+δ)(I_q−J)/(q−1) <= μ0 I_q,
where μ0=(1+δ)/(q−1)=(1+o(1))/q. This is the crucial dimension-q mean bound, valid for any input J independent of W, NOT merely maximally mixed or fixed probe. We will use it for normalized Choi states after previous averaged-fault bins.

## 2. One fault in a long bin contracts Choi maximum eigenvalue by its sample count

Fix m consecutive layers, with m>=4L_n. Let V_r be noiseless prefix product within this bin through row r, r=1,...,m; each possible fault unitary inserted after row r is V_m V_r† P V_r. Fix a previous normalized Choi state J independent of this bin's gates, with reference marginal τ and ||J||op<=R, R>0. For each fixed site Pauli P and residue class of r modulo L_n, discard the first sample if its initial prefix has fewer than L_n layers. Then successive retained prefixes differ by L_n fresh layers. Define
    X_r=(Ad_(V_r† P V_r) tensor id)(J).
These are PSD, trace1, norm<=R. Conditional on gates through the immediately previous chosen sample (or start for first retained), new prefix stretch is independent, so (1) and its consequence imply E[X_r|history]<=μ0 I_q. In detail V_r=W V_previous, and conjugation by V_previous† preserves R_0; applying CP inequality to J yields bound even though earlier prefixes correlated. No assumption that X_r commute or are independent.

One-sided matrix concentration, proved directly. For PSD X<=RI and θ>0, scalar convex secant on [0,R] gives e^(θX)<=I+[(e^(θR)−1)/R]X. Hence conditional mean mgf <=exp[μ0(e^(θR)−1)/R] I. For S_j=sum of j retained X_r, Golden–Thompson under conditional expectation and iteration yields
    E Tr e^(θ S_j) <= q exp[j μ0(e^(θR)−1)/R].
Take ε=1/n (large n), θ=ε/(4R), B=16n². Markov for λ_max at threshold
    j(1+ε) μ0 + B R/ε
gives probability <= q exp(−B/4): indeed the exponent's mean-dependent term is
    (j μ0/R)[e^(ε/4)−1−(ε/4)(1+ε)]<=0
using e^z−1<=z+z² for 0<=z<=1/4, and additive term −θ B R/ε=−B/4. Thus except with probability q e^(−4n²),
    ||S_j/j||op <= (1+ε) μ0 + B R/(ε j).           (2)
There are at most L_n residue classes and 3n site-Pauli choices; union gives failure <=3n L_n q e^(−4n²). All retained classes have j>=floor(m/L_n)−1>=m/(2L_n) (m>=4L_n). Averaging their PSD matrices by class counts preserves norm bound (2). Restoring the at most L_n discarded rows adds norm at most L_n R/m. Averaging over sites and arbitrary conditional label probabilities preserves the same bound. Terminal noiseless V_m conjugation preserves norm. Thus the normalized Choi state J' after the conditional exactly-one-fault averaged channel for this bin satisfies
    ||J'||op <= A_n/q + f R,    A_n=q(1+ε) μ0=1+O(1/n),
    f=(2 B L_n/ε+L_n)/m=O(n^5/m),                    (3)
with failure probability ζ_n=3n L_n q e^(−4n²). This proof is conditional on all earlier gates and their induced J, as long as independent current bin law and deterministic upper R hold. Reference marginal τ persists because averaged channel CPTP.

## 3. Fault binning and iteration

The total M=nt locations have independent Bernoulli fault indicators. Conditional on exact count k, their set is uniform k-subset, marks independent with stated law. We need k<=n, enough for all three regimes. Partition time into B_n=n^4 bins of equal length m=floor(t/B_n), plus trailing remainder of <B_n rows (if m>=1), discarded in this conditioning. The probability some chosen fault lies in trailing remainder is <=k B_n/t, since each marginal location uniform. The probability any pair chosen locations share one full bin is <=binom(k,2) n m/(nt−1)<=2 k²/B_n. For k<=n in our t superpolynomial regimes, both errors vanish uniformly. Conditional on being in distinct full bins and on chosen set of bin indices, each bin's one location is independently uniform within that bin: uniform distinct subsets on separate product sets have this exact factorization. Marks remain independent. Consequently the conditional averaged physical channel consists of the chosen bins' independent one-fault averaged channels, interspersed with fixed noiseless unitary stretches. This statement is conditional on realized gates, not averaged gates. Distinct bins' gates independent, and their index set independent of gates.

For fixed bin index set, start with maximally entangled Choi pure state (R0=1). Propagate full system Choi state through physical layers; unitary stretches preserve op norm and reference marginal. Apply (3) sequentially to chosen bins with deterministic norm caps
    R_j=A_n/q+f R_(j−1).
Induction conditional on all preceding gate outcomes and on all earlier norm successes gives joint failure <=k ζ_n (tower/union). At end,
    ||J_k||op <= f^k + (A_n/q)(1−f^k)/(1−f).
Here f=O(n^5/m)=O(n^9/t)→0 in all stated regimes. J_k is normalized Choi state of conditional bin-pattern channel, not Choi of random gates average. If q f^k→0, we have J_k <= (1+o(1)) I_q/q.

To convert to full diamond: for any CPTP Λ with J(Λ)<=(1+e)I_q/q, e>0, the map Ψ=((1+e)R_τ−Λ)/e is CP by Choi and trace preserving by subtraction. Hence Λ−R_τ=e(R_τ−Ψ) and half diamond<=e. Thus op domination provides complete reference-uniform upper with no dimension penalty. In (3) recursion we can choose
    e=max(0,A_n/(1−f)−1)+q f^k,
positive (or use e↓0 when zero). Failure costs at most1, and bad bin patterns have probability bounded above. By convexity for fixed gate realization and averaging over all bin-pattern choices, uniformly k<=n,
    E_gates ½||Φ_(K=k)−R_τ||diamond
       <= k B_n/t + 2 k²/B_n + k ζ_n
               + min(1,max(0,A_n/(1−f)−1)+q f^k).          (4)
No union over exponentially many bin choices is needed: average the conditional estimates over choices independent of gates; Markov at end on expected conditional diamond. In particular when k ln t−O(k ln n)−n ln4→+∞, the RHS→0. This replaces earlier Clifford collision method and works for actual Haar/exact 2-design gates.

## 4. Sparse-heavy lower uniform over arbitrary comparators, without Pauli covariance

For k faults, conditional Choi state is a mixture of at most 3^k binom(M,k) pure unitary Choi vectors, regardless of gate choice (fault paths need not be orthogonal). For an integer cutoff k_h<=M, let Q be projector onto span of all paths with counts <=k_h. Rank r<=Σ_{k<=k_h}3^k binom(M,k)<= (k_h+1)(3M)^k_h. The true Choi state J has Tr J Q >= Pr[K<=k_h]. All true channels are unital, so system marginal of J is exactly τ.

For any output comparator ω, choose scalar s>1 and let P be the output spectral projection onto eigenvalues of ω <=s/D. The complement rank <=D/s because Tr ω=1. Thus true Choi tail Tr[J(I−P)⊗I]<=1/s using system marginal τ. Let T=(P⊗I)Q(P⊗I), a valid effect. Gentle projection (valid for unnormalized projection) gives
    Tr[J T] >= Pr[K<=k_h] − 2/sqrt(s).
On comparator Choi ω⊗τ, the restricted state (PωP)⊗τ <=s I_q/q, so
    Tr[(ω⊗τ) T] <= s r/q.
Consequently min over all comparators half diamond >= Pr[K<=k_h]−2/sqrt(s)−s r/q, using the same normalized Choi probe and comparator-dependent allowed effect. If r/q→0, choose s=(q/r)^(1/2) (or any s→∞ with sr/q→0) giving uniform o(1) loss. This argument avoids assuming twirling covariance for non-Clifford path mixtures. A form of the same marginal low-rank test is standard/used in our earlier general global entropy converse; new upper is (3)–(4).

## 5. Derive all three profiles

Exponential regime: ln t/n→α, binomial K⇒Pois(λ). For fixed k with kα>ln4, q f^k→0 since ln f<=−ln t+O(ln n), so (4) gives expected conditional diamond→0. For fixed heavy cutoff k_h satisfying k_h α<ln4, r/q→0 uniformly and section4 yields lower. Split mixture into k<=floor(ln4/α), light fixed k up to J, tail k>J; convexity and Markov give same proof as Clifford PROOF_NOTE.md. Let J→∞; exact nonresonant Poisson limit both d_min,d_τ. At critical k0 use strict inequalities for sandwich. More generally r/q→0 includes critical if M^k0/q→0, and q f^k0→0 includes light if t^k0/q grows faster than the polynomial factor (n^9)^k0 with fixed constants; finite-density case unresolved.

Subexponential regime: ln t=a_n+O(ln n), ln M=a_n+O(ln n), mean μ=(c+o(1)) n/a_n→∞, K/μ→1. For c>ln4 choose c_->ln4 below c; typical k>=c_- n/a_n and <=constant n/a_n<n. Then ln(q f^k)<=n ln4−k a_n+O(k ln n)≤−Ω(n) uniformly. (4) gives expected true mixture half diamond→0. For c<ln4 choose c_+<ln4 above c; k_h=floor(c_+ n/a_n) captures all but o(1) fault probability, and ln(r/q)≤k_h a_n−n ln4+O(k_h ln n)≤−Ω(n); section4 lower tends1. H(Pauli law)=h(p_n)+p_n H(mark)=p_n(a_n+O(1)) uniformly marks. Thus exact multiplicative entropy threshold.

Gaussian regime: K_*=n ln4/a_n→∞, K_* ln n=o(a_n sqrt K_*) by assumed scaling. For δ>0 choose heavy k_-=floor(K_*−δ√K_*), light k_+=ceil(K_*+δ√K_*). Heavy rank log ratio<=−δ a_n sqrt K_*+O(K_* ln n)→−∞; light range k_+<=k<=2K_* (<n eventually) has ln(q f^k)<=−δ a_n sqrt K_*+O(K_* ln n)→−∞ uniformly. (4) upper and section4 lower sandwich in probability between binomial masses Pr[K<k_+] and Pr[K<=k_-], up to o(1) (K>2K_* probability→0). Standard Lindeberg binomial CLT since variance μ(1−p_n)→∞ gives respective limits Φ_G(−x+δ), Φ_G(−x−δ). Let δ↓0. All cases bounded distances also converge in expectation.

## 6. Prior and exact contribution

Direct prior Dalzell–Hunter-Jones–Brandão arXiv:2111.14907, https://arxiv.org/abs/2111.14907, proves local weak-noise white-noise approximation for measured output; same periodic architecture, including 2-design-related analysis and Pauli-scrambling intuition. BHH arXiv:1208.0692 provides local moment spectral gap. Mele HexagonMath v2 https://hexagonmath.org/pdf/2612.03973v2 establishes broad full-diamond logarithmic upper at fixed noise and different weak-noise upper; not the above exponentially/superpolynomially weak entropy threshold. Earlier random code hashing and random channel decoupling literature relevant but no exact same multiple-native-gate full-diamond profile located in targeted searches. The new candidate mechanism is conditional one-fault-bin Choi max-eigenvalue shrinkage and product iteration to the entropy threshold, removing Clifford assumption entirely. No historical-priority claim before independent primary review, and no claim at physically ordinary fixed/polynomially weak noise, no non-Pauli extension.

AI-assisted mathematical research and writing.
