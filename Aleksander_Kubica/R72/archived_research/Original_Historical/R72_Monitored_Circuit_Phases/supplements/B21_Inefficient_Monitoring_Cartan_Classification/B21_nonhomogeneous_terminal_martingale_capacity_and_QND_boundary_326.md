# Exact terminal-martingale capacity law for predetermined nonhomogeneous efficient monitoring, and sharp QND obstruction to the homogeneous dark-rank limit

## 1. Setup and theorem

Fix finite input/physical dimension d and a predetermined sequence of efficient instruments, not assumed homogeneous, each with independent reference segment and one Kraus per complete observed label, TP upon averaging. Let F_n be ordered product Kraus amplitude through n record segments. One may also use predetermined continuous Markov efficient dynamics sampled at a sequence of increasing fixed endpoints, retaining all intermediate records, provided suffix composition TP. No feedback, hidden Kraus, or new protected storage. For each n let Q_n,P_n be ordinary independent-use quantum/private capacities of the FINITE-HORIZON recorded channel (n held fixed during memoryless coding). Their equality to maximal mean posterior entropy is the previously audited efficient-channel theorem, valid regardless of how that particular horizon was generated.

Let π=I/d, and under actual Born record law from π define normalized Gram
M_n=F_n† F_n / Tr(F_n†F_n),
on nonzero branches (zero π probability otherwise). Then M_n is bounded matrix martingale, converging a.s. and L1 to a random density M_∞. The exact asymptotic capacities are
[
lim_n Q_n=lim_n P_n
=max_{ho} d E_pileft[	r(ho M_infty)
Sleft(rac{sqrtho M_inftysqrtho}{	r(ho M_infty)}ight)ight],
]
using entropy base2 and zero contribution if trace zero. A code projector P is dark at every finite prefix if and only if P M_∞ P is scalar times P almost surely. Thus exact permanent rank is encoded in essential span of this terminal positive operator, but generally the displayed capacity limit is NOT log₂ of that rank in aperiodic dynamics.

The normalized Gram martingale itself is established trajectory theory, e.g. Benoist–Fraas–Pautrat–Pellegrini arXiv:1703.10773 Proposition2.2 (martingale, limit and change-of-measure density under homogeneous instruments), and Benoist–Pellegrini–Szczepanek arXiv:2409.18655 Proposition3.4 and surrounding text. We give the elementary nonhomogeneous proof and explicit operational terminal-capacity formula; the martingale is PRIOR. No claim of new random-matrix martingale, Kakutani or Cameron–Martin theory. External priority review for capacity interpretation required. No inefficient original capacity formula follows from this alone; an inefficient instrument may use the audited IC auxiliary efficient refinement for an upper bound, not equality in nonhomogeneous settings.

## 2. Exact Born martingale and capacity limit proof

Under actual π law, prefix likelihood density p_n=Tr(F_n†F_n)/d relative to reference. Conditioned on prefix, the appended future label with Kraus K has probability proportional to Tr(K F_n F_n† K†), denominator Tr(F_n†F_n). Therefore
E_π[M_{n+1}|prefix]=F_n†(∫K†K dν)F_n/Tr(F_n†F_n)=M_n.
No homogeneous assumption: each scheduled instrument TP. For any arbitrary fixed input ρ the actual prefix law has likelihood ratio (d	r(ho M_n)) relative to π law. Matrix entries of M_n bounded because PSD trace1, so ordinary finite-dimensional bounded martingale convergence gives M∞ PSD trace1 a.s. and L1. The likelihood ratios also bounded (≤d), so full infinite-record law at ρ has density d Trρ M∞, as can be checked on finite prefix events and extended to generated sigma field. This statement is standard in homogeneous case; here proof uses only each step TP.

For any nonzero branch, output posterior (F_n ρ F_n†/	r(F_nρF_n†)) has same eigenvalues, including zeros, as (sqrtρ F_n†F_nsqrtρ/	r(ρF_n†F_n)) by singular values of F_n√ρ. Thus exact efficient-channel entropy objective at ρ is
f_n(ρ)=d E_π[ g(ρ,M_n)], where
g(ρ,M)=Tr(ρ M) S(√ρ M √ρ /Trρ M).
At trace zero define g=0. The density matrix sets compact, map square root continuous, entropy continuous finite dimension, and at zero trace bound 0≤g≤Trρ M log₂d ensures continuity. Hence g jointly uniformly continuous on compact pairs. Almost sure M_n→M∞ implies sup_ρ |g(ρ,M_n)−g(ρ,M∞)|→0, bounded by 2log₂d, so dominated convergence gives uniform convergence of f_n on input density space. Maxima exist by continuity; uniform convergence exchanges maximum and limit. As Q_n=P_n=max f_n from audited finite-horizon efficient capacity theorem, stated terminal formula follows, including arbitrary entangled coding across independent horizon uses in that theorem. This is not the conditional entropy of a limit actual pure state; M∞ is normalized input-side effect statistic.

For permanent code P, scalar compression at all finite prefixes is equivalent to (P M_n P=c_n P) a.s. under π for every n (zero reference-density branches zero matrices). Closedness gives terminal scalar compression if all prefixes. Conversely bounded martingale is closed by its limit, M_n=E[M∞|prefix]; scalar compression of M∞ implies at every finite n scalar compression of M_n. Exact efficient decoder criterion then gives code at every prefix. For continuous sampling endpoints, prefix integrates future suffix by TP, so exact code at all integer endpoints implies at all intermediate times. Capacity monotone in time by receiver suffix simulation (later channel is a degradation of earlier channel with record); thus the endpoint limit is also the continuous t→∞ limit when endpoint times tend∞. This proves terminal characterization using the sampled martingale without requiring a continuous-time martingale regularization argument. For predetermined nonhomogeneous schedules all finite effect spaces monotonically nested under suffix TP, so some finite horizon realizes their supremal finite dimension ≤d², but no uniform horizon bound or positive-time constancy (unlike homogeneous continuous).

## 3. Sharp discrete QND schedule counterexample

Single qubit, H=0, at step n efficient two-outcome positive Kraus
K_{n,y}=sqrt[(I+y ε_n Z)/2], y∈{±1},
where 0≤ε_n≤ε_max<1 and at least one ε_n>0. Schedule predetermined and not assumed repeating. Each step TP and all commute. Permanent code rank exactly1: any nonzero ε gives a nonscalar effect (if earlier probes nontrivial already done; if earlier ε=0 their matrices scalar), so the whole two-dimensional Hilbert space not dark. Rank1 always trivial.

For π input, record law is equal mixture of two product laws μ_+,μ_- conditioned on initial Z basis bit X=±. Conditional outcome law μ_x(y_n=y)=(1+x y ε_n)/2 independently over n. Posterior qubit diagonal with binary probability p_n=P(X=+|Y_1...Y_n). Max input for entropy at every horizon is π: functional concave by entropy perspective, invariant under conjugating by Z (commutes with every Kraus) and X (swaps all outcome signs), hence full Pauli twirl gives maximum at π. So exact horizon quantum/private capacities equal E h₂(p_n), binary entropy.

The single-step Hellinger affinity of μ_+ and μ_- factors is
a_n=Σ_y sqrt[(1+y ε_n)(1−y ε_n)]/2=√(1−ε_n²).
Kakutani's infinite product dichotomy (Kakutani, “On equivalence of infinite product measures,” Ann. Math. 49 (1948), 214–224, DOI 10.2307/1969123) applies because both one-step probabilities strictly positive. Their infinite product laws equivalent iff ∏ a_n>0, singular iff product0. Since bounded ε_max<1, log(1−x) comparable to −x on x∈[0,ε_max²], so equivalence iff Σ ε_n²<∞. Under mixture, posterior p_n→p∞=P(X=+|full record) by bounded martingale. If equivalent, p∞ strictly between0,1 almost surely, so E h₂(p∞)>0. If singular, record identifies X, p∞∈{0,1} a.s., entropy zero. Dominated convergence proves exact dichotomy:
[
lim_n Q_n=lim_n P_n>0 iff sum_n ε_n²<∞;
quad lim_n Q_n=lim_n P_n=0 iff sum_n ε_n²=∞.
]
Yet permanent rank1 in BOTH cases whenever any ε_n nonzero. In particular choose ε_n=2^{-n-3}>0 for every n: every step is informative, but total squared strength finite and capacity stays positive forever, contradicting any extension of the homogeneous log rank formula to arbitrary nonhomogeneous sequences. Stronger explicit uniform lower when Σ ε_n finite: log-likelihood ratio log(μ_+/μ_- on prefix)=Σ y_n ln((1+ε_n)/(1−ε_n)), absolute bounded by A=Σ ln((1+ε_n)/(1−ε_n))<∞. Hence p_n∈[1/(1+e^A), e^A/(1+e^A)] for EVERY prefix, and capacity≥h₂(1/(1+e^A))>0. By scaling summable positive ε's small, A→0 and limiting capacity can be arbitrarily close to1 bit per independent use, despite no exact forever qubit. Not a contradiction to fixed-system asymptotically unit-fidelity criterion for one raw qubit: many independent imperfect channels can be coded at positive rate even when no individual exact qubit exists.

For completeness, Kakutani can also be replaced in this special Bernoulli setting by elementary likelihood sums: under true X, log-likelihood increments X Y_n a_n' with a_n'=ln((1+ε_n)/(1−ε_n))∼2ε_n, mean ε_n a_n'∼ε_n², variance≤(a_n')². If Σ ε_n² finite, both mean and centered variance sums finite imply almost-sure finite log ratio; if infinite, martingale strong law (variance weighted by cumulative mean squared summable) and Kronecker lemma yield log-ratio divergence in true-bit direction. The established Kakutani theorem is credited and simpler.

## 4. Continuous predetermined weak QND schedule

Let L(t)=√γ(t) Z observed real, H=0, deterministic nonnegative locally integrable γ(t) with positive total (e.g. γ=e^{−t}>0 for all t). Linear amplitude SDE under reference real Wiener Y:
dF=−γ(t)F dt/2+√γ(t) Z F dY.
Commuting diagonal solution has conditional basis likelihoods exp[±2∫₀ᵗ√γ dY−2∫₀ᵗγ ds]. On initial basis bit X=± the actual observed signal is Brownian with drift X·2√γ(t) by finite-time Girsanov (or explicit exponential likelihood), so log-likelihood ratio is (4∫₀ᵗ√γ dY). Under true X this equals (8 X G(t)+4 B_{G(t)}) in law/pathwise time-changed Brownian, G(t)=∫₀ᵗ γ. If G∞<∞, expression converges to finite random variable by continuous Brownian time change, so posterior p∞∈(0,1) a.s. If G∞=∞, Brownian/time strong law gives log-ratio diverges to correct sign, posterior pure. Same symmetry under X sign-flip of record and Z conjugation, concavity gives π maximizer, horizon capacities E h₂(p_t). Exact code rank1 for any G(t)>0 because Gram effect nonscalar at records with nonzero Gaussian statistic (positive probability), yet limiting Q=P positive iff integrated γ finite. Infinite total forces zero.

This is the continuous analogue of Kakutani/Cameron–Martin dichotomy; no claim those probabilistic facts new. Any finite total informative schedule with γ(t)>0 always provides a strict counterexample to extending homogeneous permanent-rank capacity limit or its limiting strong-converse threshold to all time-dependent efficient dynamics.

## 5. Scope

The terminal-martingale expression is exact for efficient predetermined sequences per-use capacities, no homogeneity or irreducibility. It does not give a polynomial algorithm or arbitrary hidden-environment capacity evaluation; M∞ law may be difficult. For inefficient nonhomogeneous instruments, exact IC-refinement preserves permanent code rank each horizon and gives capacity upper from its efficient terminal law, while original exact code gives lower log₂r; they need not coincide. Standard Markov homogeneous theorem is distinct because additional repetitive structure yields exponential top-r concentration making sandwich tight, which the QND examples explicitly rule out in general nonhomogeneous schedules. Independent audit requested.
