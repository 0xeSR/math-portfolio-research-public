# R72: exact multiglobal-layer entropy-spectrum cutoff for biased thermal reset

Written 2026-12-27; pending independent audit. Depends on prior weighted rectangular flat-chain diamond theorem (strict internal slack), and Gaussian Stiefel reduction. No local-gate-depth or historical priority claim.

## Theorem

Fix q≥1, gauge dimension m≥2, logical dimension K_n→∞ with ln K_n=n a+o(n), a>0. At each of q interposed independent global Haar unitaries the entering gauge is independently prepared in σ_j^⊗n on M=m^n, where σ_j≠I/m (j=1,...,q) are any fixed states, possibly pure, full rank, or uniform on a proper support. The final reset appends any fixed gauge state after tracing the last gauge. In particular identical σ yields q+1 physical parallel reset macro-layers. Let Δ_n be minimum-replacer half diamond, and Δ_tr its value against logical tracial state times the final gauge state. For H_j=S(σ_j), V_j=Var_{λ∼σ_j}(−ln λ), put
    B_tot=q ln m+Σ H_j,  V_tot=Σ V_j.
If B_tot>2a, Δ_n,Δ_tr→0; if B_tot<2a, both→1; if B_tot=2a and V_tot>0, with offsets
    (2 ln K_n−n B_tot)/sqrt(n V_tot)→z
in extended reals, both→Φ_std(z). In particular exact exponential dimensions at equality give 1/2. Convergence in probability over Haar gates. If V_tot=0, the flat proper-support theorem gives instead full MP profile at finite exact ratio (∏(m rank σ_j)^n)/K_n²→λ>0. The identical reset σ case has threshold q(ln m+Sσ)=2ln k with K_n=k^n.

## 1. Reduction to independent weighted Gaussian channels

Partial trace and append section at the initial and final gauge give equality of logical and physical minimum-replacer half diamond exactly, also for the specified tracial-logical comparator, by CPTP pre/post contraction in both directions. See R72_Thermal_Reset_Two_Layer_Cutoff_Dec27 for explicit equalities.

For each j truncate σ_j^⊗n to an eigenbasis support T_j where −ln p_i≤n(H_j+ε_j) with 0<ε_j<ln m−H_j, renormalize. The omitted mass o(1) by LLN; trace error o(1) uniformly independent of reference, so fixed-q telescoping replaces all entering gauges. The support size G_j≤exp(n(H_j+ε_j))=o(M). Fresh Haar restriction to K_n G_j-dimensional input subspace of full K_n M-dimensional physical space is a uniform tall Stiefel matrix. Couple to i.i.d. Gaussian Z_j of variance 1/(K_n M) per entry, normalized on input by (Z_j†Z_j)^−1/2. By net Gaussian Gram concentration under G_j/M→0, the normalization changes the Stiefel map by o_P(1) in operator norm and thus the induced logical CP map by o_P(1) diamond (use trace norm product inequality with arbitrary reference). All couplings independent across fixed q. The resulting logical CP maps are
    T_j(X)=(1/K)Σ_i p_{j,i} G_{j,i} X G_{j,i}†,
where matrices standard complex Gaussian K×K independent across i,j, weights p_{j,i} are renormalized truncated eigenweights divided by M and repeated M times, sum one, max≤1/M. Write T=T_q...T_1. By weighted covariance net lemma, each T_j effect and output T_j(I_K) are I+o_P(1) in op norm. Thus fixed-q telescoping gives original logical CPTP channel o_P(1) diamond-close to T, and positivity gives
    T(I_K/K) ≤ (1+o_P(1)) I_K/K.
All subsequent inequalities on T transfer to original CPTP by this diamond error.

## 2. Arbitrary-comparator lower: correlated paths without support independence

Path α=(i_1,...,i_q) carries weight p_α=∏ p_{j,i_j}; its Kraus product P_α=K^(−q/2) G_{q,i_q}...G_{1,i_1}. Let D=K², w→∞, define heavy paths H={α:p_α>e^w/D}, h=Σ_H p_α. Their number R≤D e^-w. Normalized Choi Z_H=(1/K)Σ_H p_α |vec P_α><vec P_α| is PSD, rank≤R, and bounded above by total Gaussian Choi Z. Crucial point: no independence of different product columns is assumed.

We show Tr Z_H=h+o_P(1). For any fixed path take X_s=K^(-s/2) G_s...G_1, X_0=I; Y_s=Tr(X_s X_s†)/K. Conditionally on X_(s−1), expectation Y_s=Y_(s−1) by independent Gaussian E G_s†G_s=K I. Variance of Y_s conditional is K^(-3) Tr[(X_(s−1)X_(s−1)†)^2]: sum K independent row quadratic forms each variance Tr A², normalization 1/K² for the row sum. Since Tr A²≤(Tr A)^2 this is ≤Y_(s−1)^2/K. Therefore E Y_q=1, E Y_q²≤(1+1/K)^q, so variance ≤(1+1/K)^q−1=o(1). Every path has exactly this law. Weighted sum over H satisfies E|Σ_H p_α(Y_α−1)|² ≤ (Σ_H p_α)^2 sup_α Var Y_α by Cauchy on covariance (or Minkowski in L²), hence o(1) regardless of shared matrices. This proves trace concentration.

Choose Q=1_{Z_H≥e^(w/2)/D} (zero if H empty). Weight omitted ≤R e^(w/2)/D≤e^(−w/2); actual Gaussian Bell acceptance on Q ≥Tr Z_H−e^(−w/2). On other hand Z≥Z_H≥(e^(w/2)/D) Q. Partial trace over reference yields
    Tr_R Q ≤ D e^(−w/2) Tr_R Z
       = D e^(−w/2) T(I/K)
       ≤ (1+o_P(1)) K e^(−w/2) I.
Consequently for every density comparator ω, even chosen from all gates,
    Tr[Q(ω⊗I/K)]≤(1+o_P(1)) e^(−w/2).
Apply same effect to true CPTP channel Bell state (Gaussian perturbation o_P(1) trace). State discrimination yields Δ_n≥h−o_P(1) simultaneously all comparators. This establishes the desired correlated-path lower by tracial baseline operator order, not random-span analysis.

## 3. Exact layer-cake rank decomposition

For each j sort its deterministic positive weights p_1≥...≥p_N>0, put p_(N+1)=0 and α_r=r(p_r−p_(r+1)) ≥0. Telescoping gives Σ_r α_r=Σ_i p_i=1 and p_i=Σ_(r≥i) α_r/r. Let T_j^(r)=(1/(Kr))Σ_(i≤r) G_{j,i} X G_{j,i}† be the flat prefix ensemble on same Gaussian matrices. Exactly as CP maps,
    T_j=Σ_r α_r T_j^(r).
Thus T=E_{R_1,...,R_q} T_q^(R_q)...T_1^(R_1), ranks sampled independently with probabilities α, separate from Gaussian randomness. For every fixed draw rank tuple the flat prefix matrices are independent across stages (same Gaussian probability space, no independence across alternative tuples needed).

We need asymptotics of log R. Couple by sampling R∼α and I uniformly on {1,...,R}. Then P(I=i)=p_i. Since i p_i≤1, −ln p_I≥ln I always. For any u>0,
    P(−ln p_I−ln I>u) ≤ e^-u Σ_(i≤N) 1/i ≤ e^-u(1+ln N).
Conditionally on R, P(ln R−ln I>u|R)≤e^-u by integer count; also ln R≥ln I. Therefore
    P(|ln R+ln p_I|>u)≤e^-u(2+ln N).
Here N≤M m^n≤m^(2n) so choosing u=n^(1/4) makes probability→0 and u=o(sqrt n). In stage j, −ln p_{j,I} has same law as n ln m−ln original eigenweight +ln retained mass, conditional on retained T_j. Conditioning probability→1 and log mass→0. Independently across j, the sum of logs R_j hence differs by o_P(sqrt n) from sums of iid information variables across n sites (each site carries q independent eigenletters, fixed distributions); LLN gives
    ln R_j/n→ln m+H_j=:b_j>0,
CLT gives (Σ ln R_j−n B_tot)/sqrt(n V_tot)→N(0,1) when V_tot>0. The same LLN/CLT holds for product-path information −ln p_α under weight p_α without layer-cake coupling, just independent sampling of each stage index.

## 4. Upper: mixture of supercritical flat chains

Choose a diverging threshold w_n=n^(1/4). Call a deterministic rank tuple good when
    ∑ ln r_j−2 ln K ≥ w_n
and |(ln r_j)/n−b_j|≤ε_n for all j, where deterministic ε_n↓0 chosen slowly enough that random ranks satisfy these rate constraints with probability→1 (from LLN; choose e.g. sequence of quantiles). On every sequence of good deterministic tuples, previous weighted rectangular flat-chain theorem applies: all logical exponents equal a>0, individual environment exponents b_j>0 give strict internal slack, and product ratio e^{≥w_n}→∞. Its Gaussian version yields half diamond to tracial→0 in probability. We upgrade to uniformly small EXPECTATION over all good tuples using elementary uniform integrability: for T_j^(r) Gaussian effect S, r arbitrary≥1, each uniform fixed-vector S quadratic form is mean of K r exponentials. The net upper tail as in weighted covariance proof gives
    P(||S||op > C t) ≤ exp(−c K r t), t≥1,
with universal constants C,c (choose exponential Markov parameter 1/2 on unnormalized gamma then subtract net 2K ln9; pick C large). Thus E||S||op^p bounded uniformly in K,r for every fixed finite p. CP norm, independence across stages and product bound imply uniform L² for flat chain diamond distance to tracial, hence uniform integrability. For any deterministic good sequence expectation→0. If supremum over good tuples did not→0, choose maximizing or near-maximizing bad-expectation tuple per subsequence, contradicting the deterministic theorem. Empty good sets irrelevant.

In fact for all rank tuples satisfying the rate constraints, each r_j→∞ exponentially, so ||S−I||op→0 uniformly in probability by Gaussian net (or deterministic-sequence argument). Uniform integrability then gives E||S||op→1 uniformly; independence and product bound yield E[½||T_q^(r_q)...T_1^(r_1)−R_τ||diamond]≤1+o(1) uniformly on rate constraints. But expectation alone is not sufficient to obtain the precise in-probability bound weighted by bad tuple mass. Use decomposition for each realized Gaussian sample:
    E_R[½||T^R−R_τ||diamond] ≤ Pr_R(not good) + E_R[(½||T^R−R_τ||diamond−1)_+; not good]
       + E_R[½||T^R−R_τ||diamond; good].
For the good term expectation over G→0; Markov gives o_P(1). For rate-constrained nongood, positive excess is bounded by ½(∏||S_j||−1)_+ and its expectation uniformly→0 by same uniform integrability/convergence and independence. Outside rate constraints, product moments give a uniform first moment bound, while rank probability→0, so contribution to expected excess→0. Markov yields o_P(1) for both. Triangle/convexity of diamond and exact decomposition thus prove
    ½||T−R_τ||diamond ≤ Pr_R(not good)+o_P(1).
The true CPTP comparison Δ_tr inherits the bound.

## 5. Asymptotic matching

For strict total exponents B_tot>2a, rank LLN implies Pr_R(not good)→0. If B_tot<2a, heavy product path mass h→1 by information LLN. At equality with V_tot>0, choose w_n=n^(1/4) both places. By product information CLT the lower heavy mass
    h=Pr_α(−ln p_α<2 ln K−w_n)
tends to Φ_std(z); by rank CLT the probability not good,
    Pr_R(Σ ln R_j<2 ln K+w_n or violates rate constraints)
tends to same Φ_std(z). Endpoint atoms irrelevant due to continuity of the Gaussian, and infinite standardized centers follow tightness. Therefore lower and tracial upper coincide asymptotically; since Δ_n≤Δ_tr, both converge as claimed. V_tot=0 means each σ_j flat on a proper support r_j<m; truncation exact no changes, independent Gaussian stages flat with M r_j^n weights, and the previous rectangular flat-chain theorem supplies finite-ratio MP critical limit and strict-side limits.

## Scope

This proves an arbitrary fixed number of global Haar gates/parallel reset layers, including ≥3 biased non-maximally mixed full-rank thermal resets, not local elementary gates or arbitrary CPTP. It treats independent gate randomness and all reference systems/comparators; no assumption of independence of heavy product Kraus paths. Main new proof mechanisms relative to previous notes are correlated heavy-operator spectral test using tracial baseline domination, and exact sorted rank-mixture decomposition whose rank fluctuations match the information spectrum. No claim for maximally mixed full gauge (where tall Stiefel approximation fails), growing q, or nonthermal arbitrary local channels. Primary prior: random quantum channel diamond norms, random tensor-network cut/geodesics and one-shot decoupling/channel resolvability; formal novelty comparison not completed. AI-assisted research and writing.
