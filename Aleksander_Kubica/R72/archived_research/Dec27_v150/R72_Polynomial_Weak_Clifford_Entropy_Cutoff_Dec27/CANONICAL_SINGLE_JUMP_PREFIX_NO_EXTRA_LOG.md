# Removing the extra logarithm for arbitrary CPTP: direct canonical single-jump bin splitting

This extends the root-audited arbitrary-CPTP centered polynomial entropy cutoff from n² p a→0 to **n²p→0**, a=ln1/p=o(n), for all homogeneous arbitrary local CPTP noise at fixed d, independent full perfect matching exact designs on the constant-coverage graphs of BOUNDED_COVERAGE_GRAPH_AND_QUDIT_EXTENSION. Exact leading full reference cutoff 2ln d/S(J_N). It also gives a partial boundary result at p=κ/n²: for any fixed entropy slack c>2ln d, sufficiently small κ depending on c,d,coverage yields complete upper at t p a→c; lower below entropy all κ. We do NOT assert arbitrary-CPTP full boundary for every fixed κ. Main new mechanism: directly extract CPTP mixture from physical exactly-one canonical jump subchannel of a LONG bin, avoiding rare stochastic amplification that demanded all original faults in distinct bins. Uniform no-jump interaction-picture matrix martingale and branch input filters ensure complete approximation.

## 1. Centered suffix proof remains valid

ARBITRARY_CPTP_POLYNOMIAL_CENTERED_BETA_TWO gives E||J_Λ−Λ(τ)⊗τ||_1<=exp(−Ω(n/a)) above entropy. Its Sections1–5 use only n²p→0 (not extra a); the latter arose solely in amplified prefix. In fact n²p=O(1) suffices for these centered Choi estimates: cluster geometric ratios m n/ℓ=O(n²p) bounded constant, sum over at most O(k) decrements bounded C^k, entropy O(k)=o(n) as in unital boundary proof. Same noncentered Choi upper and lower uniform arbitrary comparator via proper rank and output operator cap. Thus above entropy align actual suffix Λ and R_(Λ(τ)) by Uhlmann, witness M positive<=4I, normalized trace<=exp(−c0 n/a) w.h.p. for constant c0>0 depending entropy slack. It remains to smooth this witness in o(t) independent physical prefix.

## 2. Parameters for long canonical singleton bins (p n²→0)

Write R=n²p→0, S=n/a→∞. We can choose Lslow≫a with λ=R Lslow=o(ln S), and Lslow<=n for large n. Explicitly set
    cslow=min[(ln S/(R a))^(1/2), S^(1/10), n^(1/100)],  Lslow=a cslow.
Indeed R a/ln S→0: if a<=3ln n, a/ln S=O(1), R→0; if a>3ln n, R<n^-1 and R a=o(1), ln S→∞. Hence cslow→∞, R a cslow=o(ln S); also Lslow<=a(n/a)^1/10<=n. Let m=ceil(n Lslow), bin locations N=nm, λ=Np=(1+o(1))R Lslow. Probability of exactly one canonical count jump under the scalar binomial weight is
    w=N p(1−p)^(N−1)=(1+o(1)) λ e^-λ
since λ p→0. This scalar weight is NOT assumed actual jump probability pointwise; will show near-uniform effect.

Set ε=Lslow^-1/4, h=min[Lslow^1/8,S^1/4]→∞, B_bins=ceil(h/w), prefix T=B_bins m. Then B_bins w~h→∞, B_bins w ε→0. Total expected scalar jump count volume b=n T p=B_bins λ~h e^λ=S^{o(1)}h=o(S), since λ=o(ln S), h<=S^1/4. Thus T/t=O(b a/n)=o(1). Also log B_bins=o(n) (ln1/λ<=a+O(ln n), a=o(n); λ=o(ln S)), so exponentially good per-bin events union uniformly even if B_bins superpolynomial. m/n=Lslow≫a, crucial final smoothing.

## 3. Uniform no-jump interaction-picture martingale in a bin

Remove deterministic polar dominant Kraus carrier V into gates (full matchings). Actual local normalized categories A0=√(I−Qloc)/√(1−p)=a0 I+B0, a0 real positive, ||B0||=O_d(p), a0=1+O_d(p²), and jump normalized operators A_i=K_i/√p, Σ||A_i||_(2,τ)^2=1, each op<=√d. This is canonical construction already proved.

Within one bin, order disjoint pair gates sequentially within each layer, each followed by its two local noise operators (valid since disjoint). Number gates J=nm/2. Ideal cumulative V_j=U_j...U_1. Normalized all-no-jump physical product U_no,j (using A0 per site after each gate). Define interaction-picture
    Y_j=V_j† U_no,j / a0^(2j), Y_0=I.
Then Y_j=B_j Y_(j−1), with
    B_j=V_(j−1)† U_j† (A0⊗A0 on current pair) U_j V_(j−1) / a0².
Given preceding gates, fresh pair exact1design makes E B_j=I (local normalized trace A0⊗A0=a0²), and ||B_j−I||op<=C_d p. Thus Y_j matrix martingale, though not Hermitian. Stop at first j with ||Y_j−I||>ε. Before crossing, ||Y_(j−1)||≤1+ε, so each stopped increment norm≤C_d p and conditional mean zero. Self-adjoint dilation of increments [[0,X],[X†,0]] has same op norm, mean zero. Standard scalar secant exp(θH)<=cosh(θK) I+sinh(θK)H/K for spectrum [-K,K], conditional mgf<=exp(θ²K²/2)I. Golden–Thompson iteration on dilation martingale then Markov yields
    Pr[max_(j<=J)||Y_j−I||>ε] <= 2D exp[−c_d ε²/(J p²)]
(up to harmless factor2; terminal stopped deviation equals crossing deviation if occurred). D=d^n. This is a full operator norm uniform prefix estimate, no input state chosen.

Here J p²=Θ(n² Lslow p²)=Θ(R² Lslow/n²). We have ε²/(J p²)≫n: equivalent R² Lslow^(3/2)/n→0, true if a<=3ln n since Lslow<=3ln n n^1/100; if a>3ln n, R<n^-1 and Lslow<=n. Thus failure exp(−ω(n)), union B_bins=e^o(n) fine. On success all Y_j within ε of I, invertible, any subinterval product of B-factors equals Y_b Y_a^-1, within O(ε) of I uniformly, with no union over jump positions. Also a0^(nm)=1+O(nm p²)=1+o(ε), by parameter estimates.

## 4. Physical exactly-one jump CP subchannel near a raw normalized jump average

Let C_bin be CP part of actual bin with exactly one canonical jump (any site/time, any nonzero Kraus index), no-jump K0 elsewhere. Let Φ_bin actual bin CPTP, R_bin=Φ_bin−C_bin CP. The normalized C_bin/w is exactly uniform average over one location of normalized category jump path (uses A_i on jump site, A0 everywhere else, sums i). For one jump in pair j0, interaction-picture normalized path factor replaces the corresponding all-no-jump B_j0 by local conjugated A_i⊗A0 on that pair (other site no jump), with scalar a0 factors for all remaining pairs. On uniform martingale success, products before/after j0 within O(ε) of I by Section3. Replacing other-site A0 by I changes operator by O_d(p)||A_i||, negligible. Therefore each path's normalized Kraus differs in op norm O_d(ε) from ideal bin unitary followed in interaction frame by conjugated singleton A_i, uniformly every location and i. Explicit ideal path V_J V_j0† A_i V_j0, embedding A_i at chosen site. Later gates in same physical layer commute with that site, so conjugation can equally use full row ideal prefix V_r. Number possible local i<=d²−1 fixed, op bounded; difference of sandwich CP maps diamond<= (||A||+||B||)||A−B|| (all references), and output difference on I in operator norm obeys same estimate. Summing i and averaging locations preserves O_d(ε) bounds. Thus C_bin/w close in diamond and output-on-I operator norm to
    raw_bin = Ad_(V_full) [avg_(site,row) Ad_(V_r†) Jmap_site Ad_(V_r)],
where Jmap=Σ_i A_i·A_i† normalized Choi trace1, not necessarily TP.

As dominant Kraus orthogonality gives Σ_i|Tr A_i/d|²=O_d(p²), split A_i into scalar+traceless. Removing scalar part and renormalizing traceless CP Tmap to Choi trace1 changes Jmap by O_d(p) diamond and output-on-I op (finite local dimension, Cauchy cross terms); Tmap exactly traceless Choi support, Tmap(I),Tmap†I<=d I. Thus can replace Jmap with Tmap in raw_bin maintaining O_d(ε).

For avg conjugated Tmap, effects and output on I concentrate to I, as one-copy martingale of deterministic traceless bounded local Tmap†I−I and Tmap(I)−I: full matching each layer exact global1design gives conditional mean zero for V_r† H V_r, so same matrix secant argument failure exp[−Ω_d(m ε²)+O(n)] per site/matrix. m ε²=n Lslow^1/2≫n, union n and B_bins=e^o(n) fine. Terminal ideal conjugation preserves norms. On common good bin event,
    ||E/w−I||op<=C_d ε,    C_bin(I)/w <=(1+C_d ε)I,
where E=C_bin†I, and C_bin/w within O_d(ε) diamond of raw_bin built with Tmap. Effect bound follows from diamond adjoint on I plus raw effect concentration. Output-on-I bound uses explicit Kraus op differences above, NOT dimension-dependent diamond-to-op-on-I inference.

## 5. Exact CPTP splitting with scalar weights and small total error

w<=1/e+o(1)<1/2, E≈w I, so E invertible, F=I−E residual effect invertible. Define CPTP maps
    A_bin=C_bin ∘ Ad_(E^-1/2),
    B_bin=R_bin ∘ Ad_(F^-1/2),
where Ad here means sandwich by positive filter (not unitary); TP by respective effects. Then approximate bin by actual convex mixture w A_bin+(1−w) B_bin. Quantify:
    w A_bin = C_bin ∘ Ad_(√w E^-1/2),
and √w E^-1/2=I+O(ε) op by E/w≈I; diamond difference from C_bin≤||C_bin||diamond O(ε)=||E|| O(ε)=O(w ε). Similarly √(1−w)F^-1/2=I+O(w ε/(1−w)), residual diamond diff O(w ε). Hence total bin diamond difference O_d(w ε). On good event, A_bin differs from raw_bin by O_d(ε) diamond (normalized C_bin/w and filter), and
    A_bin(I)<=(1+C ε)I.
Residual output bound: actual physical local N(I)<= (1+C_d p)I deterministically, so Φ_bin(I)<=exp(C_d λ)I, R_bin(I)<=same. F^-1<=1/(1−w−Cwε) I, hence
    B_bin(I)<=exp[C_d λ+C' w] I
using w<1/2, ε small. No residual unitality assumption.

Define fallback arbitrary CPTP A_bin,B_bin on bad bin gates. Independent bins' gate laws preserved. Common good event probability→1 by martingale unions. Telescope actual prefix vs product of these bin mixtures diamond ≤C B_bins w ε→0 on success, expected→0 (bad cost2). Expand mixtures into independent Bernoulli active indicators with weight w per bin, independent gates; number active mean~h→∞, probability at least1 and <=2h tends1. No need typical physical Kraus probabilities! We have approximate CPTP decomposition with verified uniform scalar weights. Conditional any active/residual pattern of <=2h active bins on good outside gates, forward output I amplification across all maps ≤exp[C B_bins(λ+w)+C h ε]=exp[O(b+h)]=exp[o(S)], since b=o(S). Thus adjoint propagation of suffix witness through ANY such outside pattern maintains M'<=4I by CPTP, normalized trace ≤exp[o(S)] Trτ M = exp(−Ω(S)) on suffix-good, even though residual maps genuinely nonunital.

## 6. Selected active-bin smoothing

Choose any active bin (pattern independent gates), condition all outside gate histories and active/residual pattern. In adjoint direction M' fixed independent chosen bin with norm<=4 and trace exp(−Ω(S)) on good outside events. A_bin approximates raw_bin by O(ε) diamond on own good event, so adjoint op difference≤O(ε)||M'||≤O(ε). For raw_bin adjoint factor common ideal V_full† outside, leaving average backward suffix conjugates of Tmap† applied M', exactly as ARBITRARY_CPTP_POLYNOMIAL_FULL_BETA_THREE Section4. Fresh L=C_d,b n stretch 2-moment gap gives conditional CP mean ≤C TrτM' I and sample bound4d. Use large θ∼S=n/a as in centered proof, expected avg op bound exp(−Ω(S))+O(a L/m)=o(1) because Lslow≫a. Restore discarded L rows, union residues exponential tail. For failure of one-copy/nojump bin event pay tiny probability; no conditioning Chernoff on chosen bin success. Outside other adjoints contract op. Average over independent patterns/gates, bad count/gate probabilities→0. Actual prefix close surrogate diamond, so E||Π†M||→0 on suffix-good. Uhlmann pointwise complete bound gives full upper to suffix restart; actual restart follows evaluating τ, dτ upper from prior noncentered Choi output near τ. Lower earlier. Thus arbitrary CPTP entropy cutoff under n²p→0 (extra log removed).

## 7. Partial fixed κ boundary by repeated active contractions

If p=κ/n² fixed κ>0, a~2ln n, choose Lslow=C0 a, m=n Lslow with C0 fixed sufficiently large depending entropy slack c0,d,graph gap. Then λ~2κ C0 ln n. If κ sufficiently small that 2κ C0<1, choose h→∞ slowly (e.g. Lslow^1/8) with h e^λ=o(S=n/a), possible. All martingale/bin-split estimates unchanged, h ε→0. Now selected active bin large-θ bound not individually o(1), but can be made a fixed contraction factor. For an incoming deterministic op cap Rcap>0, sample bound d Rcap. Set θ=c0 S/(2d Rcap), conditional mean μ<=exp(−c0 S) after outside trace amplification (shrink c0 if needed). Then g=μ(e^(θ d Rcap)−1)/(d Rcap) and Markov avg op threshold 2g/θ+C n/(θ j) = exp(−Ω(S))+C' Rcap a/j. Same exp(−Ωn) failure, no issue Rcap tiny because g/θ independent Rcap. Each residue j>=m/(2L), so factor C' a/j<=C''/C0<1/2 if C0 large enough. Raw-to-filtered active adjoint error O(ε) Rcap, restoring rows O(L/m)Rcap; take f<1 fixed overall. Thus on conditional success active adjoint op cap updates R_new<=f Rcap+exp(−Ω(S)), trace stays exp(−Ω(S)) by global output cap already proved. Iterate ALL active bins in backward order, residual adjoints contract op; active count~h→∞, union h polylog failure negligible, deterministic recurrence gives final op→0. Approximation errors same. This yields complete upper at this c>entropy for sufficiently small fixed κ depending c. Not enough to claim exact cutoff for every κ, because C0 may diverge as entropy slack shrinks. Lower below threshold all bounded κ from centered/Choi proof. Unital exact all κ separate.

Historical priority unconfirmed; standard martingale, Kraus decomposition and filtering machinery credited. New direct canonical bin split enables extra-log removal and partial fixed κ boundary, no arbitrary β<=2 result beyond above. AI-assisted research.
