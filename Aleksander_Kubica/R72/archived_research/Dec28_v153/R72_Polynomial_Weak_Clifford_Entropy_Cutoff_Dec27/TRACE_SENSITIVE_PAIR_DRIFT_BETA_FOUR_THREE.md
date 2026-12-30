# Full arbitrary CPTP entropy cutoff at fixed β>4/3: trace-sensitive drift and physical binary tree

December 28. This removes the β>3/2 operator-norm comparison restriction of PREDICTABLE_PAIR_TWIRL_FULL_SPECTRAL_RANGE by a trace-sensitive matrix martingale bound and repeated exact clipping on ACTUAL physical prefix blocks. We no longer require actual-twirled max norm difference small in each block; only high spectral part has exponentially improved normalized trace RELATIVE to incoming tiny trace. Twirled comparison high trace comes from distinguished fault among many; actual drift error gains additive variance inverse. Binary cap tree over many independent physical blocks accumulates gains, with no approximate CPTP bin-split cost.

## Theorem

Fixed local d, even n, connected graph with constant edge coverage and FULL perfect matching independent exact 2-design layers, homogeneous arbitrary local CPTP N_n, p=1−λmax normalized Choi, a~β ln n with fixed β>4/3. If t p a→c∈(0,∞), c≠2ln d, all min/restart/τ complete half diamond→1 below2ln d,0 above, in probability. Exact leading t*=2ln d/S(J_N). Includes ordinary weak nonunital AD and arbitrary carrier, arbitrary exact design laws (not only Haar). For β>3/2 previously proved; new 4/3<β<=3/2 including β=3/2. No full β<=4/3 claim. Centered Choi exact entropy already all β>1 by GHOST_CLUSTER_REFINEMENT, used here.

## 1. Suffix witness and block parameters

Above entropy c>2ln d, centered Choi actual suffix Λ after keeping o(t) prefix satisfies E||J_Λ−Λ(τ)⊗τ||_1<=exp(−Ω(S=n/a)), and output Λ(τ)→τ by noncentered bound, from regularity centered/ghost notes. No physical tail diamond assumption. Remove deterministic dominant polar carrier V into subsequent full matching gates as prior, preserves arbitrary exact design moments (not law invariance), final product unitary harmless. Align actual suffix Λ,R_(Λ(τ)) on Bell, PSD witness M<=4I, normalized trace<=exp(−c0 S) w.h.p., independent prefix. Pointwise all-reference bound after prefix Π half diamond≤||Π†M||op^1/2.

Focus 4/3<β<=3/2. Choose physical independent prefix blocks each length m=ceil(C0 n) with FIXED C0 large depending only d,coverage moment gap, to be specified twirl tail. Define block expected impurity volume
    b0=n m p=Θ(n²p)=n^(2−β+o(1)),
    V0=1/(n m p²)=Θ(n^(2β−2+o(1))),
    v_n=min(S,V0).
Then b0=o(v_n) because b0/V0=Θ(n^4 p³)=n^(4−3β+o(1))→0 and b0/S=n^(1−β+o(1))O(lnn)→0. Also ln n=o(v_n), v_n²/n→∞ (β>4/3 gives 4β−4>1), v_n=o(n). Later take r=ceil(C_* n/v_n) blocks with fixed sufficiently large C_* depending entropy slack/d. Then r→∞, r=o(v_n), depth T=r m=O(n²/v_n)=o(t), total b_total=r b0=o(S). Verify both:
    n²/(S t) = O(n p a²)=n^(1−β+o(1))polylog→0,
    n²/(V0 t) = O(n^4 p³ a)=n^(4−3β+o(1))polylog→0;
taking max for min v. And b_total/S≈O((n/v)*(n²p)/(n/a))=O(n²p a/v), equals O(n p a²) if v=S or O(n^4p³ a) if v=V0, both vanish. Thus actual suffix depth ℓ=t−T preserves c. This works even β=3/2 with subleading n^o(1) factors. We will split binary tree at every physical block, no activation mixture for actual circuit.

## 2. Trace-sensitive predictable pair-twirl comparison for one block

Fix PSD input X_in<=Rcap I, relative normalized trace Trτ X_in/Rcap<=e^-u with u≥c0 S/4. Independent chosen block gates. By homogeneity normalize Rcap=1 in analysis, restore later. Use backward interaction grouping of root-audited PREDICTABLE_PAIR_TWIRL_FULL_SPECTRAL_RANGE:
- Begin both actual and comparison with SAME terminal original local adjoint noise (X_0=Y_0=N†⊗n(X_in)), PSD<=I, trace ≤exp(C np)e^-u (local N(I)<=1+Cp).
- Process fresh U_j† then prior N†, interaction frame with V product already processed later ideal layers; actual random pair map L_e=Ad_V Ad_Ue (N†⊗N†) Ad_Ue† Ad_V†, conditional mean bar L_e=Ad_V D_pair† Ad_V†, bistochastic Haar pair depol. Sequential reveal independent pair gates, same exact coordinate and independence as prior proof. Actual X'=L_e X, comparison Y'=bar L_e Y. After groups update V=V U_j, final ideal U1†. Comparison physical adjoint acts on terminal X0 by unital pair-depolarizing comparison prefix with U1 ideal only, then U_j+D_j for j>=2; same actual ideal gates. We omit no terminal noise in comparison here; both share input X0, so A0=0.
- Both X,Y PSD cap1. Across any actual block segment, normalized trace of X<=exp(C b0)e^-u, deterministic via N(I) cap and unitary gates; Y trace constant after terminal (mean maps trace preserving), hence same bound. Let μ_* = exp(−u+C b0) upper for both.

At each random pair step let A=X−Y Hermitian, B=bar L(A), D=L(X)−bar L(X) conditional mean-zero Hermitian. Norm D<=K=C p, because actual and mean near Id in complete op norm O(p). Additional crucial estimate normalized HS:
    Trτ D² =||D||_(2,τ)^2 <= C p² ||X||_(2,τ)^2 <= C p² Trτ X <= C p² μ_*.
Justification L−bar L induced HS norm O_d(p) on pair's local operator space (finite fixed dimension, local carrier removed K0−I O(p), jump CP terms O(p)), tensor identity extends HS induced norm exactly (Hilbert-space tensor norm), global V/unitary conjugation is HS isometry. Thus this bound holds pointwise, arbitrary correlated global X, not only fixed local input. Also τ|B|≤τ|A|≤τX+τY≤2μ_* by mean map CP/TP trace norm contraction.

For θ>0 define nonnegative trace functional
    Fθ(A)=Trτ(e^(θ A)−I−θ A).
Under bistochastic mean bar L, scalar eigenvector Jensen as prior and trace preservation imply Fθ(B)<=Fθ(A). Conditional functional calculus bound e^(θD)<=I+θD+C θ² e^(θK) D² (Taylor scalar remainder for |D|<=K); E D=0. Golden–Thompson:
    E[τ e^(θ(B+D))|past]
       <=τ[e^(θB) E e^(θD)]
       <=τ e^(θB)+C θ² e^(θK) τ[e^(θB) E D²].
For PSD E D²<=K²I,
    τ[e^(θB) E D²] <=τ E D² + K² τ(e^(θB)−I)_+
                      <= C p² μ_* + K²[Fθ(B)+θ τ|B|].
First inequality e^(θB)≤I+(e^(θB)−I)_+; trace against positive. Second scalar positive part bound: for x≥0, e^(θx)−1=(e^(θx)−1−θx)+θx; for x<0 positive part0, Fθ nonnegative. Sum normalized eigenvalues. Since conditional E τA'=τB=τA, subtract linear trace term. Thus
    E[Fθ(A')|past]
       <=(1+C θ² p² e^(θK)) Fθ(A)
          + C θ² p² e^(θK)(1+θ) μ_*.
No trace-exp operator convexity asserted.

Number random pair steps J=(m−1)n/2=Θ(nm). Choose θ=c1/(n m p²)=c1 V0 with small absolute c1>0 (dependent d, fixed threshold chosen below). Then θK=O(V0 p)=O(1/b0)→0, so e^(θK) bounded. Iterate from A0=0, F0=0:
    E Fθ(A_J) <= C μ_* (1+θ) θ² n m p² exp(C θ² n m p²).
Constants independent u. In exponent θ² nmp²=c1² V0; pre-factor log O(log n) since fixed β gives V0 polynomial, cap fixed. At fixed positive threshold α=1/4 (or smaller), for eigenvalue x≥α, fθ(x)=e^(θx)−1−θx>=e^(θx)/2 for large n (θ α→∞). Since ||A||<=2, 
    Trτ(A−αI)_+ <=4 e^(−θα) Fθ(A).
Hence choose c1 small so −c1 α+C c1²<−c2<0, derive
    E Trτ(A−I/4)_+ <= exp[−u+C b0−c2 V0+O(ln n)]
                           <=exp(−u−c3 V0),
using b0=o(V0), ln n=o(V0). This is **trace-sensitive additive exponent gain**: retains incoming factor e^-u. It does not assert max norm of difference small (dimension D factor absent because normalized trace tail). Restoring Rcap by homogeneity gives
    E Trτ(A_phys−Rcap/4 I)_+ / Rcap <=exp(−u−c3 V0).       (A)
Final ideal conjugations leave spectral tails invariant. Conditional every fixed witness with trace bound; no supremum over witnesses.

## 3. Twirled comparison gives strong high-tail trace gain in same actual-length block

Comparison physical channel (after terminal original noise applied to X_in) first ideal U1, then independent pair depolarizing after each full matching U_j, j>=2. Pair depol impurity η=1−F_e(N)^2=2p+O(p²), stochastic nonidentity pair Weyl. Expected background faults ~np m≈b0→∞. Use distinguished pair fault among arbitrarily many as root-audited prior: condition count k≥1, fix all but one locations/marks, absorb them as deterministic pair unitary factors into ideal gates (preserve exact design moments and independence). Selected location uniform among remaining pair-time slots; compare to full uniform over all slots, excluded fraction average O(p). More precisely for every fixed gate realization, conditional output difference op≤2Rcap excluded frac; averaging count/background weights deterministic total≤O(p)Rcap. K=0 component weight exp(-Ω b0), op≤Rcap; can place entirely below low threshold. No assumption quiet intervals. Terminal N† tensor n applied to initial X_in independent block gates, cap Rcap and relative trace exp(−u+O(np)); use as witness for twirl smoothing.

For fictitious full uniform distinguished fault, fix pair slot per row and mark deterministic traceless unitary varying support, process backward suffix residues with L=C_bd n fresh moment gap. Retained samples j>=j0=floor(m/L)−1, fixed as large as desired by C0. PSD sample cap Rcap (unitary) and conditional mean ≤C Trτ X0 I≤C Rcap exp(−u+O(np)). Set θ'=u/(2Rcap) (or smaller fixed coefficient), conditional mgf g<=C exp(−u/2+O(np)). For each residue average high tail at threshold Rcap/8 (use H_res=Y_res 1_{>threshold}) normalized trace relative cap expected <=exp(−c4 u j0), by normalized trace exponential Markov (MULTIBIN_SPECTRAL_TAIL_BOUNDARY). Weight sites/marks/residues, restore discarded row fraction O(L/m)Rcap, choose C0 large so this ≤Rcap/16. Then fictitious one-fault average adjoint output <=(3Rcap/16)I+H, EτH/Rcap<=exp(−c4 u j0). Average over fixed background patterns and counts (convex positive operators), excluded and K=0 total scalar cost O(p+e^-b0)Rcap, for large n ≤Rcap/16. Therefore actual full comparison adjoint Y_phys on terminal X0 satisfies
    Y_phys <= (Rcap/4) I+ H_Y,    E Trτ H_Y/Rcap<=exp(−g0 u),      (B)
for fixed g0>1 (say≥2) by choosing m/n=C0 large enough j0. H_Y defined as weighted positive high pieces from conditional averages, not necessarily actual spectral tail, sufficient Loewner upper. All expectation conditional on fixed X_in only; background gates may be correlated across terms but linear expectation/convexity, no joint independence assumption. Raw all comparison maps CPTP unital, cap exact.

## 4. Exact binary split of ACTUAL block output with additive high exponent

Actual Z=Π_block†(X_in) PSD<=Rcap I. Its comparison Y_phys as above, A_phys=Z−Y_phys. From (A) and (B):
    Z <= Rcap/2 I + H_Y + (A_phys−Rcap/4 I)_+.
Indeed A≤Rcap/4 I+positive part. Define exact clipping low=min(Z,Rcap/2 I), high=(Z−Rcap/2 I)_+. Both PSD cap Rcap/2, sum Z. Variational trace positive part gives high trace≤τ H_Y+τ(A−Rcap/4 I)_+. Thus relative expected high trace
    E τ high/(Rcap/2) <=2[e^(−g0 u)+e^(−u−c3 V0)].
Since u≥c0 S/4, v_n=min(S,V0), choose fixed c4'>0 small depending c0,g0,c3 to bound <=exp(−u−2 c4' v_n) eventually. Markov => with probability≥1−exp(−c4' v_n), high relative trace exponent increases additively:
    u_high >= u+c4' v_n.
This is conditional on any fixed positive input X_in with stated cap/trace, independent block gates; uniform cap by normalization. Low relative trace
    τ low/(Rcap/2) <=2 τ Z/Rcap <=exp(−u+C b0+ln2)
deterministic via block output cap exp(C b0). Thus low loses only C b0+ln2. No comparison channel approximate in diamond, no surrogate bin weights, actual physical block split.

## 5. Many independent blocks binary cap tree

Choose r=ceil(C_* n/v_n) for large fixed C_*>0, depth T=r m=o(t) as Section1. Process r independent physical noisy blocks backwards from suffix witness M. Conditional on suffix-good trace exponent≥c0 S (relative cap4 favorable constant), each incoming component depends only later blocks, independent fresh current block gates. At each block apply actual adjoint to all components and split exactly into PSD low/high (Section4), each cap half previous. Thus after i blocks there are 2^i components, each assigned cap4/2^i, sum exactly actual adjoint witness for partial prefix. Total assigned cap sum4 fixed. For a branch with H high steps, induct relative trace exponent
    u >= c0 S + H c4' v_n − (#low steps)(C b0+ln2)
>=c0 S + H c4' v_n−r(C b0+ln2).
Total losses o(S) since r b0=o(S) and r=o(S) (r/S =a/v_n→0). Thus every branch at every stage satisfies u≥c0 S/2 for large n, and high bound conditional valid. Union over ≤r 2^r high-step checks failure≤r2^r exp(−c4' v_n)→0 because r=O(n/v_n)=o(v_n) from v_n²/n→∞. No need independence across branch components sharing same block gates; union conditional on prior histories sufficient.

At final, poor branches H<r/4 cap mass =4 times ordinary Bin(r,1/2) lower-tail probability→0 since r→∞ (deterministic equal-cap combinatorics, not physical noise randomness). Good H>=r/4 have
    u >= (r/4)c4' v_n + c0 S−o(S) >=(C_* c4'/4)n.
Choose C_* > 8 ln d / c4' (fixed entropy slack dependence allowed). Then u≥2 n ln d, deterministic op of PSD component≤D τ comp≤D cap exp(−u); summing good caps≤4 gives exponentially small norm. Thus actual prefix adjoint on M tends0 in prob on suffix-good; bounded norm<=4 gives expectation. This directly uses physical blocks; no total approximation error accumulation.

Uhlmann pointwise complete bound yields actual suffix+prefix full diamond to suffix restart→0; evaluating τ and triangle gives actual restart, min, and τ comparator via noncentered Choi output closeness. Below entropy heavy rank uniform-all lower as prior. Hence exact entropy coefficient for all fixed β>4/3. 

## 6. Limits

This is stronger than operator-norm pair-twirl comparison, which required n²Tp²→0. Here block m=Θ(n), trace-exponential centered drift retains input trace factor e^-u and yields additive gain V0=1/(nmp²); many physical blocks and binary cap tree exploit. Critical depth budget r m=o(t) needs n^4 p³ a→0, and trace loss r b0=o(S) same; fixed β>4/3 sufficient. β<=4/3 not claimed, despite centered Choi exact entropy all β>1. No assertion matrix drift error small in diamond, no CP domination exponential factor, no hidden high moments beyond exact2design gate twirl and conditional martingale bounds. Primary BHH, Mele, Dalzell and standard concentration machinery credited; historical priority unconfirmed. AI-assisted research.
