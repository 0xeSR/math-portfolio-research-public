# R72: entropy cutoff for all mixed gauge states, including maximally mixed stages

2026-12-27. Extension of R72_Multilayer_Thermal_Entropy_Cutoff_Dec27. Written proof pending audit; no priority claim.

## Theorem

In the previous exact global Haar reset-chain model, permit any fixed m-dimensional density σ_j, including I/m. With q fixed and ln K_n=n a+o(n), write B=q ln m+Σ S(σ_j), V=Σ Var_{λ∼σ_j}(−ln λ). Then minimum-replacer and logical-tracial-replacer half diamond tend in probability to 0 if B>2a, to 1 if B<2a, or to Φ_std(z) when B=2a,V>0 and (2 ln K_n−n B)/sqrt(nV)→z (including z infinite). All maximally mixed and flat proper-support gauges have variance zero. The all-flat finite-ratio case involving a maximally mixed gauge is NOT settled by this note. The theorem otherwise contains all gauge spectra, including mixtures of unital and nonunital stages.

## 1. Hybrid lower: use exact Haar blocks at maximally mixed stages

Let K=K_n, M=m^n. As before reduce physical comparison exactly to logical composition. For each biased gauge σ_j≠I/m, use the typical-support approximation and tall Haar-to-Gaussian diamond coupling from previous theorem; leave each maximally mixed stage exact Haar. All hybrid stages independent, since substitutions depend only on individual Haar draws via independent couplings. Fixed q gives hybrid T o_P(1) diamond-close to true logical channel. At biased stages use weights p_{j,i} from truncated conditional eigenlaw divided by M, repeated M, and independent Gaussian normalized matrices of entry variance 1/K. At maximally mixed stages write Haar matrix in K×K blocks U_{ei}, e,i=1,...,M and put
    T_j(X)=Σ_(e,i) (1/M²) G_{ei} X G_{ei}†,  G_{ei}=√M U_{ei}.
Indeed exact channel Tr_M U(X⊗I_M/M)U† has Kraus U_ei/√M. These blocks are correlated within stage, but each path visits a stage only once. Exact maximally mixed logical map is unital and TP: direct substitution of I_K yields I_K after tracing gauge. Biased Gaussian stages have both effect and T_j(I) near identity in op norm via earlier weighted Gaussian net. Thus hybrid composed baseline T(I/K)≤(1+o_P(1))I/K by positivity.

For any deterministic path α, its normalized squared Frobenius trace Y_s=Tr(P_s P_s†)/K, where P_s=G_s...G_1 (all normalized entries variance 1/K), begins at1. Conditional on past X=P_(s−1)P_(s−1)†, Gaussian stages give mean Yprev, conditional variance≤Yprev²/K as previous proof. At exact Haar block stage, embed X in i-th input gauge block as A=X⊗|i><i| and let E=I_K⊗|e><e| output projection. Then
    Y_s=(M/K) Tr[E U A U†].
Uniform Haar first moment E[UAU†]=Tr(A) I/(K M) yields conditional mean Yprev. To establish variance exactly, on dimension d=K M the two-copy Haar twirl of A⊗A is a I⊗I+b F with F swap (commutant of full U⊗U, standard two-copy Haar identity); tracing with I,F solves
    a=[(Tr A)^2−Tr(A²)/d]/(d²−1),
    b=[Tr(A²)−(Tr A)^2/d]/(d²−1).
Consequently
    Var Tr[E U A U†]
     = [Tr(E²)−(Tr E)^2/d][Tr(A²)−(Tr A)^2/d]/(d²−1).
This follows by tracing twirl against E⊗E and subtracting squared first moment. Both factors nonnegative by Cauchy. Here Tr E²=K and Tr A²=Tr X², so
    Var(Y_s|past) ≤ M² Tr X²/[K (K² M²−1)] ≤ 2 Tr X²/K³ ≤ 2Yprev²/K
for d≥2, using Tr X²≤(Tr X)^2. Thus every path, with arbitrary mixture of exact Haar and Gaussian stages, has E Y_q=1, Var≤(1+2/K)^q−1→0. No independence across paths is needed.

Define path weights as product of biased effective p_{j,i} or maximally mixed uniform 1/M² weights. The heavy subset H={p_α>e^w/K²} has rank count ≤K²e^-w, heavy normalized Choi Z_H satisfies Z_H≤Z (hybrid total Choi). Weighted path trace concentration by triangle or Cauchy gives Tr Z_H=h+o_P(1), h=Σ_H p_α, using preceding uniform variance independently of overlap. Spectral threshold Q=1_{Z_H≥e^(w/2)/K²} has hybrid Bell acceptance ≥h−e^-w/2−o_P(1), while baseline PSD upper gives
    Tr_R Q ≤ (1+o_P(1)) K e^-w/2 I.
Any comparator ω⊗I/K thus acceptance ≤(1+o_P(1))e^-w/2 uniformly. Transfer to true channel in diamond. This is exactly the lower h−o_P(1). Product-path information under weights has distribution sum of truncated biased-stage information n ln m−ln eigenweight+ln retained mass and deterministic 2n ln m at exact maximally mixed stages. LLN or CLT gives the lower in the theorem with w=n^(1/4), as in previous proof.

## 2. Convex upper: approximate maximally mixed stage by mixture of small input supports

For each maximally mixed entering gauge, set L=floor(M e^(−n^(1/4))) (positive for large n), J=floor(M/L), decomposing gauge basis into J disjoint blocks of size L and a leftover of size<M/J or more simply <L. Replace I_M/M by the uniform state on the union of these J blocks: trace-norm error 2(M−JL)/M ≤2L/M→0, hence induced diamond error o(1) for each stage uniformly over Haar. That replacement is exactly equal mixture of the J uniform-block gauge states. Expand the composition multilinearly as convex average over independent deterministic block choices for the maximally mixed stages. The distribution of the resulting logical channel for any fixed choice tuple is identical: for each chosen input block, a fixed gauge-basis permutation maps it to the first L coordinates, absorbed by right Haar invariance independently per stage. No independence across alternative choices assumed.

For any fixed choice tuple, the earlier tall isometry reduction now applies to all stages: biased gauges after typical support truncation, and previously maximally mixed stages restricted to rank L with L/M→0. Coupling to Gaussian independent blocks incurs o_P(1) diamond. The latter stages have flat effective weights 1/(M L), counts ML; log count = 2 n ln m−n^(1/4)+o(1). Earlier weighted layer-cake upper proof applies unchanged to these deterministic uniform spectra: individual environment exponents b_j=ln m+H_j>0 (for these stages 2 ln m), rate LLN holds exactly, and total rank sum fluctuations match original B and V at scale sqrt(n) because q fixed and missing shift q n^(1/4)=o(sqrt n). Strict positive-margin upper also unaffected. For completeness, only ingredients in that proof are (i) normalized Gaussian channel approximation at all stages; (ii) layer-cake rank-mixture with log rank LLN/CLT, here exact deterministic log rank at flat stages; (iii) prior flat rectangular-chain profile on each good deterministic sequence with product ratio→∞; and (iv) uniform Gaussian effect moments plus deterministic-sequence contradiction, giving vanishing expected good cost and bad excess. These apply to L varying with n because b_j>0 and no iid assumption for deterministic flat rank. Thus for any fixed choice tuple, actual CPTP tracial half diamond D_tuple has upper D_tuple≤c+o_P(1) where c=0 in strict forgetting, c=Φ_std(z) in critical positive-variance case (or c=1 otherwise trivially). The approximation errors vanish at all fixed tuples by identical law.

As 0≤D_tuple≤1 for CPTP channels, E[(D_tuple−c)_+]→0 by boundedness and convergence of positive part in probability. By identical law this expected excess is exactly common across all choice tuples even as count grows; average it and apply Markov to obtain E_over_choices[(D_tuple−c)_+]=o_P(1) over realized Haar gates. Convexity then bounds the true channel with uniform-on-full-blocks gauge replacement by average D_tuple ≤ c+o_P(1). Restore original gauge with deterministic trace/diamond error o(1), proving tracial upper. Combine with uniform arbitrary-comparator lower from Section 1. In strict nonforgetting lower→1 suffices.

## Limits

At zero variance and finite ratio, block splitting loses divergent subexponential rank factor and cannot transfer the exact MP profile from the tall regime; no such critical claim with maximally mixed stages. This proof covers all gauge states otherwise, arbitrary finite fixed q and independent global unrestricted Haar gates. Not local elementary gate depth, no general CPTP, no historical priority established. AI-assisted research and writing.
