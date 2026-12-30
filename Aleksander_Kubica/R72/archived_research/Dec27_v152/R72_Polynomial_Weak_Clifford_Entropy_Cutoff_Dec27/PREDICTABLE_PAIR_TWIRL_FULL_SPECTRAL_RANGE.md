# Arbitrary-CPTP complete cutoff across full spectral range via predictable pair-twirl witness comparison

December 28. This removes singleton/multi-jump scarcity for arbitrary nonunital CPTP under ALL independent exact two-design gate laws (not only Haar or Pauli-frame invariant). We compare only the adjoint evolution of a FIXED bounded suffix witness, not the channels in diamond. Conditional Haar twirl of each fresh pair's weak noise in backward interaction frame gives predictable bistochastic drift; difference from a physical unital pair-depolarizing comparison prefix is small in operator norm by matrix martingale. The comparison prefix has genuine stochastic unitary pair-Weyl faults, so distinguished-fault absorption works among arbitrarily many. No conditioning actual nonunitary fault histories; no CP dominance exponential factor.

## Theorem

Fixed local dimension d>=2, even n, connected graph with constant edge coverage and FULL perfect matching independent exact two-site unitary two-design gate layers (laws may differ, no invariance beyond moments). Homogeneous arbitrary local CPTP noise N_n, normalized Choi impurity p=1−λmax J_N, a=ln1/p=o(n). For physical depth t with t p a→c positive finite:
1. If np→0 and ln(2+n²p)=o(a), then min/restart/τ complete half diamond tends1 below c=2ln d and0 above, in probability. Exact leading entropy cutoff t*=2ln d/S(J_N). Includes all p=n^-2+o(1) from either side, EVERY fixed p=κ ln n/n² (arbitrary κ), any fixed polylog factors beyond, e^{sqrt ln n}/n², as well as stronger-noise subpolynomial R, and prior weak/superweak subexp a=o(n) regimes.
2. For p=n^-β, fixed 3/2<β<2, full upper→0 if c>2ln d·β/[2(β−1)], lower→1 if c<2ln d. This is a coarse upper, not exact matching coefficient in β<2. No β<=3/2 full upper asserted.

This is actual nonunital arbitrary CPTP incl ordinary weak AD, arbitrary near-unitary carrier V removed deterministically, and arbitrary independent exact design laws; no Pauli-frame-invariance needed. No idle-site all-noise scope. Historical priority unconfirmed.

## 1. Suffix input and prefix parameters

For above-entropy range1 or above coarse range2, centered relative-Kraus proof ARBITRARY_CPTP_POLYNOMIAL_CENTERED_BETA_TWO extended by CLIFFORD_SUBPOLYNOMIAL_BOUNDARY_AND_BETA_ONE_TWO (arbitrary CPTP CHOI-only portion) shows suffix Λ at ℓ p a→c satisfies
    E||J_Λ−Λ(τ)⊗τ||_1 <= exp(−Ω(S)),   S=n/a,
and noncentered J_Λ approaches I/q in expected trace (baseline polynomial O(kp)→0), hence Λ(τ) approaches τ. The spectral proof's only change beyond β>2 is cluster ratio cost (2+R)^h for R=n²p, leading exponent q(Cp(2+R))^k with k~c n/a; given strict above stated ranges exponential−Ωn slack, first-exit count boundary exp−ΩS unchanged since Mloc p²=O(n p/a)→0. Fixed-d graph extension holds Weyl basis and constant contraction (all prior explicit). Below entropy uniform min lower via heavy Kraus rank and output operator cap unchanged.

Remove deterministic dominant polar carrier V of each local N by absorbing it into subsequent full matching gate layers (right multiplication of each pair by V⊗V), retaining exact design moments and gate independence; final V unitary ignored (preserves τ, bijects comparators). No law invariance assumed; use the resulting gate laws throughout. Denote carrier-removed local N again, with dominant K0=√(I−Q), ||Q||<=d p. Complete op/trace induced norm distance N−Id is O_d(p): K0 near I O(p), remaining jump CP effect Q norm O(p). N† unital, its difference Id same complete op bound.

Choose prefix T=o(t) such that
    T/(n a)→∞,    n p T→∞,    n² T p²→0.
Explicit set L*=max(n a,1/(np)), U*=min(t,1/(n²p²)), T=ceil√(L* U*). Need L*/U*→0:
    (n a)/t = O(n p a²),
    1/(np t)=O(a/n),
    (n a) n²p²=n³p²a=R² a/n,
    [1/(np)] n²p²=np.
All vanish in range1: if p>=n^-2, ln(2+R)=o(a) implies a≈2lnn and R=n^o(1); if p<n^-2, n p a² and n³p²a bounded at a=2lnn by monotonicity of a²e^-a,a e^-2a (for large a), so vanish even a≫lnn. In range2 β>3/2, n³p² a=n^(3−2β)O(lnn)→0, other ratios also. Thus T/L*→∞, T/U*→0, explicit conditions all. Suffix ℓ=t−T same c. Align actual suffix Λ to R_(Λ(τ)) Stinespring on Bell; positive bounded witness M<=4I with Trτ M<=exp(−c0 S) w.h.p., independent prefix. Pointwise complete bound ½||ΛΠ−R_(Λ(τ))||diamond<=||Π†M||op^1/2. Need smooth fixed positive M, not compare prefix channels in diamond.

## 2. Backward interaction-frame pair mean comparison

Actual prefix adjoint on fixed M:
    Π†(M)=Ad_{U_1†} N†⊗n ... Ad_{U_T†} N†⊗n(M)
with operators applied right-to-left. Begin X_phys=N†⊗n(M) terminal noise; compare Y_phys=M (no terminal noise). Both PSD<=4I, difference op≤C n p (telescope local unital adjoints and local cb-op closeness O(p)). Group backward steps j=T,...,2 as fresh U_j† THEN prior noise N†⊗n; final U_1† left over. This is precisely incoming-noise grouping from prior tilted count proof. Let V be product of already processed later ideal U layers in forward order, known from past (initial V=I). Express current actual/comp observables X=Ad_V(X_phys), Y=Ad_V(Y_phys). The actual grouped update before incrementing V'=V U_j:
    X_new = Ad_V [Ad_{U_j} N†⊗n Ad_{U_j†}] Ad_{V†}(X).
Since U_j full matching, inner map factors over its disjoint independent pair gates, each conjugating local noise adjoint N†⊗N†. Reveal pair gates sequentially in the common **known V frame** (V fixed for this group), applying local maps
    L_e=Ad_V [Ad_{U_(j,e)} (N†⊗N†)_e Ad_{U_(j,e)†}] Ad_{V†}.
Other pair factors commute before common V conjugation, so product exact regardless intra-row order. Given history (all later layers, already revealed pairs), next pair gate independent fresh exact2design. Conditional mean
    bar L_e=Ad_V D_e† Ad_{V†},
where D_e is Haar conjugation twirl of pair channel N⊗N (same deterministic noise on each pair), embedded on edge e. D_e bistochastic depolarizing: full unitary covariance gives scalar identity sector fixed (N TP so twirl unital) and traceless scalar; exact two-design suffices. It is CP/TP by averaging. Both actual L_e and mean bar L_e are unital CP adjoints (and mean TP), and ||L_e−Id||cb-op,||bar L_e−Id||cb-op=O(p) uniformly. Define comparison interaction Y updated by predictable mean map at EACH pair step:
    X' = L_e(X),    Y'=bar L_e(Y).
Both remain PSD<=4I throughout. After group, update V'=V U_j (actual revealed gate product), use corresponding physical frames. Applying all mean pair factors in group yields Y_new=Ad_V D_j† Ad_{V†}(Y), where D_j product depolarizing on that row's matching. Translate to new physical frame:
    Y_phys,new=Ad_{V'†}(Y_new)=Ad_{U_j†} D_j†(Y_phys).
Thus Y is exactly comparison physical prefix adjoint on M with FORWARD first layer ideal U_1 only, and each subsequent layer j=2,...,T ideal U_j followed by D_j (pair depolarizing). Final U_1† and interaction-frame conjugations preserve op difference. Although mean maps in interaction frame depend on prior random ideal suffix V, the physical comparison noise D_j deterministic, same actual gate draws; no replacing gate law or averaging comparison over prior randomness. This supplies exact predictable drift alignment.

## 3. Matrix martingale compares fixed witness in op

At random pair step, let A=X−Y Hermitian. Conditional on past,
    A'=bar L_e(A)+D_epsilon,
    D_epsilon=(L_e−bar L_e)(X),  E[D_epsilon|past]=0,
    ||D_epsilon||op<=C p
because actual X<=4 and both maps O(p) near Id. No stop needed (actual/mean adjoints unital positive preserve cap). Mean bar L_e bistochastic. For θ real, scalar convex secant on spectrum [−Cp,Cp] gives conditional E exp(θD_epsilon)<=exp(C' θ²p²) I. Golden–Thompson conditional on past then
    E[Tr exp(θ A')|past]
      <=exp(C' θ²p²) Tr exp(θ bar L_e(A))
      <=exp(C' θ²p²) Tr exp(θ A).
Second inequality scalar eigenvector Jensen + trace preservation for bistochastic CP: in output eigenvectors, unital positivity makes weights on input spectral eigenvalues probability, exp convex for either sign θ; sum and trace preservation. No operator-convex exponential claim. Iterate J=(T−1)n/2 random pair steps. Initial ||A0||<=C np. Therefore E Tr exp(θ A_J)<=D exp[|θ| C np+C' J θ²p²], D=d^n. Markov max/min eigenvalues with optimizing θ gives
    Pr[||A_J||op>ε] <=2D exp[−(ε−Cnp)^2/(C'' n T p²)]
for ε>Cnp. Since np→0 and n² T p²→0, choose ε→0 dominating np and with ε²/(n²Tp²)→∞; failure→0. Bound ||A||<=8 gives expected op difference→0. This holds uniformly ANY fixed positive bounded M independent prefix gates, including suffix witness, for arbitrary exact design laws. In physical notation:
    E_gates ||Π†M−Π_comp†M||op=o(1).
This is NOT diamond comparison of channels (M fixed before prefix randomness, no supremum over M). The witness alignment already moved all-input supremum to this one M, so sufficient.

## 4. Pair-depolarizing comparison and distinguished one fault among many

Pair D=Haar conjugation twirl of N⊗N. Its normalized Choi is Bell-isotropic on pair operator space, equivalently stochastic mixture of generalized Weyl-pair unitary conjugations:
    D=(1−η)Id + η/(d^4−1) Σ_{nonidentity pair Weyl P} Ad_P,
    η=1−F_e(N⊗N)=1−F_e(N)^2.
This follows because conjugation twirl of Choi fixes scalar identity-vector projector and uniform traceless operator-sector projector, both diagonal in Weyl basis. Dominant carrier-removed N has F_e=Σ |Tr K_i/d|²=1−p+O_d(p²) (dominant positive K0 near identity, squared traceless HS norm O(p²), jump trace sum O(p³) by orthogonality). Thus η=2p+O(p²). Comparison first layer no noise, thereafter independent pair noise per matching, one fault with prob η per pair-time, nonidentity pair Weyl uniform. Number locations M_pair=(T−1)n/2, expected count η M_pair~npT→∞. No need strong noise approximation in diamond.

Condition on K=k>=1 comparison faults. Give uniform ordered listing of k distinct pair-time locations; fix first k−1 and their Weyl marks. All are unitary products of local Weyls on their pairs, absorbed into corresponding ideal gate U_j by deterministic left multiplication. Such multiplication preserves exact two-design MOMENTS and gate independence (conditional fixed labels); does not require law itself invariant, so arbitrary exact design allowed. Multiple faults on a row disjoint pair slots; at most one in each slot conditional. Distinguish final ordered fault, uniform over remaining M_pair−k+1 pair-time slots, mark independent. Compare to full uniform over all M_pair slots, fictitious overlap if same slot already fixed (product of Weyls is still unitary; global phase irrelevant), operator difference on M bounded O((k−1)/M_pair) by mixture, averaged O(η)=O(p). K=0 probability≤exp(−η M_pair)→0, cost≤4. This is distinguished-fault mechanism from unital proof, now pair marks.

For full uniform selected pair-time average, enumerate pair slots a=1,...,n/2 in each row j=2,...,T deterministically. Fix slot index a and nonidentity local pair Weyl mark (tensor of local d Weyls); physical support edge may change row, but its corresponding embedded unitary P_j is deterministic and trace zero for every j. Background modified ideal gate laws exact designs independent as above. Raw selected fault inserted after row j, adjoint factor common ideal whole prefix V_full† outside, leaving conjugations by backward ideal suffix W_j P_j W_j† on input M (adjoint mark inverse likewise traceless). For backward residue classes modulo L=C_bd n, successive suffixes differ by L fresh independent layers, first short suffix discarded. Conditional global moment twirl to op error q^-2 gives conjugated traceless unitary Choi mean CP order <=(1+δ)R0, δ<=q^-1, as prior. This holds uniformly ANY deterministic trace-zero unitary P_j, does not require same support across rows. Therefore sample X_j PSD<=4, conditional mean <=C Trτ M I. On suffix-good trace≤exp(−c0 S), S=n/a. Matrix large θ=c0 S/8 (sample bound4), conditional secant/Golden–Thompson yields mean mgf exponent g<=C exp(−c0 S/2). Markov max threshold 2g/θ+C n/(θ j_sample), failure exp(−Ωn). Retained sample count j_sample≥(T−1)/(2L)≫a by T≫n a. Thus expected avg op<=exp(−ΩS)+O(a L/T)+O(L/T)+o(1)=o(1). Union L residue classes (polynomial), or average their expected norms; average slot/mark convexity. All fixed background patterns have same uniform bound irrespective k, since only modified exactdesign laws and deterministic P_j used. Restore excluded slot error expected O(p) and K=0 cost. Hence
    E_gates ||Π_comp† M||op=o(1)
uniform fixed suffix-good witness M. This handles arbitrarily many actual comparison faults in prefix; no singleton quiet windows.

## 5. Complete upper and lower

Combine Sections3–4 by triangle on one witness, E||Π†M||op→0 on suffix-good; pay suffix failure≤4. Pointwise Uhlmann complete bound and Jensen/Markov give actual full half diamond to R_(Λ(τ))→0. Evaluating τ gives actual restart Φ(τ) close Λ(τ), so actual restart distance→0, min≤same. Suffix output Λ(τ) near τ from Section1, hence τ-replacer upper also. Below entropy uniform arbitrary comparator lower as prior. Thus exact leading cutoff in range1 for arbitrary CPTP, and coarse leading upper range2.

No need external Pauli frame randomization, no Pauli-invariant gate-law assumption: fresh local pair twirl uses exact second moments, and absorbing fixed comparison pair-Weyl unitaries preserves those moments even if distribution changes. Deterministic polar carrier arbitrary, no restriction to Clifford rotations. This is fixed-witness weak-noise martingale comparison, not general diamond closeness of nonunital circuit to twirled circuit. Historical priority remains unconfirmed; no β<=3/2 or idle-site extension. Primary BHH moment gap, Mele complete weak noise prior, Dalzell measured white noise and standard matrix concentration/Uhlmann credited as prior ingredients; new predictable pair-twirl witness + distinguished pair-fault operative combination. AI-assisted research.
