# Dissipative transported variance: full arbitrary CPTP entropy cutoff β>5/4

December 28. This strengthens the predictable pair-twirl fixed-witness OP comparison, using local variance dominated by mean dissipative Dirichlet gap, a transported matrix log-mgf compensation with Lieb concavity, and an exact operator telescope of that dissipation up to an auxiliary square-fluctuation process. Crude Azuma only on auxiliary fluctuations already improves full arbitrary-CPTP exact entropy from β>4/3 to β>5/4. No β<=5/4 claim; centered Choi exact all β>1 available.

## Theorem

Fixed local d, even n connected graph constant edge coverage FULL perfect matching independent exact two-design layers, homogeneous arbitrary one-site CPTP N_n, p=Choi impurity, a~β ln n fixed β>5/4. If tpa→c≠2ln d positive finite, full min/restart/τ diamond cutoff exact t*=2ln d/S(J_N). For β>4/3 previous trace-sensitive tree theorem already; new 5/4<β<=4/3. Arbitrary nonunital/canonical carrier, arbitrary exact gate laws. Primary standard matrix Freedman/Lieb step credited Tropp arXiv:1101.3039 (Corollary 1.5 conditional trace log-mgf Jensen), https://arxiv.org/abs/1101.3039. Historical priority unconfirmed.

## 1. Local pair variance dominated by dissipative gap (Loewner)

Remove dominant polar carrier as prior, local N−Id O_d(p) in all induced local norms. In backward interaction-frame pair grouping from PREDICTABLE_PAIR_TWIRL_FULL_SPECTRAL_RANGE, actual fresh local pair adjoint L=conjugate of N†⊗N† (embedded, common prior ideal frame V). Conditional mean B is pair depolarizing adjoint in same frame:
    B=(1−δdep)Id+δdep E,
where E normalized partial trace/depolarizing conditional expectation on pair algebra complement (identity on pair tensor normalized partial trace), conjugated by common V. Pair η=1−F_e(N)^2=2p+O(p²), hence δdep=η d^4/(d^4−1)=Θ_d(p)>0, ≤1 small. B unital/TP.

For Hermitian X with 0<=X<=I let D=L(X)−B(X), conditional meanzero, op O(p). Crucial Loewner estimate
    D² <=C_d p² E[(X−EX)²].                   (1)
Proof remove common V globally, work local pair dimension m0=d² tensor arbitrary complement. Δ=L−B local Hermiticity-preserving map, kills I (both unital), near-zero local induced norm O(p), so Δ⊗id(EX)=0. Let Xdev=X−EX Hermitian. In local matrix units write blocks (Xdev)_{cd} on complement and coefficients δ_{ab,cd} of Δ, each |δ|<=C_d p by fixed local dimension (random local unitary conjugations norm-invariant). For any vector ψ=Σ_b |b>⊗ψ_b,
    ||D ψ||²
      =Σ_a ||Σ_{b,c,d} δ_{ab,cd} (Xdev)_{cd} ψ_b||²
      <=C_d p² Σ_{b,c,d} ||(Xdev)_{cd} ψ_b||²
      =C_d p² <ψ, I_pair⊗Tr_pair(Xdev²) ψ>.
Cauchy-Schwarz over fixed number local terms, absorb pair dimension. Last equality Hermitian Xdev gives sum blocks†blocks=partial trace Xdev². D Hermitian so D†D=D²; normalize E absorbs m0. This proves (1) even for arbitrary globally entangled X. Local E bimodule gives E[(X−EX)²]=E(X²)−(EX)².

Mean Kadison/Dirichlet variance exact
    V=B(X²)−B(X)^2
      =δdep[E(X²)−(EX)^2]+δdep(1−δdep)(X−EX)^2 >=δdep E[(X−EX)²].
Both terms PSD (conditional expectation Kadison). Thus conditional E_noise D²<=C p V since δdep≥c_d p. Let actual next (X'=L(X)), then E_noise X'^2=B(X)^2+E_noise D² by zero mean cross terms. Define predictable dissipative gap
    H=B(X²)−E_noise X'^2=V−E_noise D² >=(1−Cp)V>=V/2
for sufficiently small p. Also positivity directly Kadison L unital. Hence
    E_noise D² <= C p H.                    (2)
This is Loewner, not only trace. Applies at every fresh pair conditional past, with known E frame possibly random. Normalize general cap R by dividing X; below cap1 for simplicity.

## 2. Transported log-mgf concentration under predictable bistochastic maps

Consider fixed PSD witness X_in cap1 independent prefix gates. Compare actual X and mean Y in backward interaction frame as prior: start BOTH same terminal original N† tensor n(X_in), A0=X0−Y0=0, cap1. (Comparison terminal same; distinguish smoothing uses terminal-noised witness subsequently.) Groups U_j† then prior local noise adjoint; sequential fresh pair maps L_j and predictable mean B_j as earlier; actual X_j=L_j Xprev, compare Y_j=B_j Yprev, both cap1. Error A_j=X_j−Y_j satisfies
    A_j=B_j(Aprev)+D_j, E[D_j|past]=0, ||D_j||<=Cp.
All mean B_j CP unital/TP, known common past frame V, conditional independent fresh gate. Final physical conjugations preserve op.

For any real θ with |θ|Cp<=1, set W_j=log E[e^(θ D_j)|past]. Scalar Taylor Loewner e^(θD)<=I+θD+C θ² D², meanzero, so I<=E e^...<=I+C θ² E D² (lower via e^x>=1+x), operator log monotonic and log(I+P)<=P give
    0<=W_j<=C θ² E D_j²<=C' θ² p H_j,
where H_j=B_j(Xprev²)−E X_j² from (2). Define transported conditional log-mgf
    C_0=0, C_j=B_j(C_prev)+W_j >=0,
and Q_j=θ A_j−C_j. Then
    Q_j=B_j(Q_prev) + θ D_j−W_j.
Use standard Lieb concavity trace-exponential conditional Jensen (Tropp Freedman 1101.3039, Cor.1.5): for fixed past Hermitian R and random Hermitian Z, E Tr exp(R+Z)<=Tr exp(R+log E e^Z). Apply R=B_j(Qprev)−W_j and Z=θD_j, conditional on past; yields
    E[Tr exp(Q_j)|past] <=Tr exp(B_j(Qprev)) <=Tr exp(Qprev).
Last via scalar eigenvector Jensen for bistochastic B_j (not operator convex exponential), as previous drift proof. Hence E Tr exp(Q_J)<=D=d^n, J=(T−1)n/2 pair steps. Works both signs θ, predictable B_j random adapted, no need future mean-map product independent of past errors. This is a generalized transported log-mgf supermartingale, direct from standard Lieb.

## 3. Operator telescope of variance budget plus auxiliary Azuma

Define PSD transported dissipation
    S_0=0, S_j=B_j(Sprev)+H_j.
By (2) and positivity of B, C_j<=C θ² p S_j. Want op bound S_J. Introduce auxiliary Hermitian square-fluctuation
    F_j=X_j²−E[X_j²|past], E F_j=0.
Because X_j=L_j Xprev and ||L_j−Id||cb-op<=Cp, X_j−Xprev op O(p), both cap1; squares differ O(p) by A²−B²=A(A−B)+(A−B)B. Thus ||F_j||op<=Cp uniformly. Let Z_0=0, Z_j=B_j(Zprev)+F_j. B_j bistochastic drift, meanzero bounded increments; standard Golden–Thompson + scalar trace Jensen Azuma (prior) gives
    Pr[||Z_J||op > s] <=2D exp(−s²/(C J p²)).
Choose deterministic s=C_1 p sqrt(n J) ~ C n p sqrt(T), constant large enough ln D=n ln d, failure exp(−Ωn), for any J>0. No trace-small assumption needed here. This is crude but sufficient.

Exact telescope: 
    S_j+X_j² = B_j(Sprev+Xprev²)+F_j
by H_j definition. Induct
    S_J+X_J² = B_J...B_1(X0²)+ Z_J.
Since X0²<=I and all B unital, first term<=I; X_J²>=0. Thus Loewner
    0<= S_J <= I+Z_J.
On Z-good, S_J<=(1+s)I and hence C_J<=C θ² p(1+s) I. This is **operator transported dissipation budget**, not merely sum trace. Z recurrence uses same random predictable B_j as C; equality pathwise despite dependencies.

For max A_J, on Z-good and λmax A_J>ε, λmax(θ A_J−C_J)>=θ ε−C θ² p(1+s) for θ>0. Markov using E Tr exp≤D gives probability <=D exp(−θ ε+C θ² p(1+s)). Choose θ=ε/[2C p(1+s)] (small ε ensures θCp<=1). Same negative θ for min. Thus
    Pr[||A_J||>ε] <= exp(−Ωn)+2D exp[−ε²/(C' p(1+s))].
If np(1+s)→0 choose ε→0 with ε²/[np(1+s)]→∞, obtaining E||A_J||op→0 by bounded cap. Restore arbitrary cap4 by rescaling. This is improved fixed-witness op comparison, NOT diamond approximation of channels. Comparison includes same terminal original N† on witness, deterministic trace amplification O(np) negligible for later smoothing.

## 4. Parameters and distinguished fault operational upgrade

For new β in (5/4,4/3] (including subleading n^o(1)), choose prefix T=ceil(n (ln n)^2). Then T≫n a, npT=n^(2−β+o(1))polylog→∞, T/t=O(n p a ln²n)=n^(1−β+o(1))polylog→0. Auxiliary s=O(n p sqrt T)=n^(3/2−β+o(1))O(ln n), possibly diverges; but
    np(1+s)=O(np+n² p² sqrt T)
             = n^(1−β+o(1))+n^(5/2−2β+o(1))O(ln n) ->0
precisely β>5/4. Thus improved comparison on this prefix gives expected op difference→0. For β>4/3 earlier theorem already (no need parameters when p very tiny).

Actual suffix centered Choi above entropy available for all β>1 by GHOST_CLUSTER_REFINEMENT; align actual Λ,R_(Λ(τ)) on Bell to witness M cap4, normalized trace exp(−Ω(S=n/a)) w.h.p., independent prefix. Actual/comp both first apply terminal N†⊗n to M (physical backward); this keeps cap and trace ≤exp(Cnp) times initial, so still exp(−ΩS), independent prefix gates. Comparison unital pair-depolarizing circuit then distinguished one pair fault among arbitrarily many actual comparison faults, as PREDICTABLE_PAIR_TWIRL_FULL_SPECTRAL_RANGE, expected npT→∞, T/(n a)→∞, fresh moment L=C n residue sample count≫a, large θ~S smooths op→0. Fixed other pair Weyl faults absorb into modified exact design gates, no law invariance required. Improved comparison transfers op to actual prefix. Uhlmann bound full reference, actual restart triangle, τ comparator via noncentered Choi output closeness. Lower entropy uniform arbitrary comparator prior. Thus exact full β>5/4.

## 5. Limits and further route

This proof may be refined if auxiliary square fluctuation Z_J can itself be bounded using dissipative variance, rather than crude O(p sqrt(n J)); current threshold np·s→0 gives β>5/4. No β<=5/4 claim. Local Loewner (1)–(2) and transported mgf use fixed local dimension and full exact design twirl to bistochastic pair depol. Primary Tropp/Lieb standard conditional log-mgf credited, BHH/Mele/Dalzell as prior. No historical priority, formal Lean or external peer review. AI-assisted research.
