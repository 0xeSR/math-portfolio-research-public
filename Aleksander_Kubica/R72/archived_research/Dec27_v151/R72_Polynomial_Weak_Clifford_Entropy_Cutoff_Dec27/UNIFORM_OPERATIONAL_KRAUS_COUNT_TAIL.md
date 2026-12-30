# Uniform operational canonical jump-count concentration via tilted CP drift

Candidate supporting theorem. Fixed local d, full perfect-matching independent exact two-design gates, homogeneous arbitrary sitewise CPTP N_n, normalized Choi impurity p→0 and canonical dominant Kraus K0 (choose any maximal eigenvector), remaining K_i i>0. Remove deterministic polar carrier V into subsequent full pair gates as prior. For depth t with total location count Mloc=nt, suppose
    n p ->0,    n Mloc p² ->0,   Mloc p ->∞.
Then for any fixed z>0, the tilted generating CP map G_z summing physical Kraus histories weighted z^(jump count) satisfies with probability1−o(1)
    || λ^(-Mloc) G_z†(I) − I ||op ->0,    λ=1+p(z−1).
Consequently for any fixed relative count cutoffs 0<c_-<1<c_+<∞, CP map of histories with count outside [c_- Mloc p,c_+ Mloc p] has diamond norm ≤exp(−Ω(Mloc p)) with probability1−o(1). This is all-input including arbitrary reference operationally, not just normalized Choi trace. In entropy scaling t p a→constant, a=ln1/p=o(n), conditions amount to n²p/a→0 (and implied n p→0, Mloc p~n/a→∞), so includes general n²p=o(ln n). No claim this alone removes centered typical-count first-exit error or proves full arbitrary o(log n) cutoff.

## 1. Tilted normalized local map and its pair twirl

After polar carrier, K0=√(I−Qloc), Qloc=Σ_i>0 K_i†K_i, Tr Qloc/d=p, ||Qloc||<=d p. For fixed z>0 define
    N_z(X)=K0 X K0† + z Σ_i>0 K_i X K_i†,
    T_z=N_z/λ.
This is CP (not TP generally). Its normalized Choi trace1 since normalized local sum Kraus square traces λ=1−p+zp. Therefore Trτ T_z†(I)=1. Moreover T_z† differs Id by O_d,z(p) in induced operator norm (and completely bounded op norm): K0−I op O(p), jump CP adjoint norm ||Σ K_i†K_i||<=d p, λ=1+O(p). Its tensor square on a pair also near Id O(p). Conjugation by any unitary or arbitrary other-system identity preserves these uniform bounds.

Haar conjugation twirl of pair map T_z†⊗T_z† has covariance under all pair unitaries, hence identity sector scalar and traceless sector scalar. Since its action on I averaged gives Tr normalized (T_z†⊗T_z†)(I) I=I (normalized trace1), the twirled map is UNITAL and TRACE PRESERVING (covariance implies traceless sector has zero identity component). It is CP by averaging. Exact two-design sufficient for this map twirl (degree2 in U and conjugate); one-design alone NOT sufficient for full map twirl on arbitrary M, only on I. Thus theorem's stated exact two-design assumption used here. Pair map may be nonunital before twirl, but conditional mean exactly bistochastic after. (Earlier casual mention one-design insufficient; scope corrected.)

## 2. Backward interaction frame: fresh matching independence/order

Physical tilted normalized depth channel is product of T_z^{⊗n} after each ideal layer U_j; overall λ^(-Mloc) G_z. Its adjoint on I in reverse order starts with terminal T_z†⊗n(I), then U_t† conjugation, then next prior T_z†⊗n, then U_(t−1)†, etc, final U_1†. Group each fresh backwards unitary U_j† (j=t,...,2) with following previous-layer tilted noise adjoint (incoming-noise grouping). Start terminal observable M0=T_z†⊗n(I) positive, ||M0−I||=O(np) since local effect I+O(p), np→0.

Precisely let V be product of already processed later ideal layers in forward order (e.g. before first group V=I). Express current physical observable Y in interaction-frame M=V Y V†. Process group U_j† then T_z†⊗n:
    Y'=T_z†⊗n(U_j† Y U_j).
Update ideal suffix V'=V U_j, yielding
    M'=V' Y' V'†
       =Ad_V [ Ad_{U_j} T_z†⊗n Ad_{U_j†} ] Ad_{V†}(M).
Now V and M determined by already processed later groups, independent fresh U_j gates. Because every U_j full matching, inner conjugated tilted map factors into disjoint pair conjugated maps, with independent gates across pairs. Process these pair factors one at a time inside the fixed known global V frame (they commute before and after common V conjugation), reveal each fresh pair gate sequentially. Current M depends only already revealed independent gates and history; next map L_j has conditional mean V-conjugated embedded Haar pair twirl, CP unital AND TP by Section1. Each L_j differs Id by O(p) induced op uniformly even after conjugating V. After all pairs update V'=V U_j and continue. Final leftover ideal U_1† and interaction-frame conjugations preserve operator norm. Thus number of random pair steps J=(t−1)n/2<=Mloc, with exact conditional fresh independence; no mistaken assumption that current physical observable independent of earlier already used gate when not regrouped.

## 3. Stopped matrix concentration with bistochastic predictable drift

Write A_j=M_j−I Hermitian at each pair step. Given past and not yet stopped,
    M_j=L_j(M_(j−1)),
    A_j=bar L_j(A_(j−1))+D_j,
where bar L_j=E[L_j|past] bistochastic and D_j=(L_j−bar L_j)(M_(j−1)) mean-zero Hermitian. Stop at first ||A_j||op>ε (ε<1 fixed/small); thereafter set A_j constant (identity mean drift, zero noise). Before crossing ||M_(j−1)||<=1+ε, so ||D_j||<=C p from near-Id induced norm. For real θ, scalar convex secant on spectrum[-Cp,Cp] gives conditional E exp(θ D_j) <=cosh(θ Cp) I<=exp(θ² C²p²/2) I, including stopped branches.

For deterministic past, Golden–Thompson:
    E[Tr exp(θ A_j)|past]
       <=Tr exp(θ bar L_j(A_prev)) E exp(θ D_j)
       <=exp(θ² C² p²/2) Tr exp(θ bar L_j(A_prev)).
Claim trace-exponential contracts under bistochastic mean map for either sign θ. Proof: diagonalize output bar L_j(A), eigenvectors v_i. Unital positivity gives scalar probability weights <v_i|bar L_j(P_k)|v_i> on spectral projections of input A; ordinary scalar Jensen for convex x→e^(θx) gives e^(θ λ_i)<=<v_i|bar L_j(e^(θA))|v_i>. Sum i, use trace preserving to yield Tr exp(θ bar L_j(A))<=Tr exp(θ A). No operator-convex exponential asserted, only trace Jensen, valid any Hermitian A and real θ. Therefore stopped conditional mgf recursion
    E Tr exp(θ A_J) <= D exp[|θ| ||A_0|| + J θ² C² p²/2].
If any crossing occurred, terminal stopped deviation has op>ε. Use θ positive for max eigenvalue, negative for min, Markov and optimize |θ|=(ε−||A0||)/(J C² p²) when ε>||A0||. Bound
    Pr[max_j||A_j||>ε] <=2D exp[−(ε−O(np))²/(C' Mloc p²)].
If t=1 no random steps, deterministic initial cap enough. Under stated n Mloc p²→0 and np→0 choose ε_n→0 dominating np and with ε_n²/(n Mloc p²)→∞, e.g. suitable max fractional powers. Then exponent≫n=ln D/ln d, failure→0. Thus full tilted normalized effect op within ε_n of I in probability. This proof relies only exact pair two-design twirl and weak local map near-Id, not global mixing time or spatial graph.

## 4. Uniform count tails in diamond

Define E_k=G_k†(I) where G_k is physical CP submap of all canonical Kraus paths with exactly k non-dominant jumps. E_k>=0, Σ E_k=I by actual TP. Generating effect G_z†I=Σ z^k E_k exact positive polynomial because weighting local Kraus map by z. Physical carrier conjugations preserve count effects up to input unitary, norm unchanged.

Let μ=Mloc p→∞. For low cutoff k_-=floor(c_- μ), 0<c_-<1, choose z=c_-∈(0,1). Since z^k>=z^k_- for k<=k_-,
    Σ_{k<=k_-} E_k <= z^-k_- G_z†I.
On tilted-good event G_z†I <=(1+ε) λ^Mloc I. Log upper factor
    −k_- ln z + Mloc ln(1+p(z−1)) + o(1)
      = μ[(z−1)−c_- ln z]+O(Mloc p²+1)
      =−μ[1−c_-+c_- ln c_-]+o(μ),
strictly negative coefficient by c_-≠1. Thus low-tail effect op≤exp(−Ωμ). For high cutoff k_+=ceil(c_+ μ), c_+>1, choose z=c_+; z^k>=z^k_+ for k>=k_+, same bound exp(−μ[c_+ ln c_+−c_++1]+o(μ)). (Adjust endpoints strict as desired.) Only two fixed z, their good events intersection probability→1. CP map of both tails diamond norm exactly norm of total effect (standard CP diamond identity), ≤sum exp tails. This is uniform over all system/reference inputs, including gate-dependent. No use of average input distribution.

In entropy threshold t p a→c, μ~c n/a→∞, n Mloc p²~c n²p/a, so condition n²p/a→0 sufficient and np→0 automatically (a=o(n)). For R=n²p=o(log n), a>=2ln n−O(ln ln n), R/a→0. Thus valid across general o(log n) boundary. However typical CP subchannel trace-normalization in diamond now legitimate, but centered typical count first-exit contributions still potentially exp(−Ω(n/a)) rather than exp(−Ωn); no automatic full cutoff extension. This note isolates operational count-tail theorem only. AI-assisted research, no priority claim.
