# Arbitrary connected interaction graphs with polynomial coverage

The fixed-d arbitrary-CPTP ultraweak complete forgetting theorem extends from periodic nearest-neighbor full matchings to ANY connected simple n-site interaction graph G_n, including open chains, higher-dimensional lattices, sparse graphs and complete graphs, under the following precise deterministic schedule condition. Every layer consists of a matching of graph edges (may leave sites idle), with independently drawn exact two-site unitary 2-design gates; every graph edge is acted upon at least once within every b_n consecutive layers, where b_n<=n^C for some fixed C (uniform all starts). Noise N_n is homogeneous independent sitewise after EVERY layer, including idle sites, as in preceding theorem. Then all three ultraweak entropy/Poisson/Gaussian profiles with p_n=1−λ_max normalized Choi and coefficient 2 ln d hold without any geometry restriction. This is not arbitrary deterministic gates, schedules without coverage, gate-output-only noise, or correlated randomness. Proof below supplies both mixing conditions of FIXED_QUDIT_DIMENSION_EXTENSION.md, and explicitly handles idle-site first moments.

## 1. Polynomial moment gap on any connected graph

Let R(U)=U^{tensor2} tensor overline(U)^{tensor2} be the unitary second-moment representation on vectorized two-copy operator space. For physical edge e, P_e=E_Haar R(U_e) orthogonal projector onto local two-site representation invariants. Every exact two-design has same expectation P_e. Define H_G=Σ_{e in G}(I−P_e). Let H_path=Σ_{j=1}^{n−1}(I−P_{j,j+1}) for any fixed ordering of all vertices, where these virtual pairs need not be edges of G. BHH arXiv:1208.0692 Lemmas17–18 give H_path gap γ_d>0 for all sufficiently large n at fixed d,moment2, and nullspace exactly global Haar invariant representation subspace.

For any pair u,v choose graph path v0=u,...,v_l=v of length l<=n−1. Implement arbitrary virtual two-site U_{u,v} by swapping state at u along path to v_{l−1}, applying U on last edge, and reversing swaps. It is product of m<=2n−1 local edge unitaries W_j, each path edge used at most twice. For any representation vector x, each unitary R(W_j) fixes range P_{e_j} pointwise (since this range consists of all local unitary invariants). Hence
    ||(I−R(W_j))x|| <= 2 ||(I−P_{e_j})x||.
Telescoping product difference as I−R(W_m)...R(W_1)=Σ_{j}R(W_m)...R(W_(j+1))(I−R(W_j)) (empty product at last j), and using unitary norm preservation,
    ||(I−R(U_{u,v}))x|| <= 2 Σ_j ||(I−P_{e_j})x||.
Cauchy-Schwarz and edge multiplicity <=2 give square <=16 n Σ_{e in G} ||(I−P_e)x||². Averaging U_{u,v} Haar and Jensen bounds
    ||(I−P_{u,v})x||² <=16 n Σ_e ||(I−P_e)x||².
Sum over virtual path's n−1 pairs to obtain H_path <=16 n² H_G as quadratic forms (I−P projections). Thus kernel H_G subset global Haar invariants; reverse inclusion trivial, and spectral gap of H_G on their complement at least γ_d/(16n²). This avoids needing any geometric graph expansion or path contained in graph.

## 2. Polynomial mixing under coverage schedules

Let A_j=product_{e in layer j} P_e, orthogonal projector because matching edges disjoint. A_j preserves common invariant subspace pointwise and its complement. For x_0 in complement, within a coverage block b=b_n define x_j=A_j x_(j−1), j=1,...,b. Squared norm loss
    Δ=||x_0||²−||x_b||² = Σ_{j=1}^b ||x_j−x_(j−1)||²
by Pythagorean identity. For every graph edge e choose a layer j where it occurs. Then x_j in range P_e, so
    ||(I−P_e)x_0||² <=||x_0−x_j||² <= b Δ
by telescoping differences and Cauchy. Sum over edges: <x_0,H_G x_0> <= |E(G)| b Δ. Gap implies
    ||x_b||² <= [1−γ_d/(16 n² |E(G)| b)] ||x_0||².
Since |E(G)|<=n² and b polynomial, repeating O_d(n^5 b) such blocks contracts Euclidean op norm on complement to <=q^-2 (q=d^(2n), ln q=O_d(n)). E.g. choose number blocks large constant times n^5 b using exp(-x) bound, yielding total depth L_n=O_d(n^5 b²), polynomial. Same for any start time by uniform coverage, and reversed schedule because each reverse block also covers. Independence makes moment operator product exactly A_j. Thus fresh-stretch two-copy mixing condition established uniformly; there is no need brickwork or nearest-neighbor propagation. All gate laws exact 2-design but can vary arbitrarily by edge/time.

## 3. One-copy concentration with idle sites

At moment order1, pair Haar average is completely depolarizing on the pair, tensored identity superoperator on others. Equivalently it is product of two single-site normalized-trace depolarizing projections. These projections commute across all sites, even between overlapping pair layers. Since graph connected and coverage includes every edge within b layers, every site touched at least once in each such stretch; product first-moment map is exactly global depolarizing. Therefore conditional mean zero for V_r† H V_r (any fixed traceless site H) when prefix times separated by b fresh independent layers. One cannot assert mean zero after each single layer when a site idle.

In NONUNITAL_RARE_CPTP_FAULT_PROFILE's one-copy argument, split rows into residue classes modulo b, discard first sample in each class if fewer than b preceding interval layers. Each retained class has j>=m/(2b) samples for m>=4b; conditional mgf bound for traceless bounded H now applies exactly as before. With tolerance ε/2, failure per class <=2D exp(−c m ε²/b), union over b classes, n sites, and fixed number of H choices. Restoring discarded <=b rows adds at most O_d(b/m) to average norm, negligible compared ε=n^-7 since m superpolynomial and b polynomial. Thus per-bin one-copy failure ξ<=C_d n b D exp(−c_d m ε²/b) still vanishes after any polynomial number of bins. Effects and cross-term averaging, TP correction and output near-unitality all unchanged.

Two-copy active Choi concentration samples residues L_n from Section2, so f=O_d(n^3 L_n/m) (prior n^5/m used L=O(n²)). Still f<=poly(n)/t with exponent depending only coverage exponent C and d fixed. ζ<=C_d n L_n q exp(−4n²) remains tiny. This is the only dependence on geometry in cutoff upper; all log f errors O(log n), negligible under original weak-noise conditions, including Gaussian scale. Fault binning assumes homogeneous noise on every site every layer, so unchanged. Dominant Kraus carrier unitaries in ALL_QUBIT_CPTP_ULTRAWEAK_PROFILE can no longer simply absorb into idle sites' gates if a layer leaves sites idle. See Section4 for exact repair.

## 4. Absorb deterministic single-site noise carriers even on idle wires

Polar dominant Kraus reduction N_n=Ad_V N' introduces a deterministic on-site V after every physical layer. Instead of absorbing all V blindly into the next matching (impossible on idle sites), use a rotating frame: define W_j=(V^j)^{tensor n}, with W_0=I. Physical states ρ_j evolve by N_n^{tensor n} Ad_{U_j}. Let ρ'_j=Ad_{W_j†}ρ_j. Then
    ρ'_j = N_j'^{tensor n} Ad_{U'_j}(ρ'_(j−1)),
    N_j'=Ad_{(V^{j−1})†} N' Ad_{V^{j−1}},
    U'_j=W_(j−1)† U_j W_(j−1).
This follows W_j=V^{tensor n} W_(j−1). Conjugating global matching U_j by factorized W_(j−1) changes only its acted pairs (identity on idle sites remains identity), preserves independent local exact design laws. Noise orientation N_j' now deterministic time-dependent conjugation of fixed N', with same dominant Kraus jump amplification parameters p,A and effective θ across all times.

Every previous amplification error O_d(δ p) remains unchanged under such conjugations, telescope nt terms still o(1). Approximant rare fault map M_{n,j}=Ad_{(V^{j−1})†} M_n Ad_{V^{j−1}} has same identity scalar F and active weight θ at each row, traceless CP T_row and cross C_row deterministic rotations, same normalized bounds. One-copy residue samples now use H_r deterministic possibly different at each selected row, still traceless bounded and fresh stretch exact global 1-design gives mean zero conditional on previous prefix. Two-copy fresh-stretch twirl of T_row has same Π0/(q−1) target and HS bound, no need row-homogeneous orientation. Thus one-fault bin averages and concentration work verbatim with these deterministic rotations; rank support at each location still local traceless space dimension d²−1. Fault probability, bin uniform locations and independent thinning unaffected. Final rotating frame W_t unitary product preserves τ and bijects comparator states. Actual restart output closeness transfers as before.

This fully handles arbitrary CPTP including unitary carriers and idle-site schedules. No assumption of additional random one-site gates on idle sites. Noise remains physical homogeneous before rotating-frame reduction.

## 5. Prior and scope

BHH local path spectral gap credited explicitly; graph comparison and schedule contraction here are elementary standard-style telescoping projection arguments, not a general design-theory novelty claim. Their role is to obtain polynomial moment mixing uniformly enough for the new ultraweak complete entropy profile. Prior direct measured white-noise Dalzell–Hunter-Jones–Brandão arXiv:2111.14907 and broad fixed-noise complete mixing Mele HexagonMath v2 https://hexagonmath.org/pdf/2612.03973v2 remain relevant; no historical priority assertion. Theorem remains superpoly/exponential weak noise, does not resolve polynomial/fixed weak regimes. All graphs connected with polynomial edge coverage and independent exact-design local gates, fixed local d, homogeneous independent per-site noise at every layer. AI-assisted mathematical research.
