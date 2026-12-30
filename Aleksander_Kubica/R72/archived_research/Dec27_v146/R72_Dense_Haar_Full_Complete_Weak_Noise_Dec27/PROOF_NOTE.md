# R72 candidate: dense one-dimensional Haar circuits forget in complete full-system diamond at logarithmic depth for every fixed nonunitary qubit channel

2026-12-27. Written complete argument conditional only on the published mathematical cone-weight estimate of Go–Jeong–Oh–Lim arXiv:2612.34989v1 Lemma F.3, used with its exact hypotheses. Independent root audit requested. No historical priority/optimal coefficient claim. Distinguish source's fixed-input average reset theorem from the new uniform circuit-dependent complete upgrade.

## Statement

Let N even qubits on a periodic nearest-neighbor chain, alternating two perfect matching layers of independent full Haar U(4) gates, each followed by a fixed single-qubit CPTP noise channel N_chan at all sites. Suppose N_chan is nonunitary. Let Φ_d realized d-layer full-system channel, actual restart state σ_d=Φ_d(τ_N), τ_N=I/2^N. There exist finite positive constants C,c,K depending only on N_chan, not N, such that for every integer ℓ sufficiently large with 4ℓ+4m_0+O(1)<N (m_0 fixed noise-dependent margin below), and prefix length T=ceil(C ℓ),
    E[½||Φ_(T+ℓ)−R_σ(T+ℓ)||diamond] ≤ K N exp(−c ℓ).
In particular, for any fixed error/failure targets ε,η∈(0,1), d=O(log(N/(εη))) suffices (for this logarithmic depth fitting spatial cone condition, e.g. ε,η inverse polynomial); for all larger d, min-replacer distance is nonincreasing under CPTP continuation and actual-restart bound is also nonincreasing by a direct contraction identity (see final paragraph). This is full-system output, arbitrary reference and probes chosen after observing entire realized circuit. Fixed arbitrarily weak amplitude damping γ>0 is included. For nonreplacement channels, prior dense lower theorem gives Θ(logN) depth order at fixed noise; constants not asserted optimal. Pure or mixed replacement noise trivial after one layer.

Key mechanism: first run a prefix long enough that ANY input's local cone-preparation marginal is almost a known restart marginal, uniformly even for a probe chosen from future suffix gates. Then use the source's exact state-dependent reset estimate for the suffix, with its known restart marginal independent of suffix cone gates. This avoids any unjustified expectation/supremum exchange.

## 1. External primary lemma and exact reset setup

Primary source: Byeongseon Go, Hyunseok Jeong, Changhun Oh, Youngrong Lim, *On the complexity of random circuit sampling under general single-qubit noise*, arXiv:2612.34989v1 (https://arxiv.org/abs/2612.34989v1 ; PDF https://arxiv.org/pdf/2612.34989v1). Appendix F, Proposition F.1 and Lemmas F.2–F.3, especially Eqs. (F8),(F9),(F13)–(F23). Their proof considers fixed circuit-independent input (possibly entangled with reference), and averages reset error before any subsequent measurement. It does not by itself bound circuit-dependent-input diamond or full channel supremum.

We use their Lemma F.3 in its exact cone geometry: a reset pair A in first row of a 1D alternating matching suffix of ℓ layers. Choose fixed integer margin m_0≥1 determined only by noise dissipation ν=1−||B||F²/3>0. Row1 includes pair A and m_0 adjacent pairs on each side. Each next row includes every gate touching previous row's wires; in 1D alternating matching its central cone gains two sites per row, plus fixed margin. Total final interval I has m_c=2ℓ+4m_0 wires. Each wire, after first entering, stays in cone for remaining rows. Cone evolution Φ_C acts on these m_c wires with dormant wires idle until first entering, applying their included Haar gates and noise following each included gate. All other physical gates/noise are outside cone. For N large enough to unwrap the periodic chain interval, this is exactly source's open-chain cone pattern. Gate laws independent Haar (a fortiori independent exact unitary 2-designs).

On I define D_A(X)=τ_A⊗Tr_A X, the two-qubit completely depolarizing reset on A (identity elsewhere). For each output Pauli P on I set
    L_P=(id−D_A)† Φ_C†(P),   Q_C=Σ_P L_P².
Each L_P Hermitian. As rederived below,
    E_C Q_C=Z_ℓ I_I,
    Z_ℓ=Σ_(Q input Pauli: Q|_A≠I_A) Σ_(P output Pauli)
          E_C [Tr(P Φ_C(Q/2^m_c))²].
Here the squared trace is of the real scalar, not matrix square. Precisely this Z_ℓ is the nonnegative support-weight sum in source Lemma F.3, with initial weights 3^|S| 1_{S∩A≠∅}. That lemma proves for ν>0 a fixed margin m_0 and constants C_0, λ∈(0,1) (for ν=1 replacement trivial) such that
    Z_ℓ≤C_0 ℓ λ^ℓ ≤K_0 exp(−c_0 ℓ).                       (1)
Their λ=u s² with u=1−ν and finite margin s<5/2 chosen such that u s²<1; no large-N or small-bias assumption in Appendix F. We use (1) as a primary external mathematical theorem, not a new derivation of their cone estimate. All other steps, including conditional complete upgrade, proved here. The local theorem used for prefix is our separate R72_Weak_Noise_Complete_Local_Output_Dec27/PROOF_NOTE.md (written proof), not their fixed-probe TV result.

For clarity, ν>0 follows for any nonunitary qubit CPTP because singular values of B≤1, equality all1 would force b=0 by Bloch ball average and B orthogonal, hence unitary if CP. If B=0, channel is replacement and theorem immediate; otherwise u∈(0,1), source lemma applicable.

## 2. Exact deterministic complete reset inequality, with no reference dimension penalty

Fix any realized cone gates. Let ρ be ANY density on I plus arbitrary reference R (which can include all other physical system wires). This state may depend on entire realized circuit; deterministic inequality does not require independence. Let
    Y=[Φ_C(id−D_A)⊗id_R](ρ).
For Hermitian contraction O on I⊗R, expand
    O=Σ_P P⊗O_P,
where O_P=2^(-m_c)Tr_I[(P⊗I) O] Hermitian (partial trace cyclic for P on traced system) and orthogonality gives
    Σ_P O_P²=2^(-m_c)Tr_I O² ≤I_R.
Indeed expand O², trace Pauli cross terms vanish. Since O²≤I, normalized partial trace yields operator order ≤I. By adjoint trace duality,
    Tr OY=Σ_P Tr[ρ (L_P⊗O_P)].
Apply Cauchy-Schwarz to sequences (L_P⊗I), (I⊗O_P) in state-weighted Hilbert semiproduct <X,Y>_ρ=Trρ X†Y:
    |Tr OY|² ≤ [Σ_P Trρ (L_P²⊗I)] [Σ_P Trρ(I⊗O_P²)]
             ≤ Tr[ρ_I Q_C].
This uses no normalized reference trace and no factor depending on dim R. Optimize over Hermitian contractions O (trace norm duality for Hermitian Y); gives exact deterministic bound
    ||Y||_1² ≤ Tr[ρ_I Q_C].                                (2)
Norm of each L_P≤2 because Φ_C† unital CP contraction, D_A†=D_A unital CP conditional expectation, id−D_A norm≤2. There are exactly 4^m_c Pauli labels P, so deterministic worst bound
    Q_C≥0,   ||Q_C||op≤4·4^m_c.                            (3)

Now prove scalar expectation. For every input Pauli V on I, Phi_C∘Ad_V has the same channel law as Φ_C: for each wire its V factor propagates trivially through identities until first cone gate acting on it; absorb V into right multiplication of that gate, combining if both inputs first enter there. Gates before entry do not touch wire. Each Haar gate law right-invariant and independent, so joint gate law unchanged. D_A commutes with conjugation by every Pauli V. Thus replacing Φ_C by Φ_C∘Ad_V conjugates every L_P by V† and Q_C by V†, preserving its distribution. Therefore E_C Q_C commutes with all Pauli strings, whose span is full matrix algebra; it is scalar Z_ℓ I. Taking normalized trace and expanding L_P in input Pauli basis, D_A removes exactly terms trivial on A, and trace duality gives
    2^(-m_c)Tr L_P²
      =Σ_(Q:Q|A≠I) [2^(-m_c)Tr Q Φ_C†(P)]²
      =Σ_(Q:Q|A≠I) [Tr P Φ_C(Q/2^m_c)]².
Summing gives precise scalar Z_ℓ above, source Lemma F.3. In particular if σ_I is any state independent of cone gates (may depend on other circuit gates), conditional expectation of Tr σ_I Q_C equals Z_ℓ, with no dimension penalty. We emphatically do not replace E||Q_C||op by Z_ℓ; (3) is the deterministic bound used to absorb uniform-input error from prefix.

## 3. Prefix complete reduced channel estimate on entire cone preparation support

Let prefix Φ_T from first T noisy layers, independent of all suffix gates; define σ_pre=Φ_T(τ_N). Fix pair A at first suffix matching and its enlarged cone final interval I as above. Let Λ_A be the composition of all OUTSIDE-CONE operations of suffix (gates and their site noise), with original chronological order among themselves. It is a depth≤ℓ nearest-neighbor circuit if viewed in original layer slots with identities at omitted sites. All outside-only ops precede their respective first cone entry on any wire that later enters. The cone's row-wise visited wire set is monotone: every later gate touching entered wire is included, and noise following included gate is inside. Thus any outside op chronologically after an inside op is supported disjointly from that inside op (its wires as yet not entered); their maps commute. Reorder all outside ops before all cone ops by these commuting swaps, preserving relative order within each class. The full suffix factorizes exactly as
    Φ_suffix=(Φ_C⊗id_(I^c)) ∘ Λ_A,
where Φ_C on I has dormant wires idle until entry. Outside ops never touch pair A (entered at first row); hence Λ_A commutes with D_A. Noise channel fixed, local noise product across sites, no correlated outside-inside noise used.

The reduced output on I of Λ_A depends only on the input marginal on J, the interval I expanded by ℓ sites at each end (cyclic contiguous, length k_J≤m_c+2ℓ=4ℓ+4m_0). Proof by Heisenberg locality: any observable supported I propagated backward through outside-only depth≤ℓ expands support by at most one graph edge per layer, so support contained in J; expectations thus determined by marginal J for every density, with arbitrary correlations. Equivalently exists CPTP map Λ_A^(J→I) from J to I: append fixed τ on J^c, run Λ_A, trace I^c. It reproduces same marginal for all actual inputs by above dual support equality. We can add before Λ_A any previous disjoint pair resets at cut, which are product single-site replacers (τ_A=τ⊗τ). Such product map does not enlarge backward support, so still exists CPTP map from J to I for Λ_A D_prev. No assumption of product input or independence of initial correlations.

Define prefix realized local complete error
    e_J = ||Tr_(J^c) Φ_T − R_(Tr_(J^c) σ_pre)||diamond.
For any full system+external reference probe ξ, even if selected after seeing all prefix and suffix gates, its PREFIX system marginal on J differs from restart marginal by trace norm≤e_J (diamond bound uniform over all inputs; in fact unassisted supremum already sufficient at this step). Applying same CPTP map Λ_A D_prev from J to I gives
    ||ρ_I(ξ)−σ_I||_1≤e_J,                                  (4)
where ρ(ξ)=[Λ_A D_prev Φ_T⊗id_Rext](ξ) viewed on cone I plus outside and reference, and σ_I is its I marginal with initial system τ_N and no reference. Here D_prev any product of disjoint pair resets at cut before suffix; σ_I depends on prefix gates, outside suffix gates, deterministic pair reset list, and fixed τ input, NOT on inside cone gates. (All suffix inside gates reordered to run after this state.) This is true jointly under conditioning on prefix and outside suffix gates. We stress arbitrary probe ξ itself may depend on all inside gates; inequality (4) is deterministic uniform in ξ, not an expectation conditioned on that probe.

Our prior complete local-output theorem for dense Haar ring states, writing
    r=(||B||F²+||b||²)/3<1,   a=−ln r>0,
and any contiguous k≤T interval with T≥T_0(a),
    E e_J ≤ 3T 4^k exp[−a(T−1)/4].                         (5)
This theorem controls all circuit-dependent probes and arbitrary external reference via exact Pauli-square transfer, bounded-speed harmonic ancestry, and deterministic operator ℓ1 bound before supremum. Its proof is in R72_Weak_Noise_Complete_Local_Output_Dec27/PROOF_NOTE.md. If r=0 then replacement immediate. For general nonunitary replacement with nonzero r also trivial, otherwise 0<r<1. In particular (5) applies to ENTIRE cone preparation support J, not merely pair A or final local output; choose T sufficiently large proportional to ℓ so k_J≤T. The interval J may wrap around ring but remains contiguous and width<N by stated geometry. Local theorem support packing valid cyclic.

## 4. From fixed-probe cone estimate to uniform expected complete reset error

Fix all realized gates. For difference caused by inserting reset D_A after D_prev at cut, output-reference operator equals, by exact reordering and commutation,
    [Φ_suffix(id−D_A)D_prev Φ_T⊗id_Rext](ξ)
       = [Φ_C(id−D_A)⊗id_(I^c,Rext)](ρ(ξ)).
Apply (2), then (4),(3):
    ||[Φ_suffix(id−D_A)D_prev Φ_T⊗id](ξ)||_1²
       ≤ Tr[ρ_I(ξ) Q_C]
       ≤ Tr[σ_I Q_C]+e_J ||Q_C||op
       ≤ Tr[σ_I Q_C]+4·4^m_c e_J.                         (6)
RHS depends only realized gates and deterministic resets, not input or reference. Thus supremum over arbitrary density probes (even circuit-dependent) yields deterministic squared diamond bound for this HP difference of channels. Standard channel-discrimination characterization of diamond norm for HP map suffices; or Hermitian dilation and Jordan decomposition. No union bound over reference dimension or probe net.

Take expectations on RHS. Conditional on prefix and all outside cone gates, σ_I is independent of inside gates, as proved; E_C Q_C=Z_ℓ I so E Tr σ_I Q_C=Z_ℓ. The second term bound is deterministic factor times E e_J (prefix randomness only). Jensen/Cauchy yields
    E ||Φ_suffix(id−D_A)D_prev Φ_T||diamond
      ≤ sqrt[ Z_ℓ + 4·4^m_c E e_J ]
      ≤ sqrt[ K_0 e^(−c_0 ℓ)
                +12 T 4^(m_c+k_J) e^(−a(T−1)/4) ].          (7)
Here expectation of supremum was taken only AFTER uniform deterministic (6); this is the exact operational upgrade missing in source's fixed independent probe estimate. Reference dimensions never enter (2),(4),(6); only finite physical cone label count 4^m_c occurs, beaten by longer prefix.

Since m_c≤2ℓ+4m_0, k_J≤4ℓ+4m_0, sum≤6ℓ+8m_0. Choose constant C≥5+4m_0, and large enough
    (a C/4) > 6 ln4 + c_0 +1,
then T=ceil(C ℓ) ensures k_J≤T for all ℓ sufficiently large and second term ≤K'_0 e^(−c_0 ℓ) (absorb factor T and fixed margin). Also T≥T_0(a). Thus for some K_1,c_1>0 depending only noise,
    E ||Φ_suffix(id−D_A)D_prev Φ_T||diamond ≤K_1 e^(−c_1 ℓ).  (8)
Uniform over reset pair at first suffix matching and arbitrary prior subset of disjoint pairs (deterministically ordered). No independence between different pair error estimates needed in final sum.

## 5. Telescope all disjoint resets into full-system replacer

Enumerate N/2 disjoint pairs of first suffix matching A_1,...,A_(N/2). Let D_(<j)=∏_(i<j)D_Ai and D_(all) completely depolarizing replacer to τ_N. Define full Φ=Φ_suffix Φ_T. Exact telescoping
    Φ−Φ_suffix D_(all) Φ_T
      = Σ_j Φ_suffix (id−D_Aj) D_(<j) Φ_T.
Each term is a difference of CPTP maps as in (8); previous resets disjoint, product local. Since Φ_T TP, Φ_suffix D_all Φ_T equals the replacer R_(Φ_suffix τ_N), with every reference output product. Triangle and (8):
    E ||Φ−R_(Φ_suffix τ_N)||diamond ≤ (N/2) K_1 e^(−c_1 ℓ).
To actual restart σ=Φ(τ_N), observe for every realized circuit
    ||σ−Φ_suffix(τ_N)||_1 ≤ ||Φ−R_(Φ_suffix τ_N)||diamond,
and diamond between two replacers equals trace norm of output difference. Hence
    ½||Φ−R_σ||diamond ≤ ||Φ−R_(Φ_suffix τ_N)||diamond
and expectation bounded as claimed with adjusted constants. This is full-system quantum output and all reference systems. Min-replacer distance is no larger than this actual-restart distance.

For fixed ε,η choose ℓ≥(ln(KN/(εη)))/c, ensuring sufficiently large and physical interval width<N; in particular any inverse-polynomial targets satisfy eventually. Markov gives probability≥1−η that actual-restart complete half diamond≤ε. If add arbitrary further CPTP layers Λ after established prefix+suffix, new actual restart Λσ, and
    ΛΦ−R_(Λσ)=Λ(Φ−R_σ)
so diamond contracts for each realization, no accumulation. For targets exponentially tiny requiring ℓ comparable N, theorem as stated only within spatial cone fitting; asymptotic O(logN) fixed/inverse-poly targets unaffected.

## 6. Scope, dependencies and prior comparison

This is candidate positive resolution of dense full-system logarithmic order for every fixed nonunitary qubit CPTP under independent full Haar gates on alternating nearest-neighbor periodic chain. Local depth exactly actual matching+noise layers, no inserted single-site gaps, no global macro-Haar. Actual restart state allowed nonuniform and gate-dependent, no tracial approximation. Arbitrarily weak FIXED AD included; constants C,c may deteriorate badly as noise weak; no uniform vanishing-noise upper (indeed prior deterministic entropy budget contradicts such extension), no optimal sharp coefficient, no higher-dimensional arbitrary graph claim.

External proof dependency explicitly Go et al arXiv:2612.34989v1 Lemma F.3 (fixed nonunitary channel, 1D enlarged cone squared-weight decay), and standard quantum trace duality/Haar moments. Their Prop F1 fixed input independent cone gates includes arbitrary reference joint trace norm but cannot exchange expectation and supremum. Their Thm5(i) uses spatial gate resets and sampling for any fixed noise on 1D product input; not full adversarial-input diamond. Cor2 measured suffix forgetting at small bias likewise weaker/different. Our mechanism adds a longer randomized prefix with uniform complete reduced-output estimate on the cone PREPARATION support; its error beats worst deterministic op norm of Q_C, allowing adversarial probes and telescope of a whole layer of resets. This is not an implication from individual local marginals alone (parity-mask obstruction), but uses source's genuine Haar reset forgetting with independent baseline plus exact causal geometry. Historical priority of this combination and local theorem requires independent expert literature audit; no priority, Lean verification, publication or numerical score asserted. AI-assisted research and writing.
