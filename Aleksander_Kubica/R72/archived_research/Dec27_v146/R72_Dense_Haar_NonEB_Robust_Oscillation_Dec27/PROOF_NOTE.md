# R72: dense full-Haar complete forgetting for an open nonunital non-EB neighborhood of projective noise

2026-12-27. Written proof pending independent audit. Extends exact Haar classical transport contraction to genuine quantum coherence retention via a deterministic complete operator-oscillation influence matrix. No global Haar or diluted gate intervals. Not arbitrary weak quantum noise.

## Theorem

Consider N even qubits, deterministic perfect matching layers, full independent U(4) Haar on every active edge, followed by fixed site noise
    N_e=(1−e) N_C + e M,               0≤e<1/180,
where N_C is any computational-basis projective measure-and-prepare binary stochastic channel as in R72_Dense_Haar_Classical_Output_Complete_Cutoff_Dec27, and M any fixed qubit CPTP channel. Let δ=|C(0|0)−C(0|1)|, κ=(13/15)δ, and
    r=max(κ+24e,(2+24e)/4) <1.
For t realized layers Φ_t and actual restart σ_t=Φ_t(τ_N),
    E[½||Φ_t−R_σt||diamond] ≤ min(1,(9/2) N r^(t−1)).
Thus O(log N) depth suffices at fixed e,C,M uniformly all input states and arbitrary reference systems, including probes chosen after observing the circuit. For nonreplacement noise on dense alternating nearest-neighbor periodic chain, prior R72_Dense_Local_Haar_Log_Lower_Dec27 gives matching Ω(logN) lower order against arbitrary comparator.

This includes genuinely nonunital non-entanglement-breaking channels: take C(0|0)=1,C(0|1)=γ∈(0,1), M=id, e∈(0,1/180). Then N_e preserves |0><0|, sends |1><1| to γ' |0><0|+(1−γ')|1><1| with γ'=(1−e)γ>0, and maps off-diagonal |0><1| to e|0><1|. It is nonunital and not EB: normalized Choi partial transpose has principal 2×2 block [[0,e/2],[e/2,γ'/2]], determinant −e²/4<0, hence entangled Bell output. Noise strong on coherence but not EB and γ can be arbitrarily weak population bias. More formally, class is the specified convex neighborhood, not a full open diamond ball around every rank-deficient N_C; do not claim all nearby channels automatically satisfy its CP mixture form.

## 1. Complete coordinate operator seminorms

Let O Hermitian on N system qubits and arbitrary finite reference R. D_i acts on observables by computational diagonal conditional expectation on site i; E_i by completely depolarizing conditional expectation E_i O=I_i/2⊗Tr_i O. Both are unital CP contractions on operator norm including all ancillas and commute across sites. Define
    a_i(O)=½|| O_(00)^i−O_(11)^i ||op,
    b_i(O)=||O−D_i O||op,
    c_i(O)=||O−E_i O||op.
O diagonal blocks are operators on other sites and reference. Since D_i O−E_i O has two diagonal blocks ±(O00−O11)/2,
    c_i≤a_i+b_i.
Also a_i(O)≤||O||op and b_i(O)≤2||O||op. On a pair i,j, telescoping using contractions gives
    ||O−D_i D_j O||op ≤ b_i+b_j,
    ||O−E_i E_j O||op ≤ c_i+c_j.
For any unital CP map on other sites, each a_i,b_i,c_i is nonincreasing: relevant linear block difference or conditional expectation commutes with that map and norm contracts. This includes maps acting jointly on pairs disjoint from i. All statements uniform in dimensions of reference/other sites.

## 2. Backward pair step: exact componentwise inequality

For fixed Haar U on pair S={i,l} define
    T_e=(N_e†⊗N_e†) ∘ Ad_(U†)
acting on pair observables, extended identity elsewhere. This is the backwards transition from just-before-unitary of previous chronological layer to its preceding noise output in the rearranged circuit below. T_0 uses N_C†. Both unital CP maps, preserve observables independent of both pair sites.

Let M_U be deterministic 2×2 classical coordinate influence matrix from prior dense projective theorem for forward gate then C, columns input coordinate, rows output coordinate. Each expected individual entry ≤(13/30)δ by exact Haar transport calculation, so both expected row and column sums≤κ. For the present adjoint T_0, corresponding forward map is C then gate measured in computational basis (P_U ∘ C⊗C instead of C⊗C ∘ P_U). The same influence upper matrix M_U still valid: if two input configs differ only in bit k, couple first independent C transitions so other output bit identical and bit k differs with probability δ (maximal binary coupling); conditional on C outputs differing, use P_U coupling with worst context entry before C, and if same use identical output. Thus coordinate mismatches ≤δ times P_U context maximum, exactly same matrix used before. This works for either ordering and deterministic U.

For O pair-diagonal (write O=Σ_y |y><y|⊗O_y with possibly noncommuting operator blocks on rest), T_0(O) is pair-diagonal with input block x equal Σ_y P'(y|x)O_y (P' the forward C then U measured stochastic matrix). If two configs x,x' differ only in bit i, choose above classical coupling (Y,Y') and write difference of operator blocks as E[O_Y−O_Y']. Along a path flipping at most the differing coordinates one at a time,
    ||O_Y−O_Y'||op ≤ 2 Σ_(j∈S) a_j(O) 1_{Y_j≠Y'_j},
since each local diagonal difference after fixing other bit context is compression of O00^j−O11^j. Taking coupling expectation and dividing by2 gives
    a_i(T_0(O)) ≤ Σ_(j∈S) M_U(j,i) a_j(O).
For general O apply to D_iD_l O; a_j(D_iD_l O)≤a_j(O) by block compression/contraction. Residual norm ≤b_i+b_l; T_0 contraction, a_i(X)≤||X||, hence
    a_i(T_0(O))≤Σ_j M_U(j,i)a_j(O)+Σ_j b_j(O).

Perturbation T_e−T_0: expand product of N_e† on pair. Base term weight (1−e)^2, others valid unital CP maps. Difference annihilates pair-independent observables E_iE_l O. Thus
    ||(T_e−T_0)(O)||op ≤2[1−(1−e)^2] ||O−E_iE_l O||op
        ≤4e Σ_j c_j(O).
So
    a_i(T_e(O)) ≤ Σ_j M_U(j,i)a_j(O)+Σ_j b_j(O)+4eΣ_j(a_j(O)+b_j(O)).      (1)

For offdiagonal part b_i output, composition with D_i satisfies (id−D_i)N_C†=0 (N_C† outputs always diagonal), so
    (id−D_i) N_e† = e(id−D_i) M†.
Other local N_e† on pair commutes with D_i. Subtract pair-independent observable E_iE_l O which is fixed by T_e and annihilated by id−D_i. Using operator norm ≤2 for id−D_i and unital CP contractions,
    b_i(T_e(O)) ≤2e ||O−E_iE_l O||op≤2e Σ_j(a_j(O)+b_j(O)).                 (2)
Same inequalities for other site l. All hold pointwise in U, reference, input observable. For layer of disjoint pairs, other pair maps do not increase this pair's local seminorms, so componentwise bound applies to full layer by nonnegative block-diagonal (up to permutation) matrix.

## 3. Deterministic matrix influence bound and expected contraction

Collect a_i and b_i into 2N-vector v(O)≥0. Equations (1),(2) give v(T_layer O)≤A_layer v(O) componentwise for nonnegative matrix A_layer depending only realized Haar gates, e,C (not probe nor reference). Weight row vector w has weight1 on all a-coordinates, weight4 on b-coordinates; F(O)=wv(O)=Σ(a_i+4b_i).

For each a-coordinate j in some pair, weighted expected column sum of A_layer is bounded by
    Σ_i E M_U(j,i) + 2·4e + 4·2·2e = κ+24e.
For each b-coordinate j, weighted expected column sum is
    2·(1+4e)+4·2·2e = 2+24e.
Relative to its weight4 this is (2+24e)/4. Thus w E A_layer≤r w entrywise, with r specified. Since κ≤13/15 and e<1/180, κ+24e<1 and other ratio<1.

Crucial uniformity: do not apply expected contraction to gate-dependent observable directly. For each realized sequence, v(O_final)≤v_max=(all a entries1, all b entries2) whenever Hermitian ||O_final||≤1. Nonnegative matrix inequalities compose deterministically to bound every such observable over all reference sizes by same vector product. Independent layers give expectation of its weighted size at most r^s w v_max=9N r^s after s layers, regardless of later optimization; proof by conditioning on matrices closer to final (backwards fresh Haar), or direct multiplication of expected independent matrices. No union bound over probe space.

## 4. Physical chronological ordering and complete diamond to actual restart

Physical forward layers are Φ_t=N_e^⊗N Ad_Ut ... N_e^⊗N Ad_U1 (Ut product of matching gates). For any Hermitian output+reference O with ||O||≤1, first apply final noise adjoint O_0=(N_e†)^⊗N O, still ||O_0||≤1. Then apply t−1 backward transitions
    O_s=(N_e†)^⊗N Ad_(U_(t−s+1)†)(O_(s−1)),   s=1,...,t−1.
These have exactly pair map T_e above on each full matching. Result Φ_t†(O)=Ad_(U1†)(O_(t−1)) (reference identities implicit). The first gate is outside seminorm recursion; global operator deviation from system-independent expectation unchanged by it: E_all=∏E_i is normalized system partial trace with system identity, invariant under any system unitary. Thus
    ||Φ_t†(O)−E_all Φ_t†(O)||op
        =||O_(t−1)−E_all O_(t−1)||op
        ≤Σ_i c_i(O_(t−1)) ≤F(O_(t−1)).
The inequality telescopes conditional expectations across sites (they commute and contract). On the other hand for actual restart σ_t=Φ_t(τ_N),
    E_all (Φ_t†⊗id_R)(O)=I_system⊗Tr_system[(σ_t⊗I_R) O]
       =(R_σt†⊗id_R)(O),
by trace duality against arbitrary reference operator. Therefore difference of adjoints tested on any Hermitian ||O||≤1 is bounded in op norm by SAME circuit-specific scalar w A_(backward product) v_max, independent of O or R.

For any density input ρ on system and arbitrary reference, trace norm duality for Hermitian output difference is supremum over Hermitian contractions O of Tr ρ[(Φ_t†−R_σt†)⊗id](O). The above bound holds for all O, hence all density probes; Hermiticity-preserving channel difference diamond norm is supremum over such probes (standard, via Hermitian dilation/Jordan decomposition). This proves deterministic diamond bound by scalar matrix product. Take expectation and cap half diamond at1 for channel difference:
    E[½||Φ_t−R_σt||diamond] ≤min(1,(9/2)N r^(t−1)).
Markov yields high probability. This covers arbitrary references and gate-dependent worst probes as desired.

## Scope and prior

Dense U(4) Haar perfect-matching architectures, fixed microscopic noise, no diluted gaps or global Haar. Quantum noise itself need not be EB, example given. This is a perturbative neighborhood of complete dephasing/projective noise in CP-mixture directions, not unrestricted small-noise near identity or pure amplitude damping at weak strength. Bound may have nonoptimal constants; no sharp cutoff coefficient claimed. The underlying exact classical transport bound uses prior written GT derivation, pending root audit. Complete oscillation method resembles noncommutative Dobrushin/path-coupling tools, and Haar mixing in noisy circuits is prior; historical novelty not asserted. Go et al arXiv:2612.34989v1 fixed input measured TV/suffix results do not imply this optimized complete-reference assertion and are broader on some other axes. AI-assisted research and writing.
