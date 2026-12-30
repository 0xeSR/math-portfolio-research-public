# Native monitored Haar: exact logarithmic-time passive quantum-memory threshold and logical-size exponent in the high-monitoring regime

**Sai Suhas Rangineeni**

Written mathematical proof, independent internal audit PASS. No full Lean formalization, external priority assurance or low-monitoring positive-phase lifetime claim.

Ordinary 1D even-periodic nearest-neighbor alternating matching Haar U(d²), independent rank-one computational site monitoring p, complete gate/mask/outcome record with actual Born weights. Fixed finite d≥2 and fixed sufficiently high monitoring p=1−q, 0<q<q_0 from the independently audited native entropy renewal and all-Rényi freezing theorems:

- /agent_notes/quantum_dec24_native_high_monitoring_renewal_analytic_exponent_326.md
- /agent_notes/quantum_dec24_native_high_monitoring_renyi_analytic_renewal_freezing_326.md

Entropy in nats, time T counts individual matching layers, so T=c ln L has natural log. For maximally mixed physical input π_{d^L}, let S_a be Rényi posterior entropy, conditional on actual recorded trajectory. Earlier theorem gives h_{T,a}=lim_{L→∞ even} Eπ S_a/L and exact temporal root r_a=lim_{T→∞} h_{T,a}^{1/T}∈(0,1). Fix d,q throughout. r_a is positive continuous, strictly decreases from a=0 to1, then freezes r_a=r_1 for 1≤a≤∞. Its renewal root is explicitly analytic in q near0. This proof now controls joint time/size T=Θ(ln L), rather than applying iterated limits without justification.

## 1. Exact statements

Define c_a^*=−1/ln r_a>0 and c_*:=c_1^*=c_∞^*. For any fixed c>0, take T_L=⌊c ln L⌋, β_a=1+c ln r_a. Then:

1. Uniform finite-ring mean at this scaling satisfies Eπ S_a(T_L)=L^{β_a+o(1)} for each fixed a∈[0,∞]. If β_a>0, S_a/Eπ S_a→1 in probability; in particular entropy diverges with high probability, and a lower-tail estimate below gives Pr(S_a≤(1/2)μ_L)≤exp[−C μ_L/ln L] for μ_L=L^{β_a+o(1)} the truncated mean. If β_a<0, entropy→0 in mean and probability. No critical-window assertion at β_a=0.
2. Because r_0>r_1, c_0^*>c_*. For c_*<c<c_0^*, actual full-record normalized posterior has von Neumann entropy tending to zero (and min entropy too), while Hartley entropy diverges like L^{β_0+o(1)} in probability. Hence its nonzero rank is exp(L^{β_0+o(1)}) even as its entropy vanishes. Rank by itself is not an operational memory witness.
3. Passive quantum memory operational theorem: initial encoder of logical dimension K_L into the L physical sites with no extra quantum system available through storage, no feedback or intermediate recovery; terminal decoder may use all actual classical labels and final physical system. Initial encoder and decoder deterministic functions as specified (decoder may depend on record), not selected after seeing actual future circuit. Criterion is averaged channel over classical outcomes/controls with entanglement fidelity on maximally entangled logical input, and constructive achievability in diamond norm. For 0<c<c_*, write β=1+c ln r_1∈(0,1).
   - There exist fixed initial isometric encoders and terminal record-dependent decoders with vanishing diamond error and ln K_L≥L^{β-o(1)}. Equivalently for every θ<β, ln K_L≥L^θ for all sufficiently large L.
   - For any sequence of arbitrary CPTP encoders (can discard internal environment, but no encoder environment, quantum side register or pre-shared entanglement bypasses the gap) and record-dependent CPTP decoders with average entanglement fidelity→1, ln K_L≤L^{β+o(1)}. Thus the achievable *logical qubit count* has exact polynomial exponent β (constant conversion ln2), not just fixed-K capacity.
   - For c>c_*, every such encoder/decoder, including arbitrary growing K_L, has average entanglement fidelity at most 1/K_L+o(1), uniformly in the encoder and K_L≥2. In particular even a fixed logical qubit cannot reliably survive. The o(1) bound is independent of K_L.
   - No assertion at c=c_* or on subleading memory rate within the polynomial exponent, optimal constants, efficiency of passive encoding/decoding, or low-monitoring positive-phase exponential lifetime. This is a sharp *high-monitoring logarithmic* storage threshold, not critical p. At c=0 the horizon is zero and full identity storage is trivial (β=1).

All probabilities in statement 1 are under π physical input's actual Born measure, whereas statement 3's achievability/converse use the actual Born law of their own encoded input, not a replacement by π statistics. The bridge is the instrument effect compression and covariance proved below.

## 2. Uniform local truncation, exact prior Born ensemble and dependence graph

Use the audited measured-wire source-gauge component decomposition. For fixed mask, active open components' Haar/outcome ensembles after the measure-preserving relabeling factor exactly as normalized causal instruments. A component may have many top roots; define random root reward Z_i=S_a(C_i)/o_i for each unmeasured final site i in a component touching bottom, where o_i is that component's number of unmeasured top leaves. For measured root or component not touching bottom assign zero. Here S_a(C_i) is conditional actual entropy of its normalized pure Choi branch's physical marginal; under the relabeling its law depends solely on the fixed-mask shape, independent component ensemble across distinct components. The original total posterior S_a in distribution equals sum_i Z_i because entropy is additive on tensor products (including Hartley and min) and the gauge change of variables preserves actual Born density and posterior spectrum. Thus it is legitimate to work in this reparametrized probability space for moment/concentration of total entropy. Always

 0≤Z_i≤b:=ln d

by component physical dimension d^{o_i}. Distinct roots of same component may be completely correlated; never assume root independence without separation.

For integer M≥1 truncate reward X_i=Z_i if its open component contains at most M random open edges, else X_i=0, retaining zero for inactive/measured roots. The event/shape in the truncated nonzero case is determined by mask data in a spatial radius M+2 around root, at all time layers 1,…,T. Indeed root gate is adjacent to that terminal site; every graph edge traverses one physical wire and gate spatial positions advance by at most one site in the natural overlapping-pair graph (choose gate left endpoint; neighboring shifted pairs sharing a site differ in left endpoint by one). Exploring until all incident queried edges closed or until M+1 open edges discovered needs at most M+2 spatial distance from root. If a component size exceeds M, detection by this stopped BFS still uses masks within this radius (path discovery to any visited vertex has ≤M+1 edges). Thus the shape/zero decision is locally measurable in mask alone. For a finite even ring L>4M+10 this neighborhood injectively lifts to infinite line with same brickwork parity; no wrap issue. Labels on all gates/masks of that neighborhood may exist throughout T; dependence claim is spatial, not temporal.

Uniform tail bound: for a specified open top root of any mask, its finite connected open component with m random open edges can be encoded by stopped rooted BFS of unknown incident wires, at most 4m slots and m−1 open marks beyond root edge. ≤2^(4m)=16^m possible shapes at fixed root, independent of T,L, since connected gate count≤m and every gate at most4 ports. Each occurrence probability ≤q^m. Therefore

 E(Z_i−X_i)≤ b Σ_{m>M}(16q)^m.   (2)

On infinite line no infinite root component for q<1/16 (also simple-path bound); on finite ring all sizes finite. This bound holds uniformly in T,L and order a. The same bound controls difference between infinite-line mean root reward and its truncated counterpart. Finite-ring expectation E X_i is exactly the infinite-line truncated expectation for L>4M+10: mask shape distribution and component Born law agree in lift, including initial reference sites and measured bras. Site parity/time symmetry ensures root means spatially identical (even translations and matching-preserving reflection; or use averages of two parities, both match); the infinite root mean equals thermodynamic-first h_{T,a} by the earlier component limit. Summing (2) on ring and infinite line gives

 |Eπ S_a(T)−L h_{T,a}|≤2 b L Σ_{m>M}(16q)^m,
 |μ_L−L h_{T,a}|≤b L Σ_{m>M}(16q)^m,   μ_L:=E Σ_i X_i.   (3)

This is uniform time comparison, no finite-depth causal bound proportional to T needed.

Any family of roots whose pairwise cyclic spatial distances exceed 2M+4 has **jointly independent X_i**. Proof: their stopped exploration mask neighborhoods are disjoint, hence independent. Conditional on entire mask, each selected nonzero truncated shape is a distinct component: if two roots shared a component with ≤M open edges their spatial distance would be ≤M+2, contradiction. Their conditional Born ensembles factor by exact source gauge law. Each conditional distribution depends only on the locally determined shape; zero rewards deterministic. Integrating product conditional distributions over independent local mask data gives joint independence, not just pairwise. The local outcome law need not be expressible as a chosen stochastic seed per gate; this factorization suffices. Possible components larger than M produce zero by local decision, so cannot reintroduce external record dependence.

Let cyclic graph connect roots at distance ≤2M+4. Its max degree ≤4M+8, greedy proper coloring into R≤4M+9 color classes; within each class X_i jointly independent. For covariance, disjoint colors not assumed independent. Nonadjacent covariance vanishes; for each i,j adjacent or equal, Cov(X_i,X_j)≤E X_i X_j≤b E X_i. Summing over all ordered pairs that may covary,

 Var(Σ X_i)≤R b μ_L.   (4)

For a sharper lower tail use Hölder across the R colors I_j, θ=1/(R b). Because X_i∈[0,b], convex exponential lies below its chord, e^(−X_i/b) ≤1−(1−e^−1)X_i/b. Then

 E e^(−θ Σ_i X_i)
 ≤∏_(j=1)^R (E e^(−Rθ Σ_(i∈I_j) X_i))^(1/R)
 =∏_i (E e^(−X_i/b))^(1/R)
 ≤exp[−(1−e^−1) μ_L/(R b)].

Hence by Markov,

 Pr(Σ_i Z_i≤μ_L/2)≤Pr(Σ_i X_i≤μ_L/2)
 ≤exp[−(1/2−e^−1) μ_L/(R b)].   (5)

We used only X_i≤Z_i; no need exclude all large components with high probability, which could weaken this exponential estimate.

## 3. The logarithmic time scale, all-order purification thresholds

At T_L=⌊c ln L⌋, earlier exact root limit gives log h_{T_L,a}=T_L[ln r_a+o(1)]=c ln L ln r_a+o(ln L). Positivity of h_T follows from isolated paths. Thus L h_{T_L,a}=L^{β_a+o(1)}. Choose M=ceil(A ln L) with fixed A sufficiently large depending on q,c,a so the error in (3) is O(L^{-B}) with B>|β_a|+2. This is possible since 16q<1 (shrink q_0 if needed). In particular tail error o(L h_T) even arbitrarily close to threshold, and Eπ S_a, μ_L both equal L^{β_a+o(1)} for each fixed c. No claim uniform if c itself approaches c_* with L. If β_a>0, μ_L≫ln L and (4) gives Σ X_i/μ_L→1 in probability; the nonnegative difference Σ(Z_i−X_i) has expectation o(μ_L) by (2), so Markov gives S_a/Eπ S_a→1. Equation (5) gives stretched-exponential lower-tail bound exp(−C μ_L/ln L). If β_a<0, mean→0, Markov gives convergence to zero in probability. For intermediate c between c_* and c_0^* as stated, the same actual π Born record ensemble satisfies S_1→0 and S_0=L^{β_0+o_P(1)} with probability→1 by union of two probability-one events (the latter follows from mean scaling and concentration). No need rank entropy continuity.

For quantum achievability take a=∞, and write μ=μ_L (its truncated min-entropy mean). Then β_∞=β_1=β>0 below c_*. Under π physical input, λ_max(ρ_y)=e^(−S_∞(ρ_y)), where ρ_y denotes normalized physical posterior on actual complete label y. By (5),

 m_L:=Eπ λ_max(ρ_y) ≤ e^(−μ/2)+exp[−C μ/ln L] ≤ 2 exp[−C' μ/ln L]

for all large L, with constants positive depending on fixed d,q,c. This is stronger than merely λ_max→0 in probability; it allows growing logical K. Both physical and input-reference posterior have same eigenvalues because all instruments are efficient and maximally mixed input is purified.

## 4. One fixed random-code existence and exact actual-Born compression bound

Let D=d^L. Write M_y:C^D→C^D for trajectory Kraus operator indexed by full recorded gates, masks and outcomes over T. Use base measure ν(dy) = independent product Haar control and mask probabilities times counting measurement outcome labels (finite per mask). Its trace-preserving normalization ∫ M_y†M_y ν(dy)=I follows by channel completeness; no outcomes are averaged inside a trajectory. Let E_y=M_y†M_y, p_y=Tr E_y/D the π input's outcome density with respect ν. If p_y>0, write σ_y=E_y/Tr E_y, normalized input effect; its transpose is π reference posterior, spectrum equals normalized π physical posterior. Integrate with weight p_y ν for expectation Eπ. Zero effects may be ignored under every encoded Born law.

Choose Haar random orthonormal frame V:C^K→C^D, K≤D, independent of actual circuit/records. Encode via V. For logical maximally entangled input with reference R of dimension K, unnormalized conditional reference matrix is A_y=(V†E_y V)^T/K, true encoded outcome density p_y^V=Tr A_y. We bound trace norm of complete classical-record/reference state against π_K⊗the original π_D record law:

 ∫ ||A_y−p_y π_K||_1 ν(dy)
 = ∫ p_y ||(D/K) V†σ_y V−I_K/K||_1 ν(dy).   (6)

The transpose does not affect trace norm. No assertion encoded outcomes have density p_y: this is a comparison target, actual p_y^V on left.

For any fixed trace-one PSD σ on D, write v_i columns of V. Haar column moment gives E v_i†σv_i=1/D and

 Var(v_i†σv_i)=(Trσ²−1/D)/(D(D+1))≤Trσ²/D²,

by the standard second moment E |v><v|^⊗2=(I+swap)/(D(D+1)). For i≠j, condition on v_i; v_j uniform in v_i^⊥, so

 E|v_i†σv_j|² = [Trσ²−1/D]/(D²−1) ≤2 Trσ²/D²

for D≥2, by subtracting expected |v_i†σv_i|² from E v_i†σ²v_i and dividing D−1. Consequently

 E ||(D/K)V†σ V−I_K/K||_F² ≤2 Trσ²,
 E ||(D/K)V†σ V−I_K/K||_1 ≤√(2K Trσ²)

by rank-K Schatten inequality and Cauchy-Schwarz. Integrate (6) and use Jensen:

 E_V ∫ ||A_y−p_y π_K||_1 ν ≤√(2K Eπ Trσ_y²) ≤√(2K m_L),   (7)

because Trσ²≤λ_max(σ). Therefore at least one **deterministic** frame V_L has integrated trace error bounded by this right side (or arbitrarily closely, which does not affect asymptotics). It is chosen as a function of L,T,d,p and the known statistical channel before actual random gates/labels for storage. No need computationally efficient frame search. Denote bound η_L.

Tracing out R in (6) gives ∫|p_y^V−p_y|≤η_L. For encoded actual posterior ρ^V_{R|y}=A_y/p_y^V, triangle yields

 ∫ p_y^V ||ρ^V_{R|y}−π_K||_1 ν≤2η_L.

For each y, encoded joint RQ is pure (isometric encoder, efficient trajectory). Uhlmann theorem gives an output decoding isometry on physical Q to a logical K-register plus ancilla whose conditional squared overlap with maximally entangled R/logical target times auxiliary pure state is ≥F_sq(ρ^V_{R|y},π_K)≥(1−δ_y)^2, δ_y=.5||ρ^V_R−π_K||_1. Discard auxiliary output to obtain a CPTP conditional decoder, selected measurably in y (e.g. finite tolerance nets of Stinespring isometries at each fixed finite D,K, or deterministic measurable Schmidt bases). Its average entanglement infidelity on encoded complete actual Born ensemble is ≤2 E_Vencoded δ_y≤2η_L. Here tolerance may be taken arbitrarily small; use one fixed record-conditioned decoder map, not a postselected success rule. Averaging over all outcomes and controls produces one recovered logical CPTP map. By Fuchs–van de Graaf applied to its normalized Choi state and pure ideal Choi, trace distance ≤2√(2η_L) in trace norm. Standard finite-dimensional Choi bound gives diamond error ≤2K√(2η_L). For completeness, any pure logical/reference input of Schmidt rank≤K is obtained by applying a matrix W of Hilbert-Schmidt norm √K (thus op norm≤√K) to the reference of normalized maximally entangled state; its output trace norm for channel difference is at most K times normalized-Choi trace norm. Convexity handles mixed input; ancillary dimension K suffices for Hermiticity-preserving channel difference.

From Section3 m_L≤2 exp(−a μ/ln L), take K_L=floor(exp(a μ/(20 ln L))) for all large L, with a>0 smaller than the constant C' there. K_L≤D because μ≤L ln d and exponent <L ln d for large L; also K_L≥2 since μ≫ln L. Then (7) gives η_L≤2 exp(−(19/40) a μ/ln L), hence 2 K_L sqrt(2η_L)→0 exponentially in μ/ln L. Thus fixed deterministic isometric code and decoder achieve vanishing diamond error with ln K_L=Θ_{d,q,c}(μ/ln L)=L^{β+o(1)}, proving achievability stated (lower exponent notation β−o(1)). This is passive through storage: one initial isometry, then original uncontrolled circuit, only final use of the complete record.

## 5. Arbitrary CPTP encoder converse by exact first-layer symmetry, and strong fixed-qubit impossibility above threshold

Let arbitrary CPTP encoder from logical K to physical D, no extra quantum bypass or outside shared entanglement available to decoder. On maximally entangled test with reference R, let ρ_Q be its physical marginal at time zero (possibly mixed and correlated with inaccessible purifying encoder environment). The actual conditional physical entropy averaged over trajectory laws equals the entropy perspective

 ℱ(ρ_Q)=∫ Tr(M_yρ_Q M_y†) S(M_yρ_QM_y†/Tr(M_yρ_QM_y†)) ν(dy),

with zero-weight terms zero. This is concave in ρ_Q, since entropy perspective is concave: for a mixture of inputs each unnormalized branch is their sum and normalized output is the corresponding weight-normalized mixture; apply concavity and multiply trace. The expression is invariant under conjugating the input by any product of local d-dimensional Weyl unitaries (indeed product of arbitrary local unitaries), because first layer is a full independent Haar matching. For fixed W=⊗_i W_i, absorb W into the right side of each first-layer pair Haar gate U_{ij}→U_{ij}(W_i⊗W_j), exactly without affecting later masks/gates/outcome labels or base measure ν (relabel first controls in complete record). Kraus outputs satisfy M_y W=M_{y'} under this Haar-preserving bijection. Thus ℱ(Wρ W†)=ℱ(ρ). Averaging over all local Weyl choices gives π_D by the exact on-site unitary 1-design identity; concavity and invariance imply

 E_encoded S(Q_y)=ℱ(ρ_Q) ≤ℱ(π_D)=Eπ S_1(T).   (8)

This exact bound does not assume the encoder itself Haar/random or input state pure. It also handles encoder selected by classical randomness independent of the gates by conditioning on its value and averaging, with decoder allowed its classical value. No physical quantum system can bypass through that randomness.

Let RQ_y be normalized conditional reference+physical state under encoded law, possibly mixed because encoder environment discarded (or inaccessible). Let decoder map each record's physical output to logical output L', normalized decoded R L' state ω_y, final average ω=∫ p_y^enc ω_y ν, where p_y^enc is the arbitrary encoder's actual outcome density. For each branch coherent information I(R⟩Q)_y=S(Q_y)−S(RQ_y)≤S(Q_y). Coherent info cannot increase under decoder on Q by strong subadditivity. It is convex under mixing output states (conditional entropy concave), so without invoking differential entropy for continuous record,

 I(R⟩L')_ω ≤∫ p_y^enc I(R⟩L')_{ω_y} ν
           ≤∫ p_y^enc I(R⟩Q)_{RQ_y} ν
           ≤Eπ S_1(T).

These statements also follow via giving Y classical to decoder and entropy chain, but above handles continuous record directly. If average entanglement fidelity f_L=〈Φ_K|ω|Φ_K〉→1, then trace distance δ_L=.5||ω−Φ_K||_1≤√(1−f_L). Conditional entropy continuity in reference dimension K (e.g. Winter bound 2δ ln K+(1+δ)h(δ/(1+δ))) yields

 (1−2δ_L) ln K−(1+δ_L)h(δ_L/(1+δ_L)) ≤ I(R⟩L')_ω ≤ Eπ S_1(T).

For c<c_*, mean right side=L^{β+o(1)} by Section3. Since δ_L→0, ln K≤L^{β+o(1)} (uniform in growing K). This also precludes ever claiming rate greater than the polynomial exponent from random encoder construction.

For c>c_*, right side ε_L=Eπ S_1(T)→0. Stronger than the above coherent information inequality, we show a dimension-free entanglement fidelity bound for every encoder/decoder. Given actual record and normalized RQ_y, let Π_y project physical Q onto a maximal eigenvector |v_y> of its marginal Q_y, with eigenvalue b_y=λ_max(Q_y)>0 (choose measurable tie rule). Since S(Q_y)≥−ln b_y≥1−b_y, the normalized projected joint state

 ρ̃_{RQ|y}=(I_R⊗Π_y) ρ_{RQ|y} (I_R⊗Π_y)/b_y

is a product between R and the pure Q vector, and has trace distance to original ≤√(1−b_y)≤√S(Q_y). To justify this version of gentle projection without an extra normalization penalty, choose a purification of ρ_{RQ|y}; normalize its Π_y-projection, whose inner product with original purification is √b_y. Pure-state trace distance equals √(1−b_y); partial trace contractivity gives the stated bound. Decode each product trial using the same actual record-dependent decoder and average with the original actual weights p_y^enc (no physical projection conducted; just mathematical product comparator). This gives a separable normalized R L' state, at trace distance to ω at most

 E_encoded √S(Q_y)≤√E_encoded S(Q_y)≤√ε_L

by Jensen and (8). Every separable state on K×K has squared overlap with maximally entangled |Φ_K> at most 1/K (Schmidt/Cauchy bound on pure product, then convexity). Thus since test effect |Φ><Φ| has op norm1, trace-distance characterization gives

 f_L ≤1/K+√ε_L.

This o(1) is uniform in all CPTP encoders and terminal decoders and in growing K. It is a strong converse in entanglement fidelity, no inference from low entropy of π to encoded law without the exact covariance comparison.

## 6. Prior art and limits

The abstract operational methods here use established random-subspace decoupling, Haar 2nd moments, Uhlmann's theorem, entropy continuity and strong subadditivity; no novelty asserted for them. Earlier internal V6 spectral input-twirl and heralded recovery already contain related general channel lemmas; this proof provides an explicit self-contained fixed passive code and converse at the new native logarithmic time. The new substantive application is combining exact **actual spatial Haar** high-monitoring temporal roots with uniform joint-size component truncation and concentration to get the exact logarithmic purification/memory coefficient and growing logical-size exponent. Relevant primary prior work on dynamical purification includes Gullans–Huse arXiv:1905.05195, Fidkowski–Haah–Hastings arXiv:2008.10611, and global random-matrix monitored models Bulchandani–Sondhi–Chalker arXiv:2312.09216; the previously audited renewal papers discuss their scopes. These sources establish qualitative purification phases or global-Haar/time scalings, not claimed superseded. Focused additional novelty review is appropriate before historical claims; no external guarantee. No result on generic critical point, positive-density phase, exponential native storage time, or an actual adaptive fault-tolerant implementation follows.
## AI disclosure

AI assistance was used to develop the mathematical arguments, check their details, and prepare this written proof. The recorded verification is internal mathematical auditing, not full Lean formalization or external peer review.
