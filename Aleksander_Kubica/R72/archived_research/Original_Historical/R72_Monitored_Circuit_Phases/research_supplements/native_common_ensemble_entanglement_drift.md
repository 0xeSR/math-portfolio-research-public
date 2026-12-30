# Intrinsic multipartition entanglement of formation versus actual monitored-Haar entropy drift
Written proof 24 December 2026. This is an intrinsic statement about the physical posterior mixed state, without circuit/preparation assumptions. It is a common-ensemble convex-roof measure, not the sum of independently optimized bipartite entanglements of formation. Not a passive lifetime theorem. Entropies in bits. Independent audit requested.

## 1. Measure and exact finite-time inequality
Let ρ be any density matrix on L even d-level sites and fix the next ordinary Haar brickwork matching with independent site projective monitors probability p>0, actual complete record Y retained. Its expected entropy loss is ℓ(ρ)=S(ρ)−E_Y S(ρ_Y)≥0. Let α={B_1,...,B_m} partition the physical sites into disjoint unions of complete matching pairs, each block has at most b sites, b even and≥2. In main application choose consecutive aligned b-site blocks, last even remainder if present, m=ceil(L/b). Define
E_blocks(ρ)=inf_{ρ=Σ_x p_x |ψ_x><ψ_x|} Σ_x p_x Σ_{j=1}^m S((ψ_x)_{B_j}).
All blocks use ONE common pure ensemble. This measure equals twice Szilárd Szalay's established α-entanglement of formation for fixed multipartition (arXiv:1503.06071, Phys Rev A 92, 042329 (2015), Eq.93 pure 1/2 sum, convex roof Eq.108/112 on singleton/downset partition); our contribution is bound below for monitored purification, not new entanglement measure. It is not in general Σ_j E_F(ρ_{B_j:B_j^c}), which allows different ensembles.

Let l=log₂d,
c_b=2 p^b / [ln2 (2d²−1)^b],
g_b(u)=2b l u+(1+u) h₂(u/(1+u)), u∈[0,1].
Then the exact inequality for every ρ,L,aligned partition is
E_blocks(ρ) ≥ S(ρ)−m g_b(min{1,sqrt[ℓ(ρ)/(m c_b)]}).
The RHS may be negative, trivially replaced by zero. No assumption of random prior state, preparation, stationarity, entropy concentration, or pre-shared resource. If block sizes smaller than b bound uses common conservative c_b. 

## 2. Ensemble labels and sequential entropy identity
Choose any finite pure ensemble ρ=Σ_x p_x |ψ_x><ψ_x|, an arbitrary purification with orthogonal label |x> (or isometry from minimal one), and measure reference label X. Since actual monitored Haar instrument efficient, full reference mutual information with complete record before this reference measurement is exactly ℓ(ρ): for pure purification conditional postmeasurement RQ remains pure and averaged reference unchanged. Data processing on reference yields
ℓ(ρ)≥I(X:Y).
Process the disjoint matching-pair blocks in any fixed order within same next layer. Their actual Born records Y_j may be correlated, but gates/masks on unprocessed block fresh independent of previous outcomes and label. Marginal records Y_<j are ordinary channel of Q_<j (plus independently sampled controls); ignoring other disjoint outputs preserves corresponding marginals. Thus strong subadditivity/data processing give
I(X:Q_{B_j}|Y_<j)=S(Q_{B_j}|Y_<j)−S(Q_{B_j}|X,Y_<j)
≥ S(Q_{B_j}|Q_{<j})−S(Q_{B_j}|X).
First inequality conditions physical system on more informative preceding quantum input rather than its measured output; second drops previous classical condition from negative term. Sum telescopes quantum entropy chain, so
Σ_j I(X:Q_{B_j}|Y_<j)≥S(ρ)−Σ_j S(Q_{B_j}|X)
=S(ρ)−Σ_x p_x Σ_j S((ψ_x)_{B_j}).
All terms finite since Q finite, despite continuous Haar flags. Conditional states referred to before processing j, unprocessed matching pairs untouched.

## 3. Informationally complete actual next-layer lower
For a given conditional history Y_<j=y let ω_XQ_B be normalized cq input, product marginal ω_X⊗ω_Q_B, and u_j(y)=half trace norm difference. Conditional entropy continuity on physical Q_B dimension≤d^b (compare to product with same marginals) yields I(X:Q_B)≤g_b(u_j(y)). g_b increasing concave: binary term equals (1+u)log₂(1+u)−u log₂u, second derivative negative for u>0, continuity at0.

On mask event all B_j sites measured, probability p^{|B_j|}≥p^b independent of state and history, record channel is product of full Haar pair measurements. Its trace-norm reconstruction inverse factor≤(2d²−1)^{b/2} by already audited frame identity: for Haar rank-one projector M in q dims, F(Z)=E Tr(MZ)M=(Z+Tr Z I)/(q(q+1)), inverse image F^-1(M)=q[(q+1)M−I] trace norm q(2q−1), average of q outcome labels contributes 1/q. Product reconstructs arbitrary spectator-operator coefficients including classical X, so normalized cq correlation after outcome+gate controls has trace norm at least 2u/(2d²−1)^{b/2}. Quantum Pinsker in bits under all-monitor event gives information ≥(2u)^2/[2 ln2 (2d²−1)^b]; masks independent and other masks contribute nonnegative. Thus actual conditional I(X:Y_j)≥c_b u_j(y)^2. Averaging and chain rule yield ℓ(ρ)≥c_b Σ_j E_y u_j².

Now Jensen twice (mean over equally weighted blocks and each history), plus u≤1 and Cauchy,
Σ_j I(X:Q_Bj|Y_<j)
≤Σ_j E g_b(u_j)≤m g_b(min{1,sqrt[(1/m)Σ E u_j²]})
≤m g_b(min{1,sqrt[ℓ(ρ)/(m c_b)]}).
Combine §2 and take inf over pure ensembles, obtaining exact inequality §1. Finite ensembles suffice for convex roof in finite dimension; no optimizing reference measurement chosen by actual circuit, only analysis exploiting arbitrary reference purification.

## 4. Native positive-phase intrinsic lower and exact limit order
For actual posterior ρ_{L,t,y}, h_{L,t}=E S(ρ)/L, δ_{L,t}=h_{L,t}−h_{L,t+1}=Eℓ/L. For consecutive aligned fixed b, m=ceil(L/b), averaging previous bound and concavity of u↦g_b(min{1,sqrt u}) gives
E_y E_blocks(ρ_{L,t,y})/L ≥ h_{L,t}−(m/L)g_b(min{1,sqrt[L δ_{L,t}/(m c_b)]}).
Take L→∞ at each fixed t, known native h_t limit; then t→∞, h_t↓h∞, δ_t=h_t−h_{t+1}→0. Thus for EVERY fixed even b,
liminf_{t→∞} liminf_{L→∞} E_y E_blocks(ρ_{L,t,y})/L ≥ h∞.
Only after these limits may send b→∞. No claim b~L or t~exp L. In standard Szalay normalization divide by2, giving h∞/2 per site. Fixed-depth entropy concentration plus Markov on ℓ also gives high Born probability in same iterated limit that E_blocks/L≥h∞−η for any η>0 (if h∞>0): first entropy≥h∞−η/2 typical at fixed t; choose drift threshold so g_b term≤η/2; average drift δ_t tends zero. For variable b(t) with g_b(sqrt[bδ_t/c_b]) / b→0, analogous finite-depth order, e.g. b(t) growing sufficiently slowly logarithmically in 1/δ_t, but fixed b statement cleanest. 

Interpretation: every single common pure-state ensemble of a typical sufficiently late high-entropy posterior must have mean sum of block entropies at least approximately h∞L. Thus average per block at least h∞ b (up to remainder and limit), at arbitrarily large FIXED block sizes. Excludes an ensemble with uniformly bounded area-law entanglement per block, and more generally mean sub-volume-law block entanglement in this iterated limit. Does not force each individual block's independently minimized E_F large, or each pure component individually volume-law, or uniform finite-size macroscopic blocks. It is a genuine mixed-state convex-roof constraint, beyond a specified preparation ensemble.

## 5. Dimension-controlled continuity and robust exclusion of low-block-entanglement ensembles
For any ρ,σ with trace distance e≤1, choose optimal (or approaching inf) finite pure ensemble of σ and its purification with orthogonal labels. Enlarge label space if necessary by zero-weight labels; Uhlmann gives purification of ρ on same label space with trace distance t≤min{1,sqrt(2e)}. Projectively measuring reference label in same basis produces pure-state ensembles of both (zero-probability labels harmless), cq trace distance≤t. Mean pure block entropy is S(B_j|X). Conditional entropy continuity on local block dimension d^{|B_j|} bounds difference≤2 t |B_j| l+(1+t)h₂(t/(1+t)). Sum and compare convex roofs, then swap ρ and σ, yielding
|E_blocks(ρ)−E_blocks(σ)|≤2t L l+m(1+t) h₂(t/(1+t)).
Independent label alphabet dimension, no L-global entropy factor beyond physical sum, and per-site continuity O(sqrt e l)+O(h₂(sqrt e)/b).

Consequently positive h∞ posterior at late thermodynamic-first times has a fixed trace-distance lower from any class of states possessing a pure decomposition with average block entropy per block uniformly O(1) (constant independent b), or more generally E_blocks/L below h∞ by a fixed margin, at sufficiently large fixed b. For example, states that are convex mixtures of pure cluster-product states with cluster spatial diameter≤r fixed: any spatial b interval entanglement in each component comes only from clusters intersecting both block/rest, whose B-side sites lie in boundary strips width r; hence S(B)≤2r l per block. Such ensembles have E_blocks/L≤2r l (m/L)≈2r l/b. Choose b≫r l/h∞. This rules out bounded-spatial-cluster entanglement mixtures robustly, even clusters and labels globally random. No claim about arbitrary nongeometric k-producibility where clusters can contain widely separated sites.

The earlier mixed-posterior shallow-preparation theorem remains separately relevant: arbitrary mixed local CPTP output need not be assumed to have a convenient common pure cluster decomposition; here the direct convex roof bound stands without a preparation model. No replacement of that proof by unproved equivalence. No passive memory lifetime result, no exact threshold, no generic zero-phase converse. 
