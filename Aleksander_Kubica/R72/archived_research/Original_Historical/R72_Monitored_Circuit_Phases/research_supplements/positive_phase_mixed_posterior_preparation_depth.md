**Author: Sai Suhas Rangineeni.** Independent mathematical audit passed. No end-to-end Lean verification, external historical priority confirmation, or passive exponential lifetime proof claimed.

# Native positive-phase physical posterior preparation obstruction, including shared classical randomness
Independently audited written proof, 24 December 2026, extending audited specified-reference trajectory theorem. The object now the mixed physical conditional state ρ_Q itself, not a chosen Choi purification. For actual monitored Haar p>0 and local dimension d≥2, if S(ρ_Q)≥hL and its expected next-layer actual Born purification drift ℓ(ρ)=S(ρ)−E S(ρ_next) is small, it cannot be approximated by shallow deterministic CPTP preparation from product resources, nor even arbitrary shared CLASSICAL random mixtures of such preparations. No bound against arbitrarily pre-entangled quantum resources, no passive exponential lifetime or homogeneous p monotonicity. Independent mathematical audit passed.

## 1. Scope, local purification model
Radius-r product-resource mixed-state preparation means a finite local CPTP circuit from independent inputs/ancillas, with a pure Stinespring dilation on retained physical Q_i and environment registers E_i grouped by spatial site, having exact independence of combined output regions separated by >2r. This property holds for standard depth-r nearest-neighbor CPTP circuits: purify each initial product state locally, dilate each local gate with pure local ancilla, keep discarded environments at their local output sites, coherently implement local classical feedforward (within causal depth). No postselection. More generally it holds for a structural causal DAG of bounded backwards radius on retained Q, including all local source nodes/fresh ancillas: prune nodes with no path to retained Q, retain each Stinespring environment and assign it to one downstream physical output Q_i. Its input ancestors are subset of chosen output structural cone, so groups assigned to spatial i have same radius. Input purifying partners can remain at own input sites. This is an abstract grouping for independence; no claim physical routing cost for such assigned environment registers. One may restrict theorem to standard local-depth circuits if structural-cone definition differs. Arbitrary finite local ancillary dimension allowed, and comparing pure environment dimension may grow with L.

Let h∈(0,l], l=log₂d. Claim constants ε_mix>0,A,B>0 depending h,d,p, for any fixed r and sufficiently large even ring L depending r: if S(ρ)≥hL and ρ within trace distance ε_mix (half trace norm) of a convex mixture of radius-r product-prepared mixed states, then ℓ(ρ)≥A exp(−B(r+1))L. Large-L threshold requires L exp(−O(r))≫1 for robust version; valid fixed r or sufficiently small c log L uniformly. All labels/circuits may depend on supplied target's entire historical record; fresh next-layer Haar gates/masks independent. p>0 essential. Shared classical seed arbitrary; no postselected preparation. 

## 2. Product-resource case, dimension-free reference measurement
First suppose ρ close to one shallow σ_Q, Tdist≤e, e sufficiently small h,d-dependent. Choose pure product-dilation σ̃_QE as above. Add fixed local pure ancillas if necessary for reference dimension≥d^L. By Uhlmann and Fuchs–van de Graaf inequalities choose purification ψ'_QE of ρ on same environment with Tdist(ψ',σ̃)≤sqrt(2e). Entropy loss ℓ(ρ) under efficient instrument equals I(E:Y_full) on ψ' regardless of purification, since each normalized conditional Q state has same entropy as its conditional pure-state reference.

Entropy continuity on physical Q of dimension d^L gives S(σ_Q)≥hL−e L l−h₂(e)≥(3/4)hL for large L. Partition spatial sites into full b-site aligned blocks N, b even ≥128(r+1)l/h minimal such, remainder <b. Trim 2r+1 sites on each side to physical interior A⊂Q_N. Under pure σ̃, physical A independent of entire spatial exterior C (all Q and E outside N), by disjoint cones. For pure tripartite A,B,C, I(A:B)+I(A:C)=2S(A); B=E_N Q_{N\A}. Since I(A:C)=0 and conditional MI with Q_buffer bounded by twice its entropy log dimension,
I(Q_N:E_N)_σ̃ ≥ I(A:E_N)_σ̃ ≥ 2 S(A)_σ−2|buffer| l.
Sum across blocks: Σ S(A)≥S(σ_Q)−|gaps|l by subadditivity, where total gaps≤(4r+2)L/b+b. Thus
Σ_N I(Q_N:E_N)_σ̃ ≥2 S(σ_Q)−4(4r+2)L l/b−2b l ≥hL
for large L and b chosen, increasing b constant if desired. Reference E_N dimension absent from all estimates. Select Ω(L/b) high blocks I≥hb/2 of one parity, separated>2r, dropping seam block as needed, m≥hL/(16bl). Their combined Q_N E_N states exactly product under σ̃.

Trace correlation between E_N and Q_N on high blocks ≥h/(8l) in half trace norm by conditional entropy continuity on physical Q_N dim q=d^b (same argument as audited trajectory theorem). Need fixed reference measurement independent of potentially enormous E_N dimension. For Δ=σ̃_EQ−σ̃_E⊗σ̃_Q Hermitian, expand in Q matrix units Δ=Σ_{a,b} Δ_{ab}⊗|a><b|. Some block has norm≥||Δ||₁/q². One of its Hermitian real/imaginary parts H (defined using adjoint) has ||H||₁≥||Δ||₁/(2q²). Let S=sign H on E (Hermitian contraction). The binary POVM (I±S)/2 on E induces classical-E/Q correlation with trace norm equal to ||Tr_E[(S⊗I)Δ]||₁ (because Tr_EΔ=0). That Hermitian operator has an (a,b) matrix element Tr(S Δ_ab) with magnitude≥||H||₁, so norm≥||Δ||₁/(2q²). This measurement may depend on σ̃ block, but is fixed before Q next-layer controls/outcomes. It is an analysis-only operation on E, not part of physical evolution.

On the block's physical Q_N, use actual next layer Haar pair instruments and masks, local b-site whole block aligned. Conditional event all b monitored probability p^b, product Haar frame inverse  (2d²−1)^(b/2) as audited. Therefore resulting classical joint law under σ̃ (binary reference outcome X_N, physical Y_N) differs in TV from product marginals by at least
κ_b=p^b h/[16 l d^(2b)(2d²−1)^(b/2)].
No E dimension factor. Under σ̃, selected spatial blocks independent, so all classical pair laws product. Under actual purification ψ' same joint measurement law is within sqrt(2e) TV, which can be fixed <1/12 by choose e≤1/288 (and entropy continuity condition). Apply identical Hahn score/Hoeffding and marginal-ratio trimming proof of audited trajectory theorem: with a=mκ_b²/2, exact block-product law Q has event high probability and product-marginal probability≤e^-a; trim likelihood ratios of actual P marginals at exp(a/4), so binary I_P≥a/(8ln2) bits for large L (m κ_b² sufficiently large). Data processing from reference E and full next record yields ℓ(ρ)≥I_P≥A_0 exp(−B_0(r+1))L. This proves product-resource case for mixed physical ρ itself, robust fixed e=e_0(h,d,p)>0 independent r. The same applies to any entropy threshold h' by replacing constants. Exponent lower bound conservative.

## 3. Arbitrary shared classical mixture: actual ensemble purification
Suppose σ=Σ_x p_x σ_x mixture of radius-r product-prepared states, arbitrarily many components. For continuous/infinite seed, approximate mixture arbitrarily well by finite convex combination in finite-dimensional state space (Bochner/convex-hull approximation); choose approximation slack by using smaller trace-error threshold. Thus finite case suffices. For each σ_x choose local pure dilation σ̃_x,QE, padding local E dimensions to common maxima across finitely many x, with fixed pure ancillas not affecting cones. Build purification of σ with orthogonal global label X:
|Σ>=Σ_x sqrt(p_x)|x>_X |σ̃_x>_QE.
By Uhlmann choose pure |Ψ>_XEQ purifying actual ρ with Tdist(Ψ,Σ)≤δ=√(2e) (add fixed ancillary dims if necessary). Measure label X: obtains actual ensemble τ_XQ=Σ_x p'_x |x><x|⊗ρ_x (plus pure conditional E references), within trace distance δ of approximate cq τ̃_XQ=Σ p_x |x><x|⊗σ_x. In particular
Σ_x p'_x Tdist(ρ_x,σ_x)≤2δ
by adding/subtracting p_x σ_x in each block and using classical marginal TV≤δ. For zero p_x labels if padding, assign any product σ_x (or original finite labels all positive).

Actual entropy loss ℓ(ρ)=I(XE:Y_full)_Ψ. Measuring X as classical register data processing gives
ℓ(ρ) ≥ I(X:Y_full)_τ + Σ_x p'_x ℓ(ρ_x).
Conditional E state after X outcome pure with Q, and actual Q instrument unaffected by commuting reference measurement; hence exact chain identity on dephased X cq state. Next Haar gates/masks independent of labels.

Case A: Σ p'_x S(ρ_x)≥hL/2. Because individual entropy≤L l, probability component S(ρ_x)≥hL/4 is at least h/(4l). From average trace error≤2δ, probability Tdist(ρ_x,σ_x)> e_0(h/4,d,p) ≤2δ/e_0 by Markov. Choose δ≤h e_0/(16 l), then a fraction ≥h/(8l) are both high entropy and close to product-resource radius-r σ_x. Apply §2 at threshold h/4, yielding average component drift≥[h/(8l)] A_0 exp(−B_0(r+1))L. Hence target ℓ positive. No circuit/control distribution assumptions on σ_x beyond local product prep.

## 4. Low component entropy: local records reveal label information
Case B: Σ p'_x S(ρ_x)<hL/2. Then I(X:Q)_τ=S(ρ)−Σp'S(ρ_x)≥hL/2. Partition ring into full even blocks length b≥512(r+1)l/h with b minimal even, align to next matching, remove even g=2(r+1) sites each side (g>2r+1 if r integer, b≫g). Interiors B_j even and aligned; mutually separated>2r including seam, total removed sites |W|≤2gL/b+b. Let A=union B_j. For σ_x, disjoint causal cones imply σ_{x,A}=⊗_j σ_{x,B_j} exactly. Thus conditional total correlation TC(A|X)_{τ̃}=Σ S(B_j|X)−S(A|X)=0. Conditional entropy continuity on Q_j dimensions d^|B_j| and union dimension d^|A|, conditioning classical X arbitrary alphabet, gives
TC(A|X)_τ ≤4δ L l+(m+1)(1+δ)h₂(δ/(1+δ)),
where m full blocks; compare each conditional entropy and union via standard bounded-dimension conditional continuity. For δ sufficiently small h/(128l), b≥512/h, and L large, ≤hL/8. (Use additive term ≤2(m+1), m≤L/b.) Also
I(X:A)_τ≥I(X:Q)_τ−2|W| l≥3hL/8
by CMI dimension bound and large b,L. Thus I(X:A)−TC(A|X)≥hL/4.

Process actual next-layer instruments in order on the separated interiors, with records Y_j. Since matching aligned, these are disjoint packets and their marginal record laws equal the corresponding subset of the full next layer regardless other packets. Before processing block j, conditional classical-quantum state on X,Q_j given earlier record Y_<j. Strong subadditivity/data processing gives
I(X:Q_j|Y_<j)
= S(Q_j|Y_<j)−S(Q_j|X,Y_<j)
≥ S(Q_j|Q_<j)−S(Q_j|X).
First inequality since Y_<j obtained by channel on earlier Q blocks (controls/masks independent); second via conditioning on classical Y. Sum over j implies
Σ_j I(X:Q_j|Y_<j) ≥ S(A)−Σ_j S(Q_j|X)=I(X:A)−TC(A|X)≥hL/4.
Equivalently the sum of mean conditional nonnegative local MI ≥hL/4.

For every conditional history, local MI≤2b l. If conditional I≥h b/8, conditional trace correlation between classical X and Q_j ≥h/(32l) by conditional entropy continuity on Q_j and b≥512/h: I≤2T b l+2, and 2≤hb/16. The sum over blocks of probabilities of such high conditional histories is ≥hL/(16 b l), since low histories contribute≤(h b/8)m≤hL/8 and total ≥hL/4. On each high history actual full-monitor event on Q_j probability p^{|B_j|}≥p^b; known Haar product frame inverse bound ≤(2d²−1)^(b/2). Thus conditional info gain I(X:Y_j) ≥ c_b>0 uniformly, e.g.
c_b = p^b [h/(16l)]² /[2 ln2 (2d²−1)^b]
by quantum/classical Pinsker after measurement (trace correlation norm≥h/(16l)), conditioning on full-mask event independent of X. Other masks contribute nonnegative. Sum conditional chain rule gives
I(X:Y_A)=Σ I(X:Y_j|Y_<j) ≥ c_b hL/(16 b l).
Full record reveals at least that: I(X:Y_full)≥I(X:Y_A). Since c_b exponential in b and b=O(r+1), ℓ(ρ)≥A exp(−B(r+1))L. This bound in Case B does not require a product-testing sample bound beyond L≫b, but Case A uses §2's L exp(−O(r)) large.

Choose ε_mix positive small enough to accommodate all fixed δ=√(2e) conditions, finite-mixture approximation slack, e_0(h/4) component requirement, and h,d constants. Independent of r,L. This proves stated mixture lower for mixed physical posterior, robust full record known, arbitrarily much shared classical randomness allowed. No quantum pre-shared entanglement.

## 5. Native implication
For monitored Haar posterior ρ_y at time t, entropy S(ρ_y)=S(reference) and expected next-layer entropy loss ℓ(ρ_y)≥0. Average over actual Born histories =L δ_{L,t}. For ρ_y high entropy≥hL and ε_mix-approximable by radius-r mixtures, pointwise lower gives probability≤A^-1 exp(B(r+1)) δ_{L,t}. At fixed t, thermodynamic entropy concentration previously audited; if h<h∞ positive high entropy probability→1 as L→∞. Then t→∞, δ_t→0 implies unbounded preparation radius for physical mixed state itself at fixed trace error. Quantitative r(t)=c ln(1/δ_t) with L→∞ first. Finite-horizon occupation bound via telescoping, logarithmic r≤c ln L under robust proof's sample thresholds. Does not imply linear depth from exponential horizon absent stronger finite-size estimates. No passive lifetime resolution.

Priority: Suzuki–Haferkamp–Eisert–Faist arXiv:2305.15475, Quantum 9 1627 (2025) exact gate-count complexity transition at p=1/2 is standard related result, not this robust causal-radius mixed posterior inference; monitored-code purification and informational power literature likewise relevant. Candidate original mechanism robust drift-versus-preparation for conditional physical state allowing arbitrary shared-classical shallow mixtures, no end-to-end Lean or external priority confirmation.


**Related work.** Suzuki, Haferkamp, Eisert and Faist, *Quantum complexity phase transitions in monitored random circuits*, arXiv:2305.15475, Quantum 9, 1627 (2025), Theorem 5, treats exact gate-count complexity at the percolation threshold, rather than the robust local causal-radius, mixed posterior and shared-resource questions here. No first general monitored complexity transition claim.

**AI disclosure.** AI was used in developing, drafting, checking and revising the mathematical arguments. Formal verification and external specialist evaluation remain separate.

