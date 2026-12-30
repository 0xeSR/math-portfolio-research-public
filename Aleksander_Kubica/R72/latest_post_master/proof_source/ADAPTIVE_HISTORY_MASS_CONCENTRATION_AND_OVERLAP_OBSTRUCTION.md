# Adaptive normalized-history mass concentration and an exact shared-pattern covariance obstruction

Post-master R72 upper-bound work, Dec 28. This note proves a genuinely new ingredient for the adaptive Gaussian LIGHT upper, not the light purity bound itself. It controls actual synthetic history traces uniformly conditional on their own selected modal data, resolving one normalization gap of spatial clusters. It also identifies the precise failure of naive shared-pattern conditional two-history normalization. Main inherited adaptive rotation and notation: ADAPTIVE_SPACETIME_GRAM_ALL_BETA_ONE_CONVERSE.md (root written audit accepted). Fixed local dimension d, stationary independent exact2design periodic 1D full brickwork, arbitrary homogeneous weak CPTP. For this ingredient assume fixed beta>1, p=n^-beta, a=ln1/p, mu~2n ln d/a and polynomial depth as before. More generally a=Theta(ln n), Mp²=o1 and mu p log²n=o1 suffice, with polynomial M exponent bounded. No light Choi→diamond upper claimed.

## 1. Exact obstruction: one-history scalarization does NOT yield two-history bistochasticity

Consider normalized traceless nonunitary local jump A=sqrt(2)|0><1|, physically the normalized amplitude-damping jump. On two qubits, write L=A⊗I. Its normalized HS norm is one. For an independent two-qubit Haar gate U between two applications of L, normalized history mass

    m(U)=Tr[(L U L)†(L U L)]/4
        =Tr[P_0 U† P_1 U],

where P_0,P_1 are the rank-two orthogonal projectors onto first-site |0>, |1> tensor second site. Verify: LL†=2P0, L†L=2P1, cyclic norm squared=Tr[(LL†)U†(L†L)U]/4. Haar first moment gives E m=Tr P0 Tr P1/4=1.

For Haar (or exact2design), E m²=16/15 exactly. Derive directly: E[(U†P1U)⊗(U†P1U)]=a I+b Swap on C^4⊗C^4, with equations 16a+4b=(TrP1)²=4, 4a+16b=Tr P1²=2. Thus a=7/30, b=1/15. Then E m²=4a+2b=28/30+2/15=16/15. This computation uses ordinary trace, not normalized trace twice. For k disjoint two-qubit gates with same-site jumps before/after their independent gates, all other rows common unitary factors; fixed normalized raw history mass is product of independent m(U) factors. Mean1, second moment (16/15)^k. Thus conditional spatially crowded common raw patterns can have exponential trace-mass variance despite exact one-history scalarization. Treating common marked normalized histories as deterministic trace mass1, or assuming the same local first-design average factors the two-history mass, is wrong. This is an obstruction to a proposed proof step, not a failure of the actual full cutoff: such very-close repeated faults are rare under fixed beta>1.

Equivalent covariance map obstruction: on operator Hilbert space, normalized paired maps M:X→A X B† have scalar-to-total squared factor tr(A†A B†B). It can equal d for A=B=sqrt(d)|0><1| (normalized trace notation), though both normalized HS norms1. Even local Haar covariance twirls before/after do not make it bistochastic on the identity/traceless two-sector. For A=B rank-one lowering, the exact scalar/traceless transfer on normalized sector masses is
    [[1,(d-1)/(d²-1)],[d-1,(d²-2d+1)/(d²-1)]].
At d=2 its spectral radius is 4/3. These examples show that overlap-defect tracking is indispensable. They do not rule out averaging over independent light histories and rarity.

## 2. Uniform local variance lemma in a clean ideal cone

Let X be ANY Hermitian supported operator (not necessarily local singleton) on an even periodic d-level ring, tr_norm X=0. Let U_s be s fresh alternating rows of independent exact2design pair gates, with s<=n/8 so singleton cones fit. Then for ANY fixed density matrix rho on whole system, even entangled across all sites,

    E |Tr[rho U_s† X U_s]|² <= C_d e^(-c_d s) ||X||_(2,tr)².      (V)

Constants depend only fixed d, independent support size or input. No supremum over circuit-dependent rho is taken; conditioning on outside gates is permitted only if rho independent the fresh cone.

Proof: use local normalized Hilbert-Schmidt orthonormal unitary generalized Weyl basis, identity and d²-1 nonidentity labels; no prime-d assumption. On each pair, exact2design adjoint covariance fixes identity and uniformly distributes squared coefficients across all nonidentity pair labels, with zero cross covariances; identity-nonidentity cross zero by firstdesign. First full matching makes global cross covariance diagonal (each distinct pair basis output yields a zero factor unless same output; identity output can only come from identity input). Thus expected squared overlap of evolved X with rho is ||X||² times the average of |Tr(rho P_alpha)|² over classical support/axis heatbath starting at a mixture of nonzero initial Weyl strings with weights squared coefficients normalized. For each nonempty active pair, uniform nonidentity output has support left/right probability 1/(d²+1), both (d²-1)/(d²+1). Conditional on final support S, final nonzero axes independent uniform over d²-1 choices (last matching heatbath). For ANY fixed support S,

    (d²-1)^(-|S|) sum_(axes nonzero on S) |Tr(rho P_alpha)|²
      <= [d/(d²-1)]^|S|,

because reduced rho_S density and Parseval over complete local Weyl basis yields sum over ALL d^(2|S|) basis elements equal d^|S| Tr(rho_S²)<=d^|S|. This argument does not require contiguous support or independent rho.

Heatbath support is attractive by sharing each active-pair output choice: nonempty starting support dominates process from any of its occupied sites. Singleton support growth on unwrapped line has exact endpoint/interior law (general d version of the prior qubit proof in R72_Dense_Haar_Full_Complete_Weak_Noise_Dec27/SELF_CONTAINED_UNIVERSAL_PROOF.md §6): conditional left/right endpoints, each strictly interior site independently occupied probability 1-1/d². Induct: interior complete pair with iid such inputs is empty prob d^-4, active conditional law exactly uniform nonidentity pair support, so output same product law. Distinct front pairs deterministically active; outer output occupied probability d²/(d²+1), and conditional outer occupied, inner probability1-1/d²; if outer absent, inner occupied. When fronts same pair, support width<=2, no interior. Conditional new endpoints therefore independent interior Bernoulli with parameter1-1/d². Next matching front-center distance D has increments sum of two independent ±1 with plus probability d²/(d²+1)>=4/5 at distinct front gates, and at D=0 split to2 with probability(d²-1)/(d²+1)>=3/5. It stochastically dominates reflected walk with increments sum of two iid ±1 of plus probability3/4, because at zero split probability ≥(3/4)² and at positive distance outward probabilities dominate; monotone transition in distance gives coupling. That walk dominates its unreflected positive-drift increments; Hoeffding gives Pr(D_s<s/2)<=e^-c s. Conditional interior Chernoff then Pr(|S_s|<c' s)<=C e^-c'' s. Singleton cone fits ring s<=n/8, any starting site/parity. Attractivity transfers weight tail to every nonzero initial support (even if large). Taking expectation of [d/(d²-1)]^|S| yields C_d e^-c_d s, proving V. For s=0 use trivial bound only if desired; V used for s large.

First moment E U_s† X U_s=0 for s>=1 by one complete exact1design row, or equivalently by averaging only gates in its backward cone (outside gates irrelevant). If X is positive normalized trace one, apply V to X-I with squared normalized HS norm<=||X||². The law on cone gates only exactly equals full circuit's law on the evolved observable by locality. All constants valid for stationary or nonidentical independent exact2design gates.

## 3. Retain adaptive sectors with strengthened geometry at negligible scalar/physical cost

Use adaptive dyadic partition of the converse, allowing arbitrary fixed guard K depending d and desired polynomial exponent (the proof there only requires sufficiently large fixed K, and all estimates merely change fixed constants). Let r0=A log n for a fixed A large below, and use top cell L there, L=o(n). For each good leaf C at nominal scale s_C, define h_C=max(s_C,r0). Retain only sectors with no bad leaves and no final odd raw fault, and with every distinct occupied good leaf pair obeying: either temporal interval distance >K h_max or cyclic spatial interval distance >K h_max, h_max=max(h_C,h_C'). For pairs with max(s_C,s_C')>=r0 this is automatic by adaptive guard. For smaller pairs, violation implies two original raw fault slots within O_K(r0) in BOTH coordinates, since each leaf side O(r0) and exactly one original fault. Similarly a terminal non-isolated bad leaf implies raw pair within constant spacetime distance. Expected number such raw close pairs ≤C_K M p² r0²=C_K mu p r0²=o1 for fixed beta>1. Odd final row raw loss ≤np=o1. Therefore total scalar raw sector omission o1; actual physical sector mass omission also o_p(1) by exact actual annealed raw count/location law and exact controlled rotation preserving these sectors. The rule depends only sectors/leaf rectangles, not actual unresolved good positions after rotation. This is a CP retained subchannel, not an altered circuit.

Thus on retained sectors all history branches consist entirely of normalized traceless good mode operators each at its leaf's end row, with temporal-spatial isolation radius h_C and no bad type tuples. For conditioning on modes, fix the entire gate data determining their mode matrices/eigenvalues (the local padded gate sets strictly after each window's first row). The assigned scalar weight and light selection based on its own modal information are measurable in that own data. In particular we do NOT condition on a second independent history's gate data.

## 4. Strong per-history normalized mass conditional on own modal data

Fix any retained sector and any one positive-weight modal history h (modal indices fixed). Order its normalized effective mode insertions by nondecreasing end row, tie-breaking arbitrary fixed. By adaptive causal relocation lemma, its relative operator is same chronological ideal circuit with these local normalized effective A_C insertions at respective final rows b_C. Let m_j=Tr(K_j†K_j)/D be normalized HS mass after first j insertions in this reordered circuit; ideal unitaries before next event do not change mass. m_0=1. Claim for every desired fixed exponent B>0 choose constants K,A sufficiently large (independent n), then uniformly conditional on h's own gate-mode data,

    E m_j =1 for all j,
    E |m_final-1|² <= n^-B.                                  (M)

Conditional expectation is over all other independent ideal gate draws. The statement concerns synthetic normalized ops, not physical nonTP branch normalization.

Consider event C, interval [a_C,b_C], side lengths O(s_C), height ≤3s_C. Its normalized positive effect A_C†A_C has support width O(s_C), normalized local trace1. Pull this effect backwards through its OWN window to before first row: conjugate by all ideal gates (condition on them if not already in modal data), extends support to width k≤C_0 s_C with fixed C_0 and preserves trace1 and normalized HS norm. All other earlier-end insertions whose end rows within this window spatially far and commute through propagated effect by strengthened guard; same causal factorization used in adaptive converse D2. Denote resulting local effect X_0. Positivity and normalized local trace1 imply max eigenvalue≤d^k, and ||X_0-I||_(2,tr)²<=d^k (indeed Tr X_0²/d^k ≤ max eigenvalue).

Choose r_C=ceil(C_1(s_C+r0)) clean rows preceding a_C (if insufficient rows, use all rows back to time zero, handled below). C_1 fixed so c_d C_1>C_0 ln d+1 using V, and large enough r0 coefficient A gives arbitrarily high n^-exponent later. All these cones fit n for n large since r_C=O_K(L+r0)=o(n). Let fresh backward cone be all gates in these r_C rows causally reaching X_0's support (not full global rows). Its spatial width O(s_C+r_C). Choose K so large compared C_0,C_1 and padding constants that every OTHER event with end in interval [a_C-r_C,b_C] has its own window's temporal distance to C at most r_C+O(1)<K max(h_C,h_other), hence its spatial interval gap exceeds K max. Its effective operator support plus backwards propagation down to a_C-r_C, including full matching pair boundary, is disjoint from the fresh cone and C's propagated effect support. Other modal gate sets overlapping these times also disjoint from fresh cone by same spatial separation; one's own modal gates occur at/after a_C, not in prefix. Gates in fresh cone are therefore independent of all own modal data, all conditioned events earlier than prefix cut, and all gates outside cone.

### Exact dual product factorization even with nonTP earlier insertions

This is stronger than a naive assertion that local reduced states ignore distant postselection. Start dual mass expression at event C end (latest among first j); pull its effect backwards through the ideal gates up to cutoff before row a_C-r_C. At crossing another earlier-end event factor B', it commutes with current target effect X by disjoint support, so B'† X Y B'=X B'†Y B'. At ideal gates conjugation preserves product. Thus at cutoff, dual effect from all first j events after cutoff is precisely X_prefix Y_other, with disjoint supports, X_prefix=U_prefix† X_0 U_prefix supported target backward cone, Y_other positive from all OTHER after-cutoff insertions (their cones may overlap among themselves). Y_other is independent of all selected fresh cone gates: in the circuit with target removed, no other backward effect reaches any selected gate's pair sites on its row, so those gates act on identity factor and cancel. This follows from the uniform spatial guard at those rows, not from postselection no-signaling. The PSD state Z at cutoff generated by all prior events/ideal gates before cutoff is also independent of fresh cone gates. Then

    m_j = Tr[Z X_prefix Y_other]
        = Tr[R X_prefix],
    m_(j-1) = Tr[Z Y_other] = Tr R,

where R=Tr_outside[(I⊗sqrt(Y_other)) Z (I⊗sqrt(Y_other))] is PSD on target cone, with ordinary trace normalization Z=K_prior K_prior†/D. R depends on outside gates and mode data but not fresh cone gates. This includes earlier events at SAME end row, by tie order and support separation. If Tr R=0 both masses zero. Otherwise rho=R/Tr R is genuine density on target cone, extended arbitrarily outside for applying V. This algebra explicitly respects nonunitary postselection.

Condition on all ideal gates outside fresh cone (and own mode data fixed). First moment E X_prefix=I there, so E[m_j | outside]=m_(j-1), which itself independent fresh cone gates. By V,

    E[(m_j-m_(j-1))² | outside]
       <= m_(j-1)² C_d e^-c_d r_C ||X_0-I||²_(2,tr)
       <= m_(j-1)² n^(-B')

for any required fixed B', using choices C_1,A. Thus E[m_j² | outside]<= (1+n^-B')m_(j-1)². If fewer than r_C rows exist before a_C, choose cutoff initial time zero: exact disjoint-support factorization still holds, Z=I/D, so R is scalar maximally mixed on target cone, and m_j=m_(j-1) pointwise for ANY prefix gates by normalized trace preservation of X_prefix. No variance cost at initial boundary.

Integrate conditional on all own mode data. At each j outside sigma-field contains that data, so inequalities imply E[m_j | data]=E[m_(j-1)|data], E[m_j²|data] <=(1+n^-B') E[m_(j-1)²|data]. No need disjoint fresh cones across j, since m_(j-1) is independent of chosen cone at that step; conditional comparison valid individually. Starting1, number events <= M polynomial, choose B' large relative B and degree to obtain E m_final²<=1+n^-B, E m_final=1. This proves M uniformly for every retained geometric sector and fixed mode indices including highly ill-conditioned modes (no eigenvalue floor necessary because positive normalized effect support bound). The proof does not require fixing the modal data from any other history, and cannot in general do so.

## 5. Aggregate light Choi trace center and two-history trace-factor baseline

For all retained modal histories h with scalar assigned weights w_h(g) from adaptive converse (sum of weights over all histories =1 pointwise), let ell_h(g) in [0,1] be any own-modal-data measurable selection, in particular corrected information light threshold. Denote v_h=w_h ell_h. Synthetic selected positive Choi matrix J_Lsyn is sum of normalized-mode Choi vector outer products, each with scalar v_h; its trace T_g=Σ v_h m_h. Scalar selected mass s_g=Σ v_h≤1. By M conditional own data,

    E Σ_h v_h |m_h-1|² <= n^-B E Σ_h v_h <= n^-B.

Pointwise weighted Cauchy gives |T_g-s_g|²<=Σ_h v_h |m_h-1|², so E|T_g-s_g|²<=n^-B. More generally

    E Σ_(h,f) v_h v_f |m_h m_f-1| <= O(n^-B/2)

by |m_h m_f-1| <= |m_h-1|m_f+|m_f-1|, weighted sums, E(Σ v |m-1|)²<=n^-B, E T_g²<=O(1), ordinary Cauchy; no joint modal conditioning or actual independent gates between histories. Thus any baseline coefficient previously expressed as product normalized history trace masses can replace these factors by one at negligible aggregate cost even with adaptive spatially overlapping time windows, provided the covariance proof reduces to such baseline. This sidesteps forced common bad-pattern trace variance by rejecting only log-radius clusters in the actual raw sector (o1 for fixed beta>1).

Matched actual/synthetic Stinespring label transfer then centers actual selected CP subchannel trace around s_g up to O(sqrt(Mp²)) in expectation, and the adaptive scalar CLT gives s_g in the correct averaged sense. This alone is not enough for the full light upper: controlling E Tr J_Lsyn² against s_*²/q requires suppression of traceless covariance and exact handling of two-history overlap clusters. We have not proved that bound.

## 6. Remaining precise two-history gap

When H and F have isolated adaptive windows individually, their union can contain windows whose time and padded-space regions overlap across histories. A local paired covariance update L_A R_B† is not bistochastic and has scalar/traceless transition defect as §1. Conditioning all modal gates of BOTH histories can remove fresh single-history cones; M was intentionally only conditional own data. To close actual light purity need a two-history covariance transfer estimate in a lattice with sparse conditioned space-time holes, or cluster-by-cluster expansion with a uniform q^-1 baseline and summable excess against scalar light cap. Global temporal-gap proof does not directly apply when np L≫1. No assertion that local trace-mass concentration proves that spectral covariance estimate, no new sharp upper or historical priority. This note and diagnostics independent of frozen archive.
