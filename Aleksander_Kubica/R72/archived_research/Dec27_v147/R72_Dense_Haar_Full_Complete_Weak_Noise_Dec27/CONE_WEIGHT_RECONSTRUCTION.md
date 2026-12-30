# Independent reconstruction of the primary cone-weight estimate (Go et al Lemma F.3)

2026-12-27. Supplement to main candidate full-diamond theorem. This reproduces the mathematical estimate credited to Go–Jeong–Oh–Lim, arXiv:2612.34989v1 Appendix F, using independent derivation of the key qubit bias inequality. Not claimed new; included for self-contained proof checking.

## 1. Qubit bias/dissipation constraint from Choi eigenvalue

For fixed qubit CPTP N with affine Bloch x→Bx+b_vec, let b=||b_vec||, u=||B||F²/3, normalized Choi J (Bell dimension2). Input marginal I/2, output σ=N(I/2) has eigenvalues (1±b)/2. If λ=largest eigenvalue of J and ψ corresponding normalized eigenvector, PSD J≥λ|ψ><ψ|. From input reduced inequality I/2≥λ ψ_R, obtain λ λ_max(ψ_R)≤1/2. From output σ≥λ ψ_B, obtain λ λ_min(ψ_B)≤λ_min(σ)=(1−b)/2 (minimum eigenvalue monotonicity under PSD order). Schmidt spectra of ψ_R,ψ_B equal, so add to get λ≤1−b/2. As c=1−b/2≥1/2, probability vector (c,1−c,0,0) majorizes any Choi eigenvalue vector with largest ≤c (first partial sum≤c, later ≤1); convex square sum gives Tr J²≤c²+(1−c)². Bell Pauli expansion shows
    Tr J²=(1+b²+||B||F²)/4.
Thus
    3u≤(1−b)(3−b).                                          (C1)
For nonunitary u<1. Replacement u=0 trivial; below assume 0<u<1. This derives the source's required bias constraint without its separate extremal lemma. Note b≤1 by positivity.

## 2. Exact positive Schrödinger support-profile update

Fix cone setup of main proof: first row central pair A plus m_0 neighboring pairs on each side; each successive row extends visited interval by one wire at each end and includes full gates on all visited row wires. Row k has k central gates (reachable from original A) and m_0 margin gates on each side. Let w_S be sum of expected squared normalized Pauli coefficients on support S of the Schrödinger-propagated operator, aggregated over ALL input Paulis Q with Q nonidentity on A, each input Q/2^m_c. Exact independent Haar pair second moments make covariance diagonal over traceless pair labels and axes uniform conditional pair support. Noise maps identity to I+b_vec·σ (birth total squared β=b²), and nonidentity to traceless B-column combination (no death to identity, TP), with averaged retention u on nonidentity axes. Dynamics of diagonal support weights positive: although a noise step may generate nondiagonal covariance, next Haar twirl on covered pairs removes it before computing outgoing diagonal. Each newly entered wire was previously idle; its fixed input labels summed independently over identity and three axes, giving factor4 when selected in subset profile. Within row, all active gate wires twirled; dormant labels remain uncoupled and diagonal from initial aggregation. Thus the exact support transfer below applies row by row.

Define subset profile F(J)=Σ_(S⊆J) w_S. For a Haar gate pair, followed by its two local noise channels, fix a subset J of output wires with j∈{0,1,2} outputs of this pair selected. Let J_0 replace these outputs by no inputs of pair, J_2 by both inputs; all other wires unchanged. Set g=1+b² and
    B_0=0, B_1=u/5, B_2=u(2g+3u)/5.
Then exact local profile update is
    F'(J)=(g^j−B_j)F(J_0)+B_j F(J_2).                       (C2)
Reason: if incoming pair support empty, identity remains through Haar; each selected site may stay identity or be born with total squared factor g; each unselected site must stay identity (factor1). If incoming pair support nonempty, Haar uniformly redistributes among 15 nonidentity labels. For j=0 no allowed active outputs; for j=1, exactly 3 of15 labels active only on selected site, noise factor u (and unselected identity no birth); for j=2, 6 of15 labels weight1 support yield ug (one active, other may birth), 9 of15 weight2 support yield u². Sum gives B_j; incoming nonempty contribution F(J_2)−F(J_0). Nonnegative coefficients g^j−B_j≥0 (g≥1,B2≤u≤1 by (C1) below). For multiple disjoint row gates compose these positive update rules independently.

Initial profile on all input wires:
    F_0(J)=4^|J|−4^|J\A|,
since exactly 4^|J| Pauli labels supported J, minus labels trivial on A. On later entering wires initial labels still independent and idle until arrival, so profile values on newly selected wires multiply by4 relative to already entered subset. This establishes all recurrences needed for induction.

## 3. Margin scalar sequence and strict contraction

By (C1), u≤1−b and
    2g+3u≤2+2b²+(1−b)(3−b)=5−4b+3b²≤5,
hence B2≤u<1. For z∈[1,4], put h_j(z)=g^j+(z²−1)B_j. Then h0=1 and direct expansion gives
    h2(z)−h1(z)²=(z²−1)(16−z²)u²/25≥0,
so h_j(z)≤h2(z)^(j/2). Define s_0=4 and s_(a+1)²=h2(s_a)=g²+(s_a²−1)B2. First s_1=g+3u≤4 by (C1); monotone recurrence with B2≥0 shows s_a decreasing, ≥1, limit
    s_*²=1+(g²−1)/(1−B2).
If b=0, s_*=1 and u s_*²<1. If b>0, B2≤u≤1−b gives s_*²≤1+2b+b³≤4, so s_*≤2. We also prove u s_*²<1. Since B2 increasing in u, the quantity
    D=(1−B2)−(1−b)(g²−B2)=1−(1−b)g²−b B2
is minimized at u_max=(1−b)(3−b)/3. Direct algebra at that value gives
    15D=b²(12b³+b²+2)>0.
Therefore (1−b) s_*²<1; with u≤1−b, desired strict contraction. Choose a finite margin m_0 large enough that s=s_(m_0)<5/2 and λ=u s²<1, possible by strict limiting inequalities. All parameters depend only fixed channel.

## 4. Inductive upper bound with a tagged central reach count

At row k≥1 let A_k be the 2k sites reachable from reset pair A after k matching rows (central k gates); A_0=A. On output wires of row k, give each wire factor f_i as follows: if its gate's distance a (number of gates) from nearer row end satisfies a<m_0, set f_i=s_(a+1); all central gate outputs have f_i=s. Each newly entered wire before its first gate has factor s0=4. Geometric check for alternating brickwork: each nonedge gate of next row has input wires from adjacent previous-row gates at positions a−1,a relative to one end (or closer-end distances at least a−1), each factor at most s_min(a,m_0); edge gate one new wire factor4 and other previous factor≤4. Thus if next gate's output assigned common factor s_(min(a,m_0)+1) for margin or s for center, its two input factors bounded by corresponding z=s_min(a,m_0). For central both inputs factors≤s. For center output assigned same s, use h2(s)≤s² (sequence decreasing); for margin output exactly sqrt h2(z). Hence for ordinary product profile factors, applying (C2) on gate with j selected outputs multiplies bound by at most h_j(z)≤product of assigned output factors on those j sites.

We show for subset J of all currently entered wires after row k:
    F_k(J) ≤ C u^k |J∩A_k| ∏_(i∈J) f_i,                    (C3)
with constant C=4^(4m_0+2) chosen at start (there are 4m_0+2 wires in first row). At row0 before first row, use factors≥1, C dominates 4^|J|; if J misses A profile zero, otherwise |J∩A|≥1. For later newly entered wires extend prior profile bound by factor4 per selected new wire as noted; these new wires not in A_(k−1) (except first row handled by initial condition).

Apply positive recurrence (C2) on all disjoint row gates to RHS prior bound. Count |J_input∩A_(k−1)| is sum of per-gate reachable-input counts; distribute linearly across gate contributions. A gate with reachable input must be central in new row by definition of causal cone. Its count vanishes in J_0 branch; in J_2 branch count≤2 with coefficient B_j and selected-input factors≤s². Relative to output assigned product s^j, its weighted tagged contribution at most
    2 B_j s²/s^j ≤ j u,
because j=0 zero; j=1 gives 2su/5≤u from s<5/2; j=2 gives2B2≤2u. All other gates bound by ordinary factor products as above. Summing over central gates gives u times total selected central output count |J∩A_k|. Multiply prior u^(k−1) C, establishing (C3). At first row the same tagged argument works: only A gate central, initial input factors may choose s on center (≥1) and margin as needed, C still dominates initial profile; input factors for margin bounded by z because choose all initially entered factors1 or specified ≤z, center≤s. Thus no special first-row growing constants beyond C.

At exit after ℓ rows all m_c=2ℓ+4m_0 wires selected, central count2ℓ, factor s on 2ℓ central sites, remaining 4m_0 factors≤4. Therefore total squared Pauli transfer
    Z_ℓ=F_ℓ(I) ≤ C u^ℓ (2ℓ) s^(2ℓ) 4^(4m_0)
       = [2·4^(8m_0+2)] ℓ (u s²)^ℓ.
This is exactly the primary cone-weight estimate used in main proof. All steps use ordinary second Haar moments, so exact unitary 2-design gates suffice. No dependence on reference in this transfer (reference already eliminated by deterministic F8 inequality). 

This supplement independently reconstructs source's mathematical estimate and replaces its CP bias lemma by a short Choi proof, but the cone technique/estimate itself is explicitly credited and not claimed novel. The new part of main theorem is prefix-based uniform complete upgrade and all-input channel reset telescope. AI-assisted research and writing.
