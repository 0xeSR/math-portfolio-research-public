# Exact first nonzero high-monitoring temporal-root correction: finite k=2 enumeration and positive cubic coefficient

Written December 24, 2026. Extends the independently audited native high-monitoring von Neumann renewal theorem /agent_notes/quantum_dec24_native_high_monitoring_renewal_analytic_exponent_326.md. Same ordinary spatial 1D alternating nearest-neighbor Haar U(d²), independent rank-one site monitors probability p, complete actual Born outcomes/gates/masks, initial maximally mixed, fixed finite d≥2, q=1−p sufficiently small, natural logarithms. Temporal rate r_d(q) with thermodynamic L→∞ before T→∞ is already proved analytic after dividing by q. Let λ=d/(d+1).

This note proves the exact expansion
r_d(q)=2λ q [1+C_d q²+O_d(q³)],
C_d = ((d−1)/d)² − 1/2 + ξ_d/(4λ²) >0.
Here ξ_d is the explicit finite Haar integral below, involving only a two-rail diamond component; no numerical approximation is needed to prove its strict positive contribution. Thus the first nonzero finite-q correction is cubic and strictly increases the entropy temporal root above 2λ q in a sufficiently small positive neighborhood. No claim at the phase threshold or low monitoring. The coefficient is for von Neumann (and hence all α≥1 by the independently audited exact freezing theorem); we do not yet claim its sign for every α<1.

## 1. Exact renewal expansion and all possible k=2 width vectors

Use all notation from the audited barrier renewal. The normalized irreducible slab generating series is
𝒜(w,q)=Σ_C α_C q^{k(C)}(1−q)^{f(C)} w^{n(C)},
with n gate layers, n+k counted open random edges including outgoing halfedge and excluding incoming boundary wire, f distinct measured incident wires, scalar rank-two potential multiplier α_C. At q=0 only n=1,k=0 survives with coefficient 2λw. The k=1 term was previously enumerated: exactly n=4 width sequence including boundary widths (w_0,…,w_4)=(1,1,2,1,1), 32 rooted dangling source/sink shapes, each multiplier λ^4. Analytic convergence permits termwise coefficients through order2.

For k=2, all w_i≥1, w_0=w_n=1; clean endpoint rows enforce w_1=w_(n−1)=1 if n>1. No run of three consecutive unit widths is allowed, since its middle index is an internal barrier. The two excess units are either concentrated at one width3 or split between two width2 cuts. In the first case, the unique nonunit cut must be index2 and n−2, forcing n=4, widths (w_0,…,w_4)=(1,1,3,1,1). In the second case, the first nonunit cut must be index2, the last index n−2; their separation is 1,2 or3 (otherwise a run of at least three intervening ones). Thus n=5,6,7 respectively, with width vectors (excluding w0) (1,2,2,1,1), (1,2,1,2,1,1), or (1,2,1,1,2,1,1). These are the complete possibilities.

Fix the prescribed outgoing wire of the slab. Each strictly directed backbone through all n layers has two choices for the incoming wire at every gate going backward, including the input halfedge at the first gate. Thus 2^n rooted directed backbone choices, with physical wire identities distinguished. Between any two adjacent matching rows on the infinite line, the possible bipartite gate graph is an alternating doubly infinite path: each gate in either row has two neighbors in the other, and same-row adjacent gates share exactly one opposite-row neighbor. There are no parallel edges.

## 2. Complete shape count; independent finite enumeration

k=1, n=4: for each of 16 backbones there are two possible extra edges, the extra outgoing of row2 backbone gate into a dangling row3 sink, or extra incoming of row3 backbone gate from a dangling row2 source. These were previously counted; we now need f. A dangling sink at row3 can have one additional possible but closed wire to the row4 backbone gate exactly when that row4 choice is the common neighbor of the two row3 gates (one of its two possible backward/forward choices given the row3 backbone). Otherwise no such closed edge. There are no other possible internal closed wires among the path/dangling vertices: all consecutive backbone gates already share their unique wire, and at the extra interface the two connected edges are the only ones between present vertices. For a dangling source the analogous possible closed wire is to row1 backbone gate, again exactly half of backbone choices. Count formula: with v=5 gates, e=4 internal open edges and B=e or e+1 potential internal wires between present adjacent-row gates, the total measured incidence distinct-wire count is f=4v−2e−2−(B−e)=4v−e−B−2 (subtract two open boundary halfedges and one duplicate for every internal closed edge). Thus f=10 for 16 shapes, f=9 for 16. Their total f is 304.

k=2, n=4, unique width3 at row2→row3: any simple path from incoming to outgoing must either be strictly directed or have one upward step during backward traversal, using two extra edges (its internal length n−1+2). In the directed case all extras lie at the width3 interface. There is one backbone edge there; the connected extra edges in the alternating bipartite line must extend its interval by two steps to the left, two to the right, or one each. These are exactly three trees per each of 16 backbones, 48 shapes. Their backbone is unique because the entering row2 gate is fixed by the width1 cut below and the exiting row3 gate by width1 cut above; their common edge is unique. In the nondirected case all internal open edges belong to the simple path, since it already uses the two extras; the path time sequence from incoming to outgoing is 1→2→3→2→3→4, because only the middle interface has three open edges. The three-edge segment in the alternating interface line is a straight nonbacktracking length-three path. Count from the prescribed outgoing wire: choose the row4 incoming port (two possible row3 vertices); choose left or right along interface line for the length-three segment; choose the row2 incoming port leading to row1; choose the first input halfedge. Thus 2^4=16 distinct pure undirected-path shapes. The two counts exhaust n4 and their total is 64.

k=2, n=5, width2 at interfaces row2→3 and row3→4: a simple crossing path must be directed because one backward step would use two extra edges in one cut, requiring width≥3. Each of 32 backbones has exactly one extra edge per wide interface. If each extra is incident to some backbone vertex, there are two choices per interface, giving 4·32=128 backbone-plus-extra descriptions. The only duplicate descriptions are diamonds: the extra outgoing of row2 into the other row3 neighbor and the extra incoming of row4 from that SAME side row3 gate. This happens precisely if row2 and row4 backbone gates are at the same matching-pair position (same parity rows, same gate location), because they then share both common row3 neighbors, whereas distinct gate positions share at most one. There are 16 such backbones: row4 chosen from the two possible neighbors above row3 equals row2's matching-pair location in exactly one choice. For each such backbone exactly one extra-choice pair forms this diamond, and each resulting diamond counted twice, once for each of its two directed backbones. Thus eight physical diamonds, and 128−16=112 physical directed trees from directly incident extras.

The remaining connected possibilities must have one extra edge NOT incident to any backbone vertex but attached to the new off-backbone endpoint of the other extra. It can occur only via an off-backbone vertex in shared row3. Either first extra from main row2 to side row3 followed by second extra from that side row3 to a non-backbone row4, or the reverse time version with first extra from an off-backbone row2 into a side row3 which then feeds main row4. For either version, the side row3 gate has two possible next/prior neighbors, excluding the main backbone row4/row2 if present; one of those equals the excluded main gate exactly when row2 and row4 backbone positions coincide (same 16 of 32 choices). Thus 2·32−16=48 choices in each version, 96 additional directed trees, all with unique directed backbone. There are no other connected possibilities: if neither extra attached to backbone it would be disconnected, and if the second not directly attached or attached to the first's off-backbone endpoint it would likewise be disconnected; their only possible shared row is row3. Totals: 208 directed trees and 8 diamonds.

k=2, n=6 or7, separated width2 interfaces at positions 2 and n−2. The two extra open edges have endpoints in distinct layer sets (separation at least2), so cannot join each other away from the backbone. Each must attach directly to the unique directed backbone (nondirected would require width3). Two choices at each interface, yielding 4·2^6=256 trees and 4·2^7=512 trees. All shapes have unique directed backbone (there is no additional complete path; uniqueness also follows from acyclicity). This exhausts all k2 cases.

For independent reproducibility, the following small exact integer-set enumeration was executed in addition to the preceding combinatorial count. It retains every connected set of internal wires grown from the outgoing root, never assumes a directed path, and distinguishes cycles and nondirected shapes. Every final connected shape can be grown by adding an edge incident to a visited vertex, so the exploration is complete by induction on the connected edge count; no final shape is counted twice because states are sets keyed by the entire physical wire set. The factor two counts the input halfedge at the unique first gate.

```python
from collections import Counter

def gate(s,x): return (s,(x-(s%2))//2)
def ports(v):
    s,j=v
    return [2*j+s%2,2*j+s%2+1]
def endpoints(e):
    s,x=e
    return gate(s,x),gate(s+1,x)
def enum(n,widths):
    root=gate(n,0); target=tuple(widths[:-1]); m=sum(target)
    states={frozenset():frozenset([root])}
    for _ in range(m):
        nxt={}
        for edges,verts in states.items():
            counts=Counter(s for s,x in edges)
            for v in verts:
                s,j=v
                for cut in [s-1,s]:
                    if cut<1 or cut>=n or counts[cut]>=target[cut-1]:
                        continue
                    for x in ports(v):
                        e=(cut,x)
                        if e in edges: continue
                        vs=endpoints(e)
                        if v not in vs: continue
                        ee=edges|{e}
                        if ee not in nxt: nxt[ee]=verts|set(vs)
        states=nxt
    c=Counter()
    for edges,verts in states.items():
        rows=Counter(s for s,j in verts)
        if rows[1]!=1 or rows[n]!=1: continue
        B=sum(1 for v in verts for x in ports(v)
              if v[0]<n and gate(v[0]+1,x) in verts)
        f=4*len(verts)-len(edges)-B-2
        reachable={next(v for v in verts if v[0]==1)}
        for s in range(1,n):
            reachable|={endpoints(e)[1] for e in edges
                        if e[0]==s and endpoints(e)[0] in reachable}
        directed=root in reachable
        cycle=len(edges)-len(verts)+1
        c[(directed,cycle,f)]+=2
    return c
assert enum(4,[1,2,1,1]) == Counter({(True,0,10):16,(True,0,9):16})
assert enum(4,[1,3,1,1]) == Counter({
    (True,0,12):12,(True,0,11):24,(True,0,10):12,
    (False,0,12):4,(False,0,11):8,(False,0,10):4})
assert enum(5,[1,2,2,1,1]) == Counter({
    (True,0,14):56,(True,0,13):80,(True,0,12):72,(True,1,10):8})
assert enum(6,[1,2,1,2,1,1]) == Counter({
    (True,0,16):64,(True,0,15):96,(True,0,14):96})
assert enum(7,[1,2,1,1,2,1,1]) == Counter({
    (True,0,17):256,(True,0,18):128,(True,0,16):128})
```

Measured incidence f for k2 is not needed in order-q² coefficient, but the enumeration provides it as an additional independent geometry check.

## 3. Exact multipliers of directed trees and the nonmonotone detour

Any directed-tree shape above has unique directed backbone of n gates. Deleting its backbone edges leaves side subtrees attaching to backbone by exactly one edge apiece (otherwise a cycle would exist in the connected tree). They carry no bottom EPR input or top output other than their attachment, since the entire slab has only single input/output halfedges on the backbone. In the fixed-mask source gauge all other missing inputs are pure resets, all measured outputs give specified bras. Hence a side subtree with attachment oriented side→backbone is an efficient scalar-input to pure d-level-output instrument, producing unnormalized pure output kets u_y with ∫||u_y||² μ(dy)=1. A subtree with attachment oriented backbone→side is an efficient d-level-input to scalar-output row instrument, with rows v_y† and ∫ v_y v_y† μ(dy)=I_d, hence ∫||v_y||²=d. Trace preservation follows by summing the complete causal instrument over its own measured outcomes and independent Haar controls; any earlier pure preparations stay within that subtree. Even if some side vertices are earlier/later than the attachment, the unnormalized tensor contraction still describes precisely that causal boundary instrument, and all row/ket norms are integrated with their actual weights.

Distinct subtrees and backbone gates have separate Haar variables and measured source labels after gauge. At a chosen backbone gate, absorb the unit direction of any side-input ket into the fresh Haar on its input port (deterministic right rotation for fixed side data), and of any side-output row into its output port (deterministic left rotation). An absent source gives known unit reset; an absent subtree sink gives ordinary d rank-one measured output bras. The source norm-squared integrates to1, and each complete output row norm-squared integrates to d. The remaining Haar expectation for a fixed output bra and rank-two input support is g/(d+1) by the exact rectangular Haar law. Thus every backbone gate has the same multiplier λ, even if both side branches attach to the same gate. Nonnegative homogeneous g allows Fubini and treats the complete actual Born weighting of the tensor contraction, not forced postselection. Therefore α_C=λ^n for all directed trees counted above.

For the 16 nonmonotone n4 paths, traverse from incoming to outgoing along levels 1→2→3→2→3→4. The first layer1 gate, first row2 gate A, second row3 gate B and final row4 gate are ordinary clean gates (one active input and one active output, other input reset/other output measured). The intermediate first row3 gate C has TWO open inputs and both outputs measured, so supplies a random row of Haar U(d²) contracted with both incoming wires. The intermediate second row2 gate D has both inputs pure reset and TWO open outputs, giving one normalized Haar random bipartite d×d ket. The effective Kraus contraction along the undirected path is a product of independent d×d matrices: the four clean truncations, the reshaping of C's random row as d×d, and the reshaping of D's Haar ket as d×d (possible matrix transposes/conjugations preserve the corresponding Haar-vector laws). This is just a pure tensor contraction along a chain; no claim of reversed physical time evolution. C's d² complete measured labels are summed, and D's ket is unnormalized of norm one. Fixed mask gauge ensures all other measured/reset labels outside the path have the normalized independent component law. Thus exact g integration can be performed in path matrix order (independent matrix variables; Fubini), even though physical time path has backward step.

For a Haar vector in C^(d²) reshaped as a d×d matrix R, the law is right/left-unitary invariant under rotations of either tensor coordinate, and ||R||≤||R||_HS=1. The rank-two radial identity therefore applies to its d×2 restriction F. Its g multiplier b_d=E det(F†F)/(F†F)_11, by the same dominated pure-input limit as in the rectangular Haar proof. Under a uniform complex unit vector in d² dimensions, the first two d-entry columns f_1,f_2 have independent uniform unit directions conditional on their squared norms (Gaussian normalization), and E||f_2||²=1/d. The mean squared projection of f_2 onto orthogonal complement of f_1 equals E||f_2||²·(d−1)/d=(d−1)/d². This is exactly det(F†F)/(F†F)_11. Hence b_d=(d−1)/d². The reshaped source ket multiplier is b_d; measured sink row multiplier summed over its d² labels is d² b_d. Their product is μ_d=d² b_d²=((d−1)/d)². The other four clean gates give λ⁴, so the nonmonotone n4 path multiplier is exactly λ⁴ μ_d.

## 4. Diamond scalar as a finite integral and strict bounds

In the eight n5 diamonds, the first and last layer gates are clean, each costs λ. The row2 split gate receives one active qudit and one pure reset, retains BOTH outputs, so it embeds the active state via a fresh Haar U(d²) isometry. The middle row3 gates on separate branches each receive one active qudit and one pure reset, with one measured output and one retained output. They are two independent local efficient instruments on dimension d, with d Kraus outcomes each, K_a^{(1)},K_b^{(2)}, and effects E_a^{(1)}=(K_a^{(1)})†K_a^{(1)}, E_b^{(2)} likewise. Their combined instrument on the two retained wires has product effects E_ab=E_a^{(1)}⊗E_b^{(2)}. Conditional on the middle Haar controls, the preceding split-gate Haar is independent fresh global U(d²) on the two-wire system, restricted to the prior rank-two input support. Apply the exact arbitrary-efficiency global Haar effect formula from the audited note. It gives the scalar
ξ_d = E_{middle Haar} [ (d²−Σ_{a,b} E_u (u† E_ab² u)/(u† E_ab u))/(d²−1) ],
where u is a uniform unit vector in C^(d²). Nonzero effects have positive denominator almost surely; rank zero effects omitted. This scalar in [0,1] is exact and independent of the prior input pair. The row4 merge gate is another independent Haar U(d²), with TWO active inputs but arbitrary rank-two Schmidt support and one measured output. The rectangular-Haar proof applies on that arbitrary 2D support, not only product input, so it contributes λ. With the two endpoint clean gates, the exact whole-diamond multiplier is λ³ ξ_d. No multi-rail posterior simplification or replacement by global circuit has been assumed; only the split is the actual single two-qudit Haar gate.

We prove C_d>0 by explicit lower bounds on this finite integral, no numerical quadrature. Since u†E²u/u†E u ≤||E||, and product effects' operator norms multiply, independence of the two middle instrument Haar gates gives
ξ_d ≥ [d²−(E_{one middle Haar} Σ_a ||E_a||)^2]/(d²−1).
For d=2, each E_a has the 2×2 Haar U(4) compression Jacobi eigenvalue law already audited, unordered density 6(x−y)^2 on [0,1]^2. Thus its expected largest eigenvalue is
E||E_a||=12∫_0^1 dx∫_0^x dy x(x−y)^2=4/5.
There are two outcomes, hence ξ_2 ≥ [4−(8/5)^2]/3=12/25, strictly larger than λ²=4/9.

For d=3, use ||E_a||≤sqrt(Tr E_a²), Jensen. E_a is compression of a rank-d Haar projector in ambient D=d² to d orthonormal fixed input columns. The standard two-copy Haar projector moment (solved from the two trace equations) gives
E P_ii²=d(d+1)/(D(D+1)),
E |P_ij|²=d(D−d)/(D(D²−1)) for i≠j.
Therefore E Tr E_a² = d·d(d+1)/(D(D+1)) + d(d−1)·d(D−d)/(D(D²−1)).
At d=3,D=9 this equals 11/20. The norm-sum bound gives ξ_3≥[9−9·(11/20)]/8=81/160. For d≥4 the trivial ξ_d≥0 suffices for strict sign. These are rigorous lower bounds (not claimed optimal evaluation of ξ_d).

## 5. Assemble exact Taylor coefficient

Expand the normalized shape series through q². k=0 yields 2λw(1−q)^2. k=1 gives at order q coefficient 32 λ⁴ w⁴ and at order q² coefficient −304 λ⁴ w⁴ because its f sum was 304. k=2 contributes using the complete shape counts and scalar values above; their (1−q)^f affects only higher terms. Consequently
𝒜(w,q)=2λw+q[−4λw+32λ⁴w⁴]+q² A_2(w)+O(q³),
A_2(w)=2λw−304λ⁴w⁴+(48+16μ_d)λ⁴w⁴
                  +(208λ⁵+8λ³ξ_d)w⁵+256λ⁶w⁶+512λ⁷w⁷.
All error terms follow from the already proved holomorphic normalization near (w,q)=(w0,0), not formal asymptotics without convergence. At w0=1/(2λ), A_1(w0)=0 and
A_2(w0) = 1−19+3+μ_d+13/2+ξ_d/(4λ²)+4+4
         = μ_d−1/2+ξ_d/(4λ²)=C_d.
From the simple implicit root 𝒜(w_d(q),q)=1, w_d'(0)=0 already proved, and the second-order coefficient of w is −A_2(w0)/(2λ)=−w0 C_d. Hence w_d(q)=w0[1−C_d q²+O(q³)] and
r_d(q)=q/w_d(q)=2λq[1+C_d q²+O(q³)].

Strict sign:
d=2: μ=1/4, λ=2/3, ξ≥12/25 gives C_2≥−1/4+(12/25)/(16/9)=1/50>0.
d=3: μ=4/9, λ=3/4, ξ≥81/160 gives C_3≥−1/18+(81/160)/(9/4)=61/360>0.
d≥4: μ≥9/16 and ξ≥0 gives C_d≥1/16>0.
Thus exact absence of q² plus a strictly positive q³ correction in every finite d. The first genuine contribution from a two-rail diamond is represented by ξ_d; the nonmonotone detour also contributes explicitly. No uncontrolled numerical integral estimate is used.

## 6. Scope and verification

The finite combinatorial enumeration above independently corroborates the closed counting argument; all counts distinguish physical wires and fixed incoming halfedge choices. The analytic Taylor extraction uses the independently audited exact barrier renewal theorem. The complete Haar-effect formula and rectangular rank-two scalar were likewise independently audited. This extension provides the exact finite integral expression and rigorous sign of the first nonzero temporal-root correction; external historical priority not established. Earlier native/global monitored-circuit and random matrix literature credited in the preceding proofs remains applicable. This is not an exact measurement threshold, nor a low-monitoring lifetime result. No claim of all-order power-series coefficient formulas beyond the stated term, or strict positivity for Rényi orders below one without separate proof.
