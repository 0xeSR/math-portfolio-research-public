# K063: complete realizability for radius-two trees with a degree-five center, and two primitive zero volumes

**Theorem.** Let T(p₁,…,p₅) be the equal-disk contact tree consisting of a center O, its five neighbors A_i, and p_i leaf children of A_i (p_i arbitrary nonnegative integers). Let r=#indices with p_i>0 and P=Σp_i. Then its fixed-labeled polymer volume is positive **if and only if**

* 0≤p_i≤3 for every i;
* if r=5 then P≤11;
* if r=4 then P≤10.

There is no additional restriction when r≤3. Hence all excluded profiles have exactly zero volume (a rational multiple of the total angular unit), with no numerical approximation. In particular T(3,3,2,2,2) (18 vertices) and T(3,3,3,2,0) (17 vertices) are **primitive zero-volume trees**: their volumes are zero but every proper subtree has strictly positive volume. This is a classification for degree-five center/radius-two trees, not a solution of the positive-volume rationality conjecture for arbitrary trees in Kenyon–Winkler §8 Q2.

Prior work: Shin (2020), *On the Space of Planar Branched Polymers with Fixed Tangency Graph*, §5, https://math.mit.edu/research/undergraduate/urop-plus/documents/2020/Shin.pdf, proves primitive zero volumes for the six-arm star, the two adjacent degree-five centers S_{4,4}, and the complete height-two degree-four quasi-regular tree. It uses angular span inequalities for the latter. The new result below extends that method to mixed branch profiles, classifies all degree-five-centered depth-two trees, and gives explicit minimal obstructions that do not contain any of the above three trees. No claim of absolute literature priority is made beyond comparison with the cited results.

## 1. Angular sector lemma

Scale equal contact distance to one. Put t=π/3. Order the neighbors A_i cyclically around O=0; every successive radial gap g_i exceeds t, because they are nonadjacent in the tree and the distance between two unit radial points is 2sin(g_i/2). Their gaps sum 6t. The center may initially have d≤5 neighbors, and we will prove a general necessary inequality for d=2,…,5.

If a leaf X of A_i makes outgoing angle γ relative to OA_i, the O–X local constraint gives |γ|<2t. Its constraint with any central neighbor at relative angle β∈[t,π] imposes γ<β, and a neighbor at relative angle β∈[π,5t] imposes γ>β−6t. Indeed |1+e^{iγ}−e^{iβ}|<1 is equivalent to γ lying strictly between β and π in the first case, between −π and β−6t in the second, after restricting |γ|<2t; this follows by writing e^{iβ}−1=2sin(β/2)e^{i(β/2+π/2)}. Nearest neighbors give the strongest bounds. Thus

    −min(2t,g_{i−1}) < γ < min(2t,g_i).

The leaf polar angle about O differs from the parent ray by γ/2, with radial distance 2cos(γ/2)>1. In particular all child rays of A_i lie strictly within the half-gap sector between the midpoints of its neighboring radial gaps. For p_i children their ordered outgoing angles have every consecutive spacing >t, so their polar angular span is > (p_i−1)t/2 when p_i≥2 (zero for p_i=1).

For two successive marked parent rays (each with at least one child) separated by l≥1 unmarked neighbors, their closest grandchild polar rays have separation across that route > l t. Indeed they must cross half the first and last gaps and all l−1 interior gaps, each original gap>t.

For adjacent marked parents, their closest grandchild polar rays have separation **>t/2**. Here is a direct geometric proof, including all orientations. Write their parent gap β>t, and X,Y for the children with nearest polar angles across the gap. Let γ_X,γ_Y be their outgoing angles relative to the first and second parent ray. Their positive polar gap across the route is h=β+(γ_Y−γ_X)/2. If γ_X≤0, the sector bound γ_Y>−β implies h>β/2>t/2; if γ_Y≥0, the same conclusion follows from γ_X<β. So any hypothetical h≤t/2 has γ_X>0 and γ_Y<0. Set u=β−γ_X>0, v=β+γ_Y>0, so h=(u+v)/2. Let z=(u−v)/2, |z|<h. Direct subtraction of complex coordinates, as in the K063 six-vertex quadrature, gives

    |X−Y|² = 4[1−cos h cos(β−h)+(cos(β−h)−cos h)cos z].

Since β≥t and h≤t/2, β−h≥h. Also β−h=(γ_X−γ_Y)/2<2t<π. Hence the coefficient cos(β−h)−cos h is nonpositive, and the expression is maximal over |z|≤h at |z|=h. There its value is 4sin²h≤4sin²(t/2)=1, contradicting the strict nonedge separation |X−Y|>1. This proves the claimed cross-gap bound.

## 2. Exact forbidden profiles

Suppose r≥2 of the d central parents are marked, i.e. have at least one child, and E=d−r are unmarked. Among the r cyclic intervals between successive marked parents let q be the number containing at least one unmarked parent; these intervals contain all E unmarked parents, so q≤min(r,E). The remaining r−q intervals join adjacent marked parents.

Add the intrabranch angular spans and intervening gaps around the full circle. Since the sectors are disjoint, these amounts sum to 6t. The preceding lower bounds give a strict inequality

    (P−r)t/2 + (r−q)t/2 + E t < 6t,

or equivalently

    P − q + 2E < 12.                                       (1)

For d=5,r=5 one has q=E=0, hence P≤11. For d=5,r=4 one has q=E=1, hence P≤10. For r≤3 there is no further obstruction from (1) once each p_i≤3 and the cyclic order can be chosen.

At a degree-five center every adjacent pair of radial gaps sums to <3t (because the other three gaps strictly exceed t). The allowed outgoing angular interval for any A_i has length at most g_{i−1}+g_i<3t. Four child rays would need three spacings each >t, impossible. Thus p_i≤3 is necessary (consistent with the known S_{4,4} obstruction).

These arguments use strict inequalities, as appropriate for exact tangency tree. Configurations with additional nonedge contacts are boundary sets of angular measure zero, so absence of a strict configuration proves exactly zero angular volume. In particular the two profiles in the theorem are forbidden by (1).

## 3. Constructive sufficiency and primitive examples

It suffices to give positive embeddings for the coordinatewise maximal allowed child profiles (up to permutation) and for one degree-four deletion case. All other allowed profiles follow by deleting outer child leaves from a larger feasible tree, preserving strict separation.

Use degrees as angle units for the following explicit configurations. At a parent with k=1 child, choose outgoing angle 0 relative to the parent radial ray; for k=2 choose −30°,30°; for k=3 choose −60°,0°,60°. Parent gap list is in cyclic order, with the final gap the return gap; first parent angle may be zero. The following table gives the profiles in the chosen cyclic order and their central gaps:

| Child profile | Central ray gaps (degrees) |
|---|---|
| (3,2,2,2,2) | (80, 200/3, 200/3, 200/3, 80) |
| (3,2,3,2,1) | (78,78,78,62,64) |
| (3,1,3,1,3) | (66,66,66,66,96) |
| (3,2,3,2,0) | (79,79,79,123/2,123/2) |
| (3,1,3,3,0) | (68,68,100,62,62) |
| (3,3,0,3,0) | (100,65,65,65,65) |
| (3,3,3,2) (degree-four center) | (100,100,80,80) |

Each gap list sums to 360 and all gaps exceed 60. At the displayed baseline angles, child siblings of a branch of order 2 or 3 make some extra tangencies at angle spacing exactly 60. Every *other* nonedge already has a strictly positive separation margin, as certified next.

The child radii about O are 2 for the 1-child branch, 2cos15°>19/10 for the 2-child branch, and at least √3>17/10 (and precisely √3 or 2) for the 3-child branch. Every child avoids O strictly and avoids every central parent other than its own by the angular sector condition: the maximum absolute outgoing angle is at most 60°, while all central gaps exceed 60°. For nonadjacent child branches, every circular route between their sectors contains an intervening parent; their angular separation exceeds 60°, so with radii>1 they are strictly separated. For adjacent marked branches, the angular separation of any two child rays is at least the parent gap minus the sum of their extreme polar deflections (0,15°,30° for profiles 1,2,3). All such actual direct angular gaps lie below 180° by inspection of the table (parent gap≤100°, deflections total≤60°). The following conservative estimates apply simultaneously to every adjacent pair occurring in the table:

* (3,3): gap between child rays at least 36°>35°, both radii ≥√3.
* (2,2): gap at least 110/3°>35°, both radii ≥√3.
* (3,2): gap at least 33°, radii >17/10 and >19/10.
* (3,1): gap at least 34°>33°, radii >17/10 and 2.
* (2,1): gap at least 47°>33°, radii >19/10 and 2.

For angular separation θ and radii R,S the squared distance is (R−S)²+4RS sin²(θ/2). In the first two cases use sin(35°/2)>3/10 to get 4·3·(3/10)²>1. In the third use sin(33°/2)>7/25 to get 4·(17/10)·(19/10)·(7/25)²>1. In the fourth and fifth the product of the respective radius lower bounds is strictly larger than in the third, so the same result follows. The sine bounds and 2cos15°>19/10 follow, for example, from sin x≥x−x³/6, cos x≥1−x²/2 and 3.14<π<22/7; the exact rational comparisons are checked in RadiusTwoCertificates.lean. Thus all cross-branch distances exceed one strictly.

Now slightly increase the absolute values of the nonzero outgoing child angles by a common ε>0: in a 2-child branch use ±(30°+ε); in a 3-child branch use −(60°+ε),0,60°+ε. Each within-branch consecutive angle spacing is strictly >60°, so all child siblings are strictly separated. Previously strict nonedge margins remain strict for all sufficiently small ε by continuity and finiteness. We have a strict realization for each table row and hence a positive-volume open set in its full tree-angle space.

For d=5 and r≤3, any possible profile under p_i≤3 is dominated (after permuting branches) by (3,3,3,0,0). For r=4 and P≤10, increase children within the allowed cap until P=10; up to permutation the only maximal profiles are (3,3,2,2,0),(3,3,3,1,0). For r=5 and P≤11 the maximal profiles with P=11 are (3,2,2,2,2),(3,3,2,2,1),(3,3,3,1,1). All these appear in the table, proving sufficiency.

For the first forbidden profile (3,3,2,2,2), deleting a leaf changes it to (3,2,2,2,2) or (3,3,2,2,1), both positive. For the second (3,3,3,2,0), deleting an outer leaf yields (3,3,2,2,0) or (3,3,3,1,0); deleting the unmarked central leaf yields the degree-four table case (3,3,3,2). All are positive. Every proper subtree is contained in some one-leaf-deleted tree (a connected subtree containing every original leaf is the whole tree), and deleting further vertices preserves a strict realization. Thus both are primitive zero-volume trees. QED.

**Verification scope.** The geometric sector and angular-packing proof is written. The explicit rational gap sums, sine/cosine lower-bound arithmetic, strict squared-distance products and profile-maximality enumeration are checked by the fresh standalone core Lean file, with independent Python arithmetic and geometric diagnostics. The exact proof uses the rational comparisons and continuity, not numerical coordinates. No assertion is made of rationality for the remaining positive-volume configurations.
