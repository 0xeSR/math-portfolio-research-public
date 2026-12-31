# K063: complete zero-volume classification of equal-disk contact trees of radius at most two

Following K063_radius_two_realizability.md, write T_d(p_1,...,p_d) for a center with d neighbors, the ith carrying p_i leaf children. An exact tangency tree has unit edges and every nonedge distance strictly greater than one. Its normalized angular volume is positive exactly when a strict realization exists. The following characterizes its zero volume completely, without deciding arithmetic rationality for positive volumes.

**Theorem.** For d=0 the isolated vertex is feasible. For d=1,2 feasibility is equivalent to p_i<=4 for all i. For d=3 feasibility is equivalent to p_i<=4 and not all p_i=4. For d=4 feasibility is equivalent to p_i<=4, at most one p_i=4, and sum p_i<=11. For d=5 feasibility is equivalent to the degree-five classification already proved in K063_radius_two_realizability.md: p_i<=3 and if exactly four branches are marked, P<=10, if all five are marked, P<=11. For d>=6 no strict realization exists.

## Necessity

The star obstruction (cyclic angle budget) gives degree at most five at every vertex. For d=2,...,5 use the angular sector and cross-gap lemmas proved in the companion note. Let t=pi/3, P=sum p_i, r=#marked branches, E=d-r, q=#cyclic marked gaps containing at least one unmarked neighbor. For r>=2 those lemmas give P-q+2E<12. Thus d=3 with all p_i=4 and d=4 with all four marked and total >=12 are impossible. If d=4 with at most one p_i=4 and r<4, automatically P<=10. The d5 result is the companion theorem.

It remains to prove that d=4 excludes two branches of four children. For two such branches that are not cyclically adjacent, their two pairs of incident parent gaps together partition the central angle 6t. Each branch needs outgoing sector width >3t (three sibling gaps each >t), so its two incident central gaps must sum to >3t. This is impossible.

For two cyclically adjacent branches A,C of four children, denote their shared gap beta, and their outer gaps alpha and delta, with fourth gap g. All four gaps exceed t and alpha+beta+delta+g=6t. Let X be the extreme child of A toward C and Y the extreme child of C toward A. The outgoing directions satisfy gamma_X>3t-alpha, gamma_Y<delta-3t, by the angular sector of each branch and three sibling spacings. Since every central gap <3t, gamma_X>0 and gamma_Y<0. Set u=beta-gamma_X, v=beta+gamma_Y, h=(u+v)/2, z=(u-v)/2. Thus u,v>0, and
  2h < 2beta+alpha+delta-6t = beta-g < beta-t.
If beta<=2t then h<t/2, already impossible by the adjacent-child sector lemma. Otherwise beta lies in (2t,3t); put b=beta-2t. The local root-grandchild bound implies u,v>b. Thus h>b and |z|<h-b. The exact expression from that lemma is
  D^2=4[1-cos(h)cos(beta-h)+(cos(beta-h)-cos(h))cos(z)].
Under h<(beta-t)/2, one has h<beta-h<pi, and the coefficient of cos(z) is negative. Hence D^2 is bounded above by its value at |z|=h-b.

At the endpoint z=h-b, one has v=b and u=2h-b<t. This endpoint represents Y with outgoing direction gamma_Y=-2t, so Y lies at unit radius about O at angle beta-t from OA; meanwhile gamma_X=beta-u>beta-t, and gamma_X<2t follows because u>=b. Regard Y as a central neighbor for purposes of the three-edge local collision test of the companion note: its angle beta-t belongs to (t,2t) and gamma_X lies in (beta-t,2t). The test gives D^2<1. The other endpoint has the same value because the formula is even in z. Therefore the actual X,Y necessarily overlap. This proves the assertion without assuming any particular choice of cyclic order or remaining branch sizes.

## Sufficiency

For d=1 the tree is a star of at most five leaves, realized at equal outgoing gaps. For d=2 the maximal profile is (4,4); for d=3 it is (4,4,3). For d=4 with the necessary bounds the maximal sorted profiles are (4,3,3,1), (4,3,2,2), (3,3,3,2). Indeed with a 4 present, the other entries are at most 3 with total at most 7; increase to one of the first two profiles, while without a 4 increase to the third. Every allowable profile is dominated by one of these, and deleting leaves from a strict realization preserves strict separation.

Here are explicit witnesses in degrees; the central ray of the first parent is zero. Columns give central gaps and successive lists of outgoing directions relative to the corresponding parent ray.

| Profile in cyclic order | Gaps | Child direction lists |
| --- | --- | --- |
| (4,4) | 180,180 | (-91,-30,31,92); same |
| (4,4,3) | 134,113,113 | (-91,-30,31,92); same; (-61,0,61) |
| (4,3,1,3) | 106,63,63,128 | (-117,-54,9,72); (-66,-3,60); (0); (-60,3,66) |
| (4,3,2,2) | 105,92,65,98 | (-94,-29,36,101); (-42,23,88); (-30,35); (-30,35) |
| (3,3,3,2) | 100,100,80,80 | (-61,0,61); same; same; (-31,31) |

Every edge is unit by construction. For all nonedges the following exact rational lower bounds on squared distance hold, respectively: 1030377633245/10^12, 1023495378025/10^12, 1087461633605/10^12, 1139984789492/10^12, 1030377402938/10^12. In particular all exceed one.

The reproducible exact verification uses no floating-point arithmetic. RadiusTwoAllDegrees.py uses Machin's pi formula, alternating-series rational enclosures for arctan(1/5) and arctan(1/239), and degree-40 Taylor polynomials for sine and cosine with Lagrange remainder at most |x|^41/41!. Angles are reduced modulo 360; the argument interval from the pi bounds contributes an extra error at most its radius by the unit Lipschitz bounds for sine and cosine. Each vertex coordinate is enclosed in a rational interval, then rounded outwards to a denominator of 10^6. Interval subtraction and the exact minimum squared magnitude on an interval yield the listed rational lower bounds. RadiusTwoAllDegrees.lean independently checks all integer-box pair comparisons by kernel reduction. The analytical trigonometric enclosure argument is written here and in the source; the Lean certificate verifies the finite comparison step only. The d5 witnesses were already verified in the companion note. This completes the classification.

## Primitive zero-volume trees

A tree is primitive zero-volume if it has zero volume while every proper connected subtree has positive volume. The radius-at-most-two primitive obstructions are, up to isomorphism, the following eight types:
- the six-arm star S_6;
- S_{4,4} (two adjacent degree-five vertices);
- T_4(3,3,3,3);
- T_3(4,4,4);
- T_4(4,4,0,0);
- T_4(4,3,3,2);
- T_5(3,3,2,2,2);
- T_5(3,3,3,2,0).

The first three are in Shin (2020), sec. 5, see companion note. The last two were proved primitive in the companion note. The next three have zero volume by the present theorem. For T_3(4,4,4), every leaf deletion gives T_3(4,4,3); for T_4(4,4,0,0), a leaf deletion gives T_4(4,3,0,0) or T_3(4,4,0); for T_4(4,3,3,2), a leaf deletion gives T_4(3,3,3,2), T_4(4,3,2,2), or T_4(4,3,3,1). These are all positive by the theorem. Any proper subtree is contained in a one-leaf-deleted tree, so all three are primitive.

For completeness of the list: d>=6 or any p_i>=5 contains S_6. For d=3 the only other exclusion is T_3(4,4,4). For d=4 two or more p_i=4 contains T_4(4,4,0,0). If P>=12 with at most one 4, then all entries 3 or the profile dominates (4,3,3,2); the only sum-12 profile with a single 4 not dominating (4,3,3,2) would require the other three capped at 3 to sum to 8 without a 3,3,2 selection, impossible. For d=5 a p_i=4 contains S_{4,4}; r=4 and P>=11 dominates (3,3,3,2,0); r=5 and P>=12 dominates one of (3,3,3,2,1) or (3,3,2,2,2), containing the listed obstructions. Hence every excluded profile contains a listed tree.

**Scope:** exact full radius-two positive/zero classification, not an all-tree zero classification and not a complete answer to Kenyon–Winkler section 8 Q2. The five additional primitive types relative to Shin are a source-checked extension, not a claim of exhaustive novelty review. No publication action was taken.
