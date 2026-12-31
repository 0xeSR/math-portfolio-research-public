# K064 — exact pair-displacement law via one stretched pair and all radial moments

Source Kenyon–Winkler, *Branched Polymers*, arXiv:0709.2325v1 §4 Q3 p.16, asks exact asymptotic expected graph or Euclidean diameter. This result is an exact distributional strengthening of the prior cut-area moment recurrence, not a diameter exponent theorem. It uses their §2.4 arbitrary-edge-length volume invariance of complete-graph planar polymers.

Use equal disks of contact length1, normalized angular measure dtheta/(2pi) on each contact-tree edge. Total weight on n labeled vertices is (n−1)!. For n>=2 let R_n=|X_1−X_2| between two specified distinct labels. Let P_i,P_j be independent ordinary polymers rooted at their respective distinguished labels, so the root centers are at 0 and their global orientations independent uniform. Define open excluded set U_{i,j}=union_{a in P_i,b in P_j} B(X_a−X_b,1). For every r>=0,

    Pr(R_n > r) = (1/(n−1)) Σ_{i+j=n,i,j>=1}
                                Pr(r e_1 ∈ U_{i,j}).              (1)

Consequently for every bounded Borel function f >=0 with f(0)=0, f absolutely continuous and nonnegative derivative, including all powers q>0 on the bounded relevant range,

    E f(R_n) = 1/[2pi(n−1)] Σ_{i+j=n}
                          E ∫_{U_{i,j}} f'(|t|)/|t| d²t.         (2)

At t=0 use any integrand value (measure zero). The full radial moment statement is

    E R_n^q = q/[2pi(n−1)] Σ_{i+j=n} E ∫_{U_{i,j}} |t|^(q−2) d²t,
    q>0.                                                            (3)

## Proof: stretch only the marked pair

For r>1 set edge length of pair {1,2} in weighted K_n to r, leave every other edge length 1. KW §2.4 states total angular volume depends only on the graph, not its positive edge lengths (triangle inequality unnecessary). Thus total volume remains (n−1)!.

For each tree not containing edge {1,2}, all its embedded edge lengths are unchanged, and the only nonedge condition modified is require |X_1−X_2|>r. Hence total normalized contribution of such trees is (n−1)! Pr(R_n>r) in the original model: any original tree containing pair has R_n=1 and cannot satisfy r>1. Contacts on exact radius r among those nonedge paths have zero angular volume for r>1 since their path contains at least two angles and distance is a nonconstant analytic function.

For each tree containing the stretched edge, deleting that edge partitions its n labels into a distinguished side of size i containing label1, and a side j=n−i containing label2. There are binom(n−2,i−1) assignments. On each side all lengths are1; angular volumes are exactly ordinary polymer measure with total weights (i−1)! and (j−1)!. The removed edge supplies a freely normalized angle, whose displacement length r puts label2's root at r e_1 after common rotational averaging. Remaining intercomponent pairs must have distance>1. This is precisely absence of r e_1 in the open excluded set, since pair {1,2} itself is automatically separated at r>1. Cross-pair extra exact tangencies have zero angle volume: for any fixed pair other than both roots, its displacement is nontrivial function of at least one interior angle or relative uniform global orientation, so distance to re_1 cannot equal1 identically. This also follows by holding internal shapes fixed up to independent rotations; if exactly one endpoint is a root, the other has nonzero distance from its root. Thus the stretched-edge sector normalized volume divided by (n−1)! equals

    Σ_i binom(n−2,i−1)(i−1)!(j−1)!/(n−1)!
              × Pr(r e_1 not in U_{i,j})
      = (1/(n−1)) Σ_i Pr(r e_1 not in U_{i,j}).

The two sectors have total1. Taking complement proves (1) for r>1. At r=1 take r↓1: survival Pr(R_n>r) increases to Pr(R_n>1). The indicator r e_1∈open excluded set converges almost surely to the indicator e_1 in it. A possible boundary ambiguity from the root pair itself is harmless (r>=1 is outside its open disk), and from other cross pairs has probability zero by the same rotation argument. For 0<=r<1, original distance≥1 and root pair's unit exclusion disk contains r e_1, so both sides identically1. This proves all r. Layer-cake E f(R_n)=∫ f'(r)Pr(R_n>r) dr, independent rotational invariance of U, and polar-coordinate integration give (2),(3).

For q=2, exchangeability and S_n=n^−1 Σ_{u<v}|X_u−X_v|² imply E S_n=(n−1)E R_n²/2. Formula (3) exactly reproduces prior gyration identity E S_n=(1/(2pi))Σ E Area(U_{i,n−i}), now by elementary stretch argument rather than Gaussian forest-root expansion. Formula (1) is stronger: the whole two-point function is an average of independent-polymer exclusion probabilities rather than just its second moment.

## Small-size exact check

At n=2, i=j=1, U open unit disk: R_2=1 exact. At n=3, the only unlabeled tree is path, marked labels adjacent in 2/3 of labelings. Otherwise distance=2 sin(theta/2), theta uniform over [pi/3,5pi/3]. For 1<r<2 this gives F_3(r)=2/3+(1/3)*(4 arcsin(r/2)−2pi/3)/(4pi/3)=1/2+arcsin(r/2)/pi. On right side, the mixed size1,size2 exclusion disk union rooted at one end: root disk contains no r e1, second center uniformly on unit circle, and |r e1−e^{i theta}|<1 iff cos(theta)>r/2. Its probability arccos(r/2)/pi, so F=1−arccos(r/2)/pi=1/2+arcsin(r/2)/pi. At r>=2 survival zero, as expected.

## Consequence and limitation

This exact distribution law exposes a direct route to a true exponent via the scale of typical rooted excluded regions, but neither independence of constituent polymers nor total volume law determines their shape scale. It does NOT imply R_n or diameter has order sqrt(n), and no graph-distance law follows by the same length variation. Primary-author volume invariance is essential. Independent internal written review passed; outside specialist review remains pending; no global novelty guarantee or end-to-end Lean claim.
