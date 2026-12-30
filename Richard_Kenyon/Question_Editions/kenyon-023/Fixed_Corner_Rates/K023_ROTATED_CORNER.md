# K023: best currently certified fixed-corner rate 929/1250 = 0.7432

The earlier fixed-corner macro (K023_CORNER_MACRO.md) yields .7443, and the interior-residual macro .7438. A rotated version of the same 7×7 pattern, stopping after seven rather than eight square placements, improves the fixed-corner rate to **λ=929/1250=.7432**. This is the strongest certified upper bound of the present lane; optimality is unproved.

Set t=321/1250=1−λ. For r∈[1,4t], normalize the rectangle with its longer side vertical and designate its upper right corner. Write r=1/(1−v), 0≤v≤(4t−1)/(4t)=17/642, and dimensions 7(1−v)×7. Use

    x2=2+v, x3=3−2v, x5=5+6v, x7=7−7v,
    y3=3−2v, y4=4−5v, y5=5−v, y6=6−18v, y7=7.

These coordinates correspond to v=−s in K023_CORNER_MACRO, with the x6 separator removed so the last two pieces are left as a single residual rectangle. All x and y coordinates strictly increase throughout the interval (check affine endpoint differences).

| placement order | x interval | y interval | square side |
|---|---|---|---|
| A | [x3,x7] | [0,y4] | 4−5v |
| E | [x2,x5] | [y4,7] | 3+5v |
| B | [0,x3] | [0,y3] | 3−2v |
| C | [0,x2] | [y3,y5] | 2+v |
| G | [0,x2] | [y5,7] | 2+v |
| F | [x5,x7] | [y4,y6] | 2−13v |
| D | [x2,x3] | [y3,y4] | 1−3v |

The residual is [x5,x7]×[y6,7], width 2−13v, height 1+18v. The vertical-slice tile lists on [0,x2], [x2,x3], [x3,x5] and [x5,x7] respectively are B/C/G, B/D/E, A/E, A/F/residual. Thus this is an exact partition, and the residual touches the specified corner. Both residual lengths are positive; their aspect is at most two throughout (indeed 2−13v≥1+18v since v≤17/642<1/31, and their ratio decreases from 2). This is ≤1/t.

Let S_i=a_i+b_i v be the listed sides and R_i=49(1−v)−Σ_{j<i}S_j². The exact area margins Q_i=1250 S_i²−321 R_i have coefficients:

| i | constant C | linear B | quadratic A |
|---:|---:|---:|---:|
| 1 | 4271 | −34271 | 31250 |
| 2 | 657 | 40389 | 39275 |
| 3 | 3546 | −2481 | 21050 |
| 4 | 185 | 13667 | 18584 |
| 5 | 1469 | 14951 | 18905 |
| 6 | 2753 | −53765 | 229226 |
| 7 | 287 | −12957 | 83475 |

All three Bernstein coefficients C, C+B·17/(2·642), C+B·17/642+A·(17/642)² are strictly positive for every row (integer arithmetic; the smallest endpoint margin is still >2). This proves each individual square removes more than t times remaining area, as in the previous macro proof.

For r≥4t, use the already established ordinary row algorithm under invariant 1≤r≤1/t. If r≥1+t, remove the full square, fraction 1/r≥t, leaving aspect≤1/t. Otherwise remove two congruent squares spanning the long side (first fraction r/4≥t, second larger), leaving aspect r/(1−r/2)≤1/t since 1+t≤1/(t+1/2), i.e. (1250+321)(625+321)≤1250². These placements may be reflected to preserve the designated corner. When r<4t apply the seven-square macro vertically as above, rotating/reflection-normalizing the rectangle while preserving that corner. Every macro endpoint is a rectangle at that corner and has bounded aspect; every intermediate residue is contained in the preceding endpoint rectangle. This achieves λ at each individual tile and the desired exponentially shrinking corner neighbourhood, exactly as in K023_CORNER_MACRO.md. The new class permits arbitrary placement within each finite macro, broader than the previously proved congruent-row optimum 3/4.

The explicit upper bound 0.7432 combines with the universal two-square stepwise lower bound 0.704402257… from K023_STEPWISE_PACKING.md. The separate overall-prefactor formulation has the golden-ratio lower bound in the three-terminal route and different optimization considerations.

Verification: exact rational script and zero-axiom Lean finite polynomial/coordinate/threshold checks below. This is an improved construction, not a universal optimality proof.
