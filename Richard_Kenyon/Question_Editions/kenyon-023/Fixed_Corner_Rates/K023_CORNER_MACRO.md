# K023: improved fixed-corner tiling rate 0.7443

This complements K023_MACRO_IMPROVEMENT.md, whose slightly better rate (0.7438) leaves an interior rather than corner rectangle. The present construction retains the fixed-corner property in the original Kenyon §4 algorithm and achieves rate strictly smaller than 3/4.

**Theorem.** For every rectangle of aspect r∈[1,2] and any designated corner, there is a successive square-tiling algorithm in which each individual added square leaves at most

    λ = 7443/10000 = 0.7443

times the previous remaining area. After each full macro the untiled region is a rectangle containing the designated corner and having aspect≤10000/2557. Hence in this class the region's distance scale shrinks geometrically about the specified corner. No claim that this improved rate is optimal is made.

Let t=1−λ=2557/10000. For the near-square range r=1+s, 0≤s≤4t−1=57/2500, use the following exact affine macro on [0,7(1+s)]×[0,7], with designated corner the upper right. Set

    x0=0, x2=2−s, x3=3+2s, x5=5−6s, x6=6−24s, x7=7+7s,
    y0=0, y3=3+2s, y4=4+5s, y5=5+s, y6=6+18s, y7=7.

The listed x and y coordinates separately strictly increase throughout the interval (affine endpoint comparisons). The following table gives the eight squares in the order of removal:

| tile | x interval | y interval | equal side lengths |
|---|---|---|---|
| A | [x3,x7] | [0,y4] | 4+5s |
| B | [0,x3] | [0,y3] | 3+2s |
| E | [x2,x5] | [y4,7] | 3−5s |
| F | [x5,x7] | [y4,y6] | 2+13s |
| C | [0,x2] | [y3,y5] | 2−s |
| G | [0,x2] | [y5,7] | 2−s |
| D | [x2,x3] | [y3,y4] | 1+3s |
| H | [x5,x6] | [y6,7] | 1−18s |

The residual I=[x6,x7]×[y6,7] lies at the designated corner and has width 1+31s and height 1−18s. Exact partition is immediate by vertical slicing: on consecutive x intervals [0,x2], [x2,x3], [x3,x5], [x5,x6], [x6,x7], respectively the tiles from bottom to top are B/C/G, B/D/E, A/E, A/F/H, A/F/I. The widths and heights in the table are equal by substitution. The residual aspect is largest at the endpoint, equal to 4267/1474 <10000/2557.

Write S_i(s) for the listed sides and R_i(s)=49(1+s)−Σ_{j<i}S_j(s)² for the area before step i. For each i, the rate inequality 10,000S_i(s)²−2557R_i(s)>0 is an exact quadratic with integer coefficients:

| i | C_i | B_i | A_i |
|---:|---:|---:|---:|
| 1 | 34707 | 274707 | 250000 |
| 2 | 5619 | 96987 | 103925 |
| 3 | 28632 | −292329 | 324153 |
| 4 | 1645 | 450961 | 1828078 |
| 5 | 11873 | 23925 | 580211 |
| 6 | 22101 | 13697 | 582768 |
| 7 | 2329 | 103469 | 665325 |
| 8 | 4886 | −301189 | 3838338 |

Let D=57/2500. All eight triples have strictly positive Bernstein coefficients C_i, C_i+B_iD/2, C_i+B_iD+A_iD², as checked by exact integer arithmetic (the smallest margin is the final endpoint, still >14). Since u=s/D∈[0,1], each quadratic is the corresponding positive linear combination of (1−u)², 2u(1−u), u². All eight square placements therefore strictly decrease area by at least fraction t.

For r≥4t, maintain r≤1/t as in the previous macro proof. If r≥1+t, remove the full square from the side opposite the designated corner; fraction=1/r≥t and new aspect≤1/t. If 4t≤r<1+t, remove a row of two squares of side r/2 spanning the long side, from the opposite side of the designated corner; first-square removal fraction r/4≥t, second greater, residual aspect r/(1−r/2)≤1/t using (10000+2557)(5000+2557)≤10000². These ensure the same bound and a residual rectangle containing the chosen corner. For the near-square macro, rotate/reflect the construction to put its residual I at that same designated corner. The initial r≤2≤1/t is admitted. All macro endpoints maintain the invariant, and every placed square satisfies the rate.

The area after k individual squares is ≤λ^k times the original area. At each complete macro endpoint, because the residual aspect is bounded by 1/t, its longer side is at most sqrt(area/t). Inside a macro the remaining region is a subset of the preceding endpoint rectangle, and macros use at most eight squares; thus at every k the residual is contained in a neighbourhood of radius O(λ^(k/2)) about the original fixed corner. This precisely preserves the intended corner localization.

The proof uses a general multi-square macro (not one complete congruent strip). Hence it is consistent with the previous K023 restricted-class optimum 3/4. It improves that algorithm but leaves the true global optimum open between the universal lower bound 0.704402257… and this upper bound 0.7443 in the fixed-corner class.

Verification: exact integer coefficient checks and coordinate endpoint checks in CornerMacro.lean, plus independent rational geometry/rate checks in verify_K023_corner.py. The continuum inequalities are written applications of affine positivity and Bernstein coefficients, not a claim that all geometry is formalized in Lean.
