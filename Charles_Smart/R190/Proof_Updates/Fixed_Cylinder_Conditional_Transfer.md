# Fixed-period semiconvex peeling: functional CLT and nondegenerate variance

This is separate from R190_v3 and does not settle the ordinary infinite-volume cell fluctuation law or fixed-point uniform-ball fluctuations.

Let horizontal dimension n=d−1≥1 and fix period L>0. Use the fresh marked Poisson periodic lower-hull construction already used in R195. The mark cloud on one horizontal torus of volume L^n and positive vertical marks has a lowest mark Z_j of law Exp(L^n), independent of its uniform horizontal position and the remaining cloud after subtracting Z_j. This is elementary Poisson memorylessness in the vertical mark coordinate. Independent layers give iid Z_j, independent of the entire sequence of shifted clouds (including the zero-mark sites).

Let S_j be the centered periodic residual shape, centered by spatial mean. Because vertical shifts commute with the hull update, S_j depends only on S_{j−1} and the shifted cloud, not on Z_j. The one-step mean height increment is Z_j+R_j, where R_j depends only on the shifted cloud and S_{j−1}. It lies in [0,C_n L²]: all marks are ≥Z_j, so convexity implies the new graph is ≥old graph+Z_j; for the upper bound use all periodic copies of the minimum site and the residual oscillation bound nL²/8 plus the quadratic interpolation surplus nL²/8.

The first-to-second mark gap has Exp(L^n) law. If it exceeds nL²/4 (or any larger deterministic bound from the one-orbit estimate), the hull uses only the minimum orbit regardless of the old centered shape. The resulting centered profile depends solely on the minimum site's horizontal coordinate. Thus with a fixed positive probability r_L=e^{-c_nL^{n+2}} at every layer, the common mark coupling resets all shapes. In particular the shape chain is uniformly ergodic in total variation with rate (1−r_L)^j, admits a unique stationary law π_L, and any initial shape couples to it after an almost surely finite geometric time.

Let P be its transition kernel, r(s)=E(R_j|S_{j−1}=s), r̄=π_L r. The bounded solution of the Poisson equation χ−Pχ=r−r̄ is given by χ(s)=Σ_{j≥0}P^j(r−r̄)(s), a uniformly convergent series by the mixing bound. Define M_j=R_j−r(S_{j−1})+χ(S_j)−Pχ(S_{j−1}). This is a bounded martingale difference in the shape/shifted-mark filtration, and

  R_j−r̄ = M_j + χ(S_{j−1})−χ(S_j).

The stationary ergodic theorem for the uniformly mixing shape chain gives convergence of the conditional quadratic-variation averages to τ_L²=π_L E(M_j²|S_{j−1}). Bounded increments and the martingale functional CLT yield convergence to Brownian motion with variance rate τ_L². The same holds from deterministic initial shapes by coupling at the common reset; the finitely many initial reward differences vanish after √j normalization.

The independent minimum marks add an independent Brownian term with variance rate Var Z_j=L^{-2n}. Hence with v_L=L^{-n}+r̄ and σ_L²=L^{-2n}+τ_L²>0,

  (h_{⌊jt⌋}(0)−v_L jt)/√j  ⇒  σ_L B(t)

on each bounded time interval. Evaluation at 0 rather than spatial mean costs a bounded residual oscillation at fixed L. The inverse depth process D_L(r)=max{j:h_j(0)<r} satisfies the inverse functional CLT

  (D_L(Rt)−Rt/v_L)/√R  ⇒  (σ_L/v_L^{3/2}) B(t)

(the sign of Brownian motion is immaterial); monotone inversion of the first CLT gives this since v_L>0 and the limit is continuous.

This is an exact fixed-period theorem, conditional only on the periodic fresh-mark lower-hull/regeneration interface already proved in R195 and standard martingale/inverse functional CLTs. The lower variance bound degenerates as L grows, and the available reset-based mixing bound grows as e^{c_nL^{n+2}}. Calder–Smart's localization to ordinary cell depth at height R requires L≥CR; consequently this proof does not justify interchanging L→∞ and R→∞ or a bulk fluctuation law for the uniform ball. No new Lean verification is claimed.
