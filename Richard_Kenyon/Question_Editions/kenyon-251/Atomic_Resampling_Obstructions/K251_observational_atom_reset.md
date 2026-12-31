# K251: any positive finite one-sided observational atom suffices for exponential mean forgetting

## Theorem

Let ν be any probability law of full support on (0,∞), with hidden iid X,Z and hextree observations
    Y_k=f_geom(X_(k−1),X_k,Z_k),
    cosh f_geom(x,b,z)=(cosh z+cosh x cosh b)/(sinh x sinh b).
Assume that for some finite integer m≥1 the conditional law of X_k given the finite **left** observation block W_k=(Y_(k−m+1),…,Y_k) has at least one atom with positive probability. Then the mean exponential conditional influence, omission-of-one estimate and almost-sure fixed-site exponential forgetting of K251 follow. The prior need not have any atom or AC component. In particular this covers any purely singular continuous law whose finite left observation posterior sometimes has an atom. The condition has not been shown to hold for every singular continuous law.

## Proof

By positive probability and a countable threshold union, there is p₀>0 such that for observations W in a measurable event E of positive probability the conditional law μ_W=Law(X_k|W) has atom mass at least p₀. There is a measurable choice a(W) of such an atom on E. For example enumerate rational quantile levels q∈(0,1); the conditional quantile function is jointly measurable, and each atom of mass≥p₀ appears at some rational q lying strictly within its CDF jump. The conditional mass at the resulting quantile is measurable as the limit of masses of shrinking intervals about the chosen measurable point. Select the first q whose atom mass is≥p₀, and define a arbitrarily off E. This also shows E itself can be chosen measurable.

Write u(x)=log coth(x/2) and Q=|u(X_k)−u(a(W))| on E. Its mass at zero conditional on W∈E is at least p₀. By monotone convergence there is a fixed δ>0 so small that
    P(W∈E,0<Q<δ) < (p₀/4) P(E),
and δ is a continuity point of the finite measure P(W∈E,Q∈·) (there are at most countably many excluded radii). This avoids the need for measurable choices of conditional interval endpoints.

Use the fresh observation event G_ε={Y_(k+2)<ε}. It is independent of W_k,X_k, and of Z_(k+1), because it depends only on X_(k+1),X_(k+2),Z_(k+2). Full support gives positive probability for every ε>0. The feasibility inequality Y>u(x)+u(b) forces X_(k+1)>u^−1(ε) on that event. Since f_geom(x,b,z) decreases in b and tends to u(x), conditionally on G_ε,
    0≤ Y_(k+1)−u(X_k)
      ≤ f_geom(X_k,u^−1(ε),Z_(k+1))−u(X_k) → 0
in probability by pointwise convergence and dominated convergence of deviation indicators (X_k,Z_(k+1) have original independent marginal law there). The joint distribution of W_k,X_k remains its original law under G_ε.

Define the entirely observed favorable event
    F_k={W_k∈E, Y_(k+2)<ε, |Y_(k+1)−u(a(W_k))|<δ}.
Because δ is a continuity point of the target distance distribution, the conditional-on-G_ε probability of its other conditions converges to P(W∈E,Q<δ). Likewise, on additionally X_k=a(W), the probability converges to P(W∈E,X_k=a(W)). Hence for sufficiently small fixed ε the favorable event has probability q>0 and
    P(X_k=a(W_k)|F_k)>1/2.
Indeed in the limit its numerator is at least p₀ P(E), and its denominator differs by at most (p₀/4)P(E) from this numerator.

Choose linearly many deterministic well-separated centers k strictly after i and with all the observations in F_k contained in the finite left field B before j; spacing m+3 or a larger fixed integer suffices to make latent blocks disjoint. Draw two posterior replicas given B (including future continuations). In each unconditional replica marginal the signed bounded scores
    1_{F_k}(1_{X_k=a(W_k)}−1/2)
are iid with strictly positive mean. Hoeffding implies positive total in each replica except at most Ce^−c(j−i) probability. Since F_k and a(W_k) are common observed quantities, more than half of favorable sites in each replica meet its specified atom; pigeonhole yields a common meeting site at which both hidden values equal a(W_k).

To justify prefix swapping, note that conditional independence of left/right latent segments given X_k (the one-step hidden chain separation) survives conditioning separately on the left/right portions of B. More precisely, for almost every B, the conditional law given X_k=x and B factors for μ_B-almost every x. Thus if μ_B assigns positive mass to the selected x=a(W_k), its conditional factorization is valid at that value even when ν itself is nonatomic. This is why a posterior atom can be used in place of a prior atom. On the two-replica event that both hidden values equal this selected atom, their past segment laws are identical independent copies and independent of their right segments. Pick the rightmost favorable common-atom site; its rightmost criterion is right-measurable there (selected values and F are fixed by the shared B, and higher hidden sites are on the right). Swap X indices<k and Z indices≤k, keeping the common X_k and all right variables fixed. This measure-preserving involution preserves B and the continuation from replica one, and flips the signed conditional-law test at X_i. So the union of meeting strata contributes exactly zero; only the exponential no-meeting probability remains. This is the same finite-window mean-TV argument as the any-prior-atom theorem, now with observed atom identity rather than fixed prior atom.

Passing to infinite fields by martingale convergence on successively fine finite partitions, conditional Jensen for omitting one observation, and Markov/Borel–Cantelli for a fixed i gives all stated consequences. No absolute continuity of any observation kernel was used.

## Significance and exact remaining gap

The proof reduces the arbitrary purely singular continuous problem to laws for which **every finite left observation posterior is almost surely nonatomic** (the already handled nonzero-AC case is separate). It covers singular systems with occasional exact hidden-value information encoded by observed lengths, whether or not those supports globally identify endpoint pairs. It does not prove that such information always appears, or that nonatomic posteriors cannot themselves forget rapidly. No counterexample to the global mean statement is claimed.
