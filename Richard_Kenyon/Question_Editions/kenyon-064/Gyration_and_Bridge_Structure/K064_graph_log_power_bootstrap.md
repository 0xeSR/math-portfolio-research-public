# K064: fixed positive logarithmic-power saving for the graph diameter

**Theorem.** There exists an explicit constant beta>0 and a finite absolute C such that the graph diameter G_n of a uniform planar equal-disk branched polymer satisfies
    E G_n = O(n/(log n)^beta).
Moreover, for all sufficiently large n,
    P(G_n>=C n/(log n)^beta) <= exp(−exp((1/2)(log n)^(3/4))).
One conservative choice is
    delta=(1/4)32^(−511), eta=delta/16,
    kappa=1/[4 log(2/eta)], beta=kappa log 2.
The exponent is very small but fixed and strictly positive. This genuinely improves the preceding all-fixed-loglog-powers result. It does not determine the exact graph growth exponent or a fixed n-power saving.

The argument uses the exact one-edge-split probability bound of K064_graph_all_loglog_powers.md and the full multiscale graph-cut theorem of K064_subballistic_graph.md. The improvement is to induct simultaneously on a dyadic diameter threshold and on a compatible range of n, instead of inducting on fixed powers of loglog n. This keeps the branch-depth scale family fixed and propagates a sufficiently strong tail.

## 1. Uniform dyadic claim

Let j be a nonnegative integer, epsilon_j=2^(−j), and lambda_j=(1/2)(eta/2)^j. Put L=log n and l=loglog n. Fix an absolute l_0>0 sufficiently large to make the uniform estimates below valid. We claim for all integers j>=0 and n with
    j <= kappa (l−l_0)                                                   (1)
that
    P_n(G_n>=epsilon_j n) <= exp(−n^lambda_j).                           (2)

The base j=0 is immediate since G_n<=n−1. We prove each j>=1 assuming the claim for j−1 at all its admissible sizes. The constants delta,eta,kappa are fixed, albeit very small. In the entire admissible range (1) we have
    epsilon_j >= (log n)^(-beta),
    lambda_j L = (1/2) exp(−j log(2/eta)) L >= (1/2) L^(3/4),             (3)
where we used l_0>=0. These two estimates will guarantee uniform asymptotics for all j in the range, so one l_0 suffices.

## 2. Uniformly good sufficiently large edge splits

For any component side of size s>=n^eta obtained by deleting one original tree edge, loglog s>=l+log eta. Since kappa |log eta|<1, (1) gives
    j−1 <= kappa(l−l_0)−1 <= kappa(loglog s−l_0).
Thus the previous dyadic level j−1 applies at every such s. The exact edge-split bound (1) of K064_graph_all_loglog_powers.md says that the expected number of marked oriented sides of size s satisfying a shape property of ordinary size-s probability p_s is at most n p_s. Consequently the probability of any such large side with graph diameter >=epsilon_(j−1) s is at most
    n² exp(−n^(eta lambda_(j−1))) = n² exp(−n^(2lambda_j)),             (4)
where eta lambda_(j−1)=2lambda_j. This uses a finite union bound over s and does not assume independence of overlapping component sides.

Consider the simultaneous-good event that no such side is bad. Suppose also that the original graph diameter is >=epsilon_j n. Fix its canonical diameter path, and write w_i,h_i for its offpath bush masses and depths as in the graph-cut proof, with sum w_i=n.

## 3. Fixed scale family and improved medium-depth bound

Use exactly S=512 disjoint graph-cut scales
    delta_s=(1/4)32^(−(s−1)), r_s=n^delta_s,
    H_s=r_s^(1/8), R_s=r_s²,               1<=s<=512.
Here delta_512=delta>0, and H_min=n^(delta/8)=n^(2eta). These intervals of medium depths (H_s,R_s] are pairwise disjoint, as in the earlier proof.

For any bush depth h_i>H_min, take the deepest individual branch from its diameter-path vertex and delete the first edge of that branch. The resulting offpath component has size s>=h_i>n^eta and diameter >=h_i−1. On the simultaneous-good event,
    h_i <= 1 + epsilon_(j−1) s
         <= 1 + 2 epsilon_j w_i
         <= 3 epsilon_j w_i.
The final inequality is uniform for large n by (3), since w_i>=h_i>n^(2eta) and hence epsilon_j w_i>=1. Summing over all roots with depth exceeding H_min gives total depth at most 3 epsilon_j n. By disjointness of the 512 medium bands some scale has medium total depth <=3 epsilon_j n/512 <epsilon_j n/128. Select the first such scale.

The deterministic good-cut, branch localization, bad-block count, and code estimate of K064_subballistic_graph.md now apply verbatim at the chosen scale with epsilon=epsilon_j. They require exactly the medium-depth bound just proved, not any additional assumptions on large or small branches. In particular at least L_0=floor(epsilon_j n/2) good edges are available, choose k=floor(L_0/r), and
    k >= epsilon_j n/(8r),
    r>=n^delta,    r<=n^(1/4),
    log D <= (1/4) log r + O(1+log M+(log B_0)/k
                                    +(log n)/(epsilon_j r)+(log n)/k),
where M=1024/epsilon_j and B_0=ceil(2 M r^(1/8)). All constants in these explicit estimates are absolute: the displayed epsilon_j and M dependence is retained.

## 4. Uniform entropy bound on the simultaneous-good event

By (3), 1/epsilon_j<=L^beta and log M=O(1+log L). Thus for the fixed scale family, k>=n^(3/4)/(8 L^beta), log r>=delta L, and every correction in the code estimate is o(log r) uniformly over admissible j and all 512 scales. In the graph-cut output bound (8) of the companion paper, choose z=1−1/r. Its z exponent costs O(k/epsilon_j)=O(k L^beta), while its renewal factor B(z) costs O(k loglog r). Since beta<1, both are o(k log r) uniformly; so is log n. The binomial input cut entropy is at least k log r. Thus for sufficiently large n, common to all admissible j and scales, the probability of the long-diameter event intersected with the simultaneous-good event and a specified scale stratum is at most exp(−(1/2)k log r).

Since k log r >= (delta/8) n^(3/4) L^(1−beta), summing 512 strata gives the uniform bound
    P_n(G_n>=epsilon_j n and simultaneous-good) <= exp(−n^(7/10))       (5)
for all sufficiently large n. Note 7/10<3/4. The output counting here uses the full ordinary polymer ensemble rather than conditioning on good behavior of the surgically reassembled polymer, so no extra probability factor or circularity is introduced.

Choose l_0 large enough that every asserted uniform large-n estimate holds whenever (1) holds. Combining (4) and (5) gives
    P_n(G_n>=epsilon_j n) <= n² exp(−n^(2lambda_j)) + exp(−n^(7/10)).
The first term is at most (1/2) exp(−n^lambda_j) for n large uniformly by (3), since n^lambda_j>=exp((1/2)L^(3/4)) dominates log n and tends to infinity. For j>=1, lambda_j<=eta/4<7/10, so the second term is likewise at most (1/2) exp(−n^lambda_j) uniformly for large n. Increase l_0 if needed. This proves (2) at j and completes the induction.

There is no omitted small-size branch in this induction: every recursive use is for j−1 at a size satisfying its own admissibility condition (1), as checked in section 2. The base j=0 requires no probabilistic estimate.

## 5. Log-power expectation and tail

For n large take j=floor(kappa(l−l_0)), which is eventually nonnegative and satisfies (1). Then
    epsilon_j = 2^(−j)
              <= 2 exp(kappa l_0 log 2) / (log n)^beta.
Take C=2 exp(kappa l_0 log 2). Since the event G_n>=C n/(log n)^beta is contained in the event in (2), that tail and (3) give the theorem. Finally G_n<=n−1 deterministically, so the expectation upper bound follows immediately from the tail.

**Scope:** This is a rigorous positive fixed logarithmic-power saving for the intrinsic graph metric, assuming only the original planar angle-volume identity and the independently reviewed graph-cut/edge-split machinery. It is not a proof of a fixed power n^nu with nu<1, nor of the exact expected graph diameter order. The current full mathematical proof is written, not end-to-end Lean formalized.
