# K064: iterative graph-diameter improvement through all fixed powers of loglog n

**Theorem.** For every fixed positive integer p there is a constant A_p such that for all sufficiently large n,
    E G_n = O_p(n/(loglog n)^p).
More precisely one can use A_1=2000 and A_(p+1)=2000*2^(p+1)*A_p, and there are constants c_p>0 such that
    P(G_n >= A_p n/(loglog n)^p)
       <= exp(−exp(c_p (log n)^(2^(1−p)))).
The thresholds are useful for each fixed p; they do not establish any fixed sublinear power exponent. The proof is a bootstrap using the graph-diameter multi-cut mechanism of K064_subballistic_graph.md, applied once we know all sufficiently large branches are themselves unlikely to be ballistically long.

## 1. A uniform edge-split bound

Let E_m be any measurable graph- and label-invariant property of an m-vertex planar polymer, and write p_m=P_m(E_m) under its ordinary uniform normalized angular-volume ensemble.

For a polymer on n labels, orient a marked tree edge and consider the side containing its initial endpoint after deleting that edge. Let N_m count oriented marked edges for which this side has m vertices and satisfies E_m. Then
    E N_m <= n p_m                         (1<=m<n).                (1)

Proof: fix a subset of m original labels, take an allowed polymer on this subset satisfying E_m, and an arbitrary polymer on the other n−m labels. Their normalized volumes are p_m (m−1)! and (n−m−1)!, respectively. A marked joining edge is specified by its two chosen endpoint labels and its absolute angle. For any pair of labels, the allowed angle set after translating the components to unit contact has normalized measure at most one (the forbidden overlaps only reduce this angle set). Conversely deleting the marked edge recovers both shapes, contact pair and angle, with the same angle-product coordinates; thus this gluing counts every oriented marked edge exactly once when the label subset is also specified. There are at most m(n−m) contact pairs and binom(n,m) label subsets. Divide the resulting upper bound by the total volume (n−1)!:
    E N_m <= binom(n,m) p_m (m−1)! (n−m−1)! m(n−m)/(n−1)!
          = n p_m.
This is valid for oriented sides also when m=n−m; they are distinguished by the chosen subset. No conditional independence of component shapes in a uniform full polymer is assumed. The result bounds every side of every one-edge deletion by direct gluing.

## 2. Induction and simultaneous good behavior of all large branches

Write L=log n and l=loglog n. Section 7 of K064_subballistic_graph.md gives
    P(G_n >= 2000 n/l) <= exp(−n^(3/4)/2)
for large n, implying the p=1 tail in the theorem with c_1=1/2.

Assume the tail for a fixed p, with gamma_p=2^(1−p). Let
    m_0=ceil(exp(sqrt L)).
Apply (1) and a union bound over all integer component sizes s>=m_0, s<n, taking E_s to be G_s>=A_p s/(loglog s)^p. The induction hypothesis and log s>=sqrt L give
    P(some one-edge-deletion side of size >=m_0 fails its bound)
      <= n² exp(−exp(c_p L^(gamma_p/2)))
      <= exp(−exp((c_p/2)L^(gamma_p/2)))                              (2)
for all sufficiently large n. The last inequality follows because exp(c_p L^(gamma_p/2)) dominates L, as gamma_p>0 is fixed.

On the complementary good event, consider any canonical diameter path P as in the companion graph theorem. Its bush mass and depth variables w_j,h_j satisfy sum w_j=n. If h_j>m_0, take a branch attaining that maximum depth and delete its first edge incident to the path. This yields a one-edge-deletion side of size s>=h_j>m_0, with diameter >=h_j−1. The good event thus bounds
    h_j <= 1 + A_p s/(loglog s)^p
         <= 1 + 2^p A_p w_j/l^p
         <= C_p w_j/l^p,    C_p=2^(p+1) A_p,                          (3)
for n large. Indeed loglog s>=l/2, s<=w_j, and w_j>=h_j>m_0 eventually makes the middle positive summand at least one. Therefore the total of h_j over any set of roots whose depths exceed m_0 is at most C_p n/l^p. This uses no assumption about the sizes or number of smaller bushes.

## 3. Re-run graph cuts with fewer required scales

Set
    A_(p+1)=2000 C_p,     epsilon_n=A_(p+1)/l^(p+1),                  (4)
which eventually is <=1. We are interested in the event G_n>=epsilon_n n intersected with the simultaneous-good event of section 2.

In the multiscale construction of K064_subballistic_graph.md, replace the number of scales by
    S=ceil(128 C_p/(epsilon_n l^p))=ceil((128/2000) l).
Use precisely the original n-dependent scales delta_s=(1/4)32^(−(s−1)), r_s=n^delta_s, H_s=r_s^(1/8), R_s=r_s². They obey, for large n,
    delta_S >= (1/4) L^(−1/3),     log r_s >= (1/4) L^(2/3),
    r_s <= n^(1/4),                H_s >= exp(L^(2/3)/32)>m_0.
The delta estimate uses S−1<128 l/2000, log32<4, and 128*4/2000<1/3. Thus every medium interval (H_s,R_s] consists only of depths covered by (3). Its total depth summed across all the disjoint intervals is <=C_p n/l^p. Some interval therefore has medium total depth <=C_p n/(S l^p)<=epsilon_n n/128, exactly the input needed in the graph theorem's good-cut estimate. Select the smallest such scale.

All other deterministic graph-cut arguments are unchanged: at least floor(epsilon_n n/2) edges are good, select k=floor(floor(epsilon_n n/2)/r) distinct edges, good interior block attachment pools have size O(MH), with M=1024/epsilon_n, bad blocks at most ceil(n/R)+2, and angular surgery with finite per-edge code base D satisfies
    log D <= (1/4) log r + O(1+log M+(log B_0)/k
                                    +(log n)/(epsilon_n r)+(log n)/k),
where B_0=ceil(2 M H). This is the direct code estimate of the original graph theorem, including all bad-block ranks; no improvement from AM–GM is required.

For fixed p, M=O_p(l^(p+1)), k>=epsilon_n n^(3/4)/8 for large n, and log r>=L^(2/3)/4. Thus all terms besides (1/4)log r are o(log r), uniformly over the finite but n-dependent scale family. The renewal factor in the output counting costs only O(k loglog r) and the z factor O(k/epsilon_n), both o(k log r); the prefactor log n is also o(k log r). This verifies all entropy conditions uniformly, with no use of an output conditioned good event (the output counting always uses the full ordinary polymer ensemble).

Consequently for each stratum the probability of the event in question, including the simultaneous-good restriction, is at most exp(−(1/2)k log r) for all sufficiently large n. Since
    k log r >= (epsilon_n/32) n^(3/4) L^(2/3) >> n^(3/4)
for fixed p, summing over S=O(l) strata gives
    P(G_n>=epsilon_n n and simultaneous-good) <= exp(−n^(3/4)/2).
Add the bad-event probability (2). Taking gamma_(p+1)=gamma_p/2 and c_(p+1)=c_p/4 (or any sufficiently smaller constant) gives the asserted tail at exponent p+1 for large n, as the first exponential term is much smaller and the second dominates their sum only up to an inessential constant which is absorbed by decreasing c. This completes the induction.

Finally G_n<=n−1, so its expectation is at most A_p n/l^p plus n times the displayed tail, which is negligible compared to n/l^p for every fixed p. QED.

**Scope:** This is a full all-fixed-loglog-powers improvement in graph diameter, but does not establish a power-law exponent <1 or an exact asymptotic. The one-edge-split estimate (1) is independent of the graph-cut proof and can be reused for any invariant shape event. The analytic proof is written, with no end-to-end Lean claim.
