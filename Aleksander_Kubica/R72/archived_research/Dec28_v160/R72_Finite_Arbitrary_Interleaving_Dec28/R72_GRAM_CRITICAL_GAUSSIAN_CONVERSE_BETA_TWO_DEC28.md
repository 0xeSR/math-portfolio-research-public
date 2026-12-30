# Canonical Gram correction has a Gaussian critical converse at beta>2

Candidate quantitative refinement of R72_CANONICAL_LOCAL_GRAM_ENTROPY_CRITICAL_CONVERSE_DEC28.md. Same stationary period-2 exact2design ring, balanced involution X in fixed even d, p=n^-beta now beta>2. Let kappa=kappa_Gram as defined there. At tuning
  M[h(p)-p kappa] = 2n ln d+z sqrt(n a)+o(sqrt(n a)),
all optimal/restart/tau half diamond distances satisfy
  liminf in probability delta >= Phi(-z/sqrt(2 ln d)).
Meaning for each eps>0 probability delta<Phi(...)-eps tends zero. This is one-sided, not an achieved Gaussian curve for non-Clifford. For Clifford previous exact curve equals it. No historical claim. Proof supplies finite-size and temporal approximation rates and quenched-conditional information CLT despite annealed nonunitary rotated branch independence only.

## 1. Temporal convergence rate kappa-c_L=O(log L/L)

Recall c_(n,L)=(nL)^-1 E Tr[G_(n,L) lnG_(n,L)], c_L its infinite-space limit for even L, kappa=sup_even L c_L. Represent Gram as equal-prior pure-state ensemble of normalized HS unit vectors |K_s>>/sqrt(D). Split a 2L-row block into its two equal L-time halves, with density matrices rho_A,rho_B the uniform mixtures of their nL vectors. The normalized Gram nonzero spectrum equals that of corresponding mixture. Exact entropy identity (for each realization)
  defect_full - average(defect_halves) = ln2 - [S((rho_A+rho_B)/2)- (S(rho_A)+S(rho_B))/2]
     = H(B|Q)_cq,
where B is uniform binary half label and Q the pure-state ensemble quantum register. In particular nonnegative.

By data processing of mutual information under binary state-discrimination measurement and binary Fano, H(B|Q)<=h(P_e), where P_e is optimal equal-prior binary error. Fuchs–van de Graaf/Helstrom gives P_e<=(1/2)||sqrt(rho_A)sqrt(rho_B)||_1. If V_A,V_B are matrices with normalized Kraus-vector columns, polar decompositions imply this fidelity amplitude equals ||V_A†V_B||_1/(nL): nonzero singular values invariant under the partial isometries in the polar decomposition of V_A,V_B. Trace norm of cross Gram <=sum entrywise absolute values, by expansion into rank-one coordinate matrices.

For each pair of slots time distance g, their overlap is zero if spatial distance>g, and E|overlap|<=sqrt(E|overlap|²)<=C rho^(floor(g/b)/2)+(q-1)^-1/2 by exact2design nonzero heatbath entrywise gap. Across a fixed half-boundary, for any g>=1 at most g possible time pairs (row a in first half, row b in second, b-a=g) and at most n(2g+1) spatial pairs each. Thus E sum|cross entries|<=C n sum_g g(2g+1)e^-c g + O(n L^3/sqrt q)<=C'n+o(n) at fixed L then n->infinity. Therefore E P_e<=C/L+o(1). For L large C/L<1/2, concavity of h and monotonicity on [0,1/2] give
  0<=c_(2L)-c_L<=h(C/L)=O(log L/L).
Because even temporal lengths are superadditive in L c_L, the sequence c_(2^k L) converges to kappa (general Fekete limit exists). Summing dyadic increments yields kappa-c_L<=C (log L)/L.

## 2. Spatial finite-size rate |c_(n,L)-c_L|<=O(h(CL/n)+L/n)

For even n>8L, compare ring n to ring N a large even multiple of n, partition latter into contiguous spatial segments of size n. Within each segment remove all sites within 2L of either segment cut, define boundary fraction b<=4L/n (exact integer rounding absorbed). In ring n remove same sites around chosen seam. Interior Gram entries in each segment have identical distribution to those in n ring because overlap uses intervening causal cone of radius at most L, never crosses seam when anchor/target are interior. To justify joint law of whole interior submatrix, each entry is function only of gates in this interior's radius-L neighborhood (inside segment); the corresponding neighborhoods and independent gate laws coincide in the two rings. Interior-to-interior cross-segment entries are exactly zero because spatial separation>4L>maximum time gap L. Hence the large-ring interior submatrix is block diagonal over segments, its normalized expected entropy defect equals n-ring interior's.

For any positive Gram diag one partition into interior and boundary, normalize on respective counts. Same cq label entropy identity with prior probabilities 1-b,b gives total normalized defect = (1-b) defect_interior+b defect_boundary+error with 0<=error<=h(b). Boundary normalized expected defect bounded by uniform constant C for both rings: Tr G_B lnG_B <=Tr G_B²−|B|, and per boundary anchor expected sum of squared overlaps over *all* slots <=C+O(L²/(q-1)) by finite-speed heatbath bound, uniformly for n>8L (and N>=n). Nonnegativity by scalar Jensen. Thus comparing full normalized expected defects yields |c_(n,L)-c_(N,L)|<=2Cb+2h(b). Send N->infinity through multiples, for each n,L fixed, to obtain stated uniform finite-size estimate. No need polynomial approximation error rates.

## 3. Growing block choice and exact assigned information

Choose L=L_n even nearest sqrt(n), so L=o(n), t~2ln d/(p a)>>L, and m=nL, m p=n^(3/2-beta)(1+o(1))->0. Partition time into full L-blocks with residual <L rows. Exact one-fault Kraus rotation from prior note: all one-fault weights in each block w_1=p(1-p)^(m-1) become w_1 gamma_i (Gram eigenvalues), other original histories keep weights. Common first ideal row factors out of all Kraus, its fresh exact1design average scalarizes tilted effect, so annealed assigned information distribution under actual Choi branch probabilities factors exactly.

The prior rates give
  |c_(n,L)-kappa|=O(log n/sqrt n).
Total mean information therefore
  E I = M h(p)-mu kappa+o(w), w=sqrt(n a).
Indeed mu O(log n/sqrt n)=O(sqrt n)=o(w); the factor w_1/p=1+O(mp) incurs error O(mu mp), which divided by w is O(n^(2-beta)/a^1.5)=o(1) for beta>2; residual block fraction O(L/t) contributes O(mu L/t)=O(n p L)=o(1). Finite-size bounds use uniform gap and q exponential.

## 4. Conditional Gaussian by grouping exact physical fault count

Given ANY full gate realization, actual Kraus-history distribution on normalized Choi input has exactly original independent block fault-count law. Proof: in each rotated block the sum of branch effects K_i†K_i over new one-fault Kraus equals that over all original one-fault unitary branches, namely m w_1 I, by unitary Kraus mixing. Every other fault-count sector k!=1 is unchanged and its sum effect is binomial probability times I. Residual block likewise. Backward recursion through physical order with count-grouped families (and ideals) then factors count probabilities for every fixed gate realization, with total count k~Bin(M,p). This is exact even though rotated conditional branch distribution within count-one can depend on earlier history.

Write I=I_raw(k)-Z with I_raw(k)=-k ln p-(M-k)ln(1-p) and Z=sum over full blocks having one-fault outcome of ln gamma_chosen. Zero eigenoperators have zero probability; other count sectors contribute Z=0. We need conditional concentration of Z about mu kappa. Its annealed law is a sum of independent scalar block variables by the same Fourier argument, now assign each rotated outcome multiplier gamma_i^(iu), all other outcomes multiplier1; first-row scalarization works for any gate-dependent scalar factors independent of that first row. Its mean =sum_blocks w_1 ETr G lnG=mu kappa+o(w) by Section3. Variance <=C mu: for each block
  E Z_block²=w_1 E sum_i gamma_i ln² gamma_i<=C w_1 E[m+Tr G²]<=C m p.
Use scalar inequality x ln²x<=C(1+x²) x>=0, and uniform expected normalized Tr G² bound from second-moment gap, since L=O(sqrt n). Independence permits sum. Thus Var Z/w²=O(1/a²)->0. By Chebyshev joint annealed and Markov over gates, for each eps>0 the conditional actual branch probability |Z-mu kappa|>eps w tends zero in gate probability. No need conditional branch independence or two-copy circuit concentration.

The raw count information has exactly the same binomial law in every circuit realization; conditional CLT gives (I_raw-Mh(p))/w⇒N(0,2ln d), since Var=Mp(1-p)[ln((1-p)/p)]²~2n ln d*a. Combining with conditional Z concentration (Slutsky by elementary CDF sandwich) and tuned depth gives conditional actual assigned I:
  (I-ln q)/w ⇒ N(z,2ln d)
in probability over gates, CDF at every fixed point. This is an operationally valid assigned information, not necessarily true Choi eigenvalue distribution.

## 5. Uniform heavy lower at criticality

Choose any deterministic slack s_n->infinity with s_n=o(w), e.g. w^1/2. For each gate realization, product scalar assigned weights sum1, so histories with I<=lnq-s_n number <=q exp(-s_n). Their Kraus Choi span has that rank and actual Choi mass at least the conditional assigned information CDF. By Section4 this mass is >=Phi(-z/sqrt(2ln d))-o_p(1), using continuity and s_n/w->0. Uniform arbitrary comparator eigentrim of prior note with threshold exp(s_n/2)/D loses at most 2exp(-s_n/4) actual Choi mass and comparator effect <=exp(-s_n/2), because output marginal tau by unitality. Hence the asserted lower in probability for all three half diamond distances.

This does not prove corresponding upper for non-Clifford. It identifies a rigorous universal local Gram critical converse with the same Gaussian variance scale as the exact Clifford law, and the missing achievability is the only direction claimed open here. No historical priority.

