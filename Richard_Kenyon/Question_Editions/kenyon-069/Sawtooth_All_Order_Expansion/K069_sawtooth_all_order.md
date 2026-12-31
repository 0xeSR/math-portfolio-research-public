# K069 all-order weighted and unweighted asymptotics for arbitrary finite-block sawtooth polygons

This is an explicit consequence of the classical Gelfand–Tsetlin count, the Barnes G asymptotic, and Euler–Maclaurin. It is an extension to a broad exact polygon family of the earlier particular hexagon formula, not a claim of priority or a general arbitrary polygon expansion.

## Geometry and exact count
Use Petrov's sawtooth polygons and top row convention x_j=ν_j−j (decreasing order), [arXiv:1202.3901](https://arxiv.org/abs/1202.3901), equations (2.2),(3.7)–(3.10), §3.5. The top particles are all integer sites in q disjoint nonadjacent intervals [n a_i,n b_i), a_i<b_i<a_(i+1), endpoints admissible integers, where L_i=b_i−a_i>0, N=ΣL_i and M=nN. For unsigned counts the GT dimension is the product of positive particle differences divided by D(M), with D(t)=∏_(r=0)^(t−1)r!=G(t+1). The intra-interval factor is D(nL_i); for i<j the entire cross product of particle differences is exactly
  D(n(b_j−a_i)) D(n(a_j−b_i)) / [D(n(b_j−b_i)) D(n(a_j−a_i))].
This identity follows by splitting the full consecutive pair difference product into intra and inter interval pairs, or cancellation of successive factorials. Define the signed multiset c with +L_i, −N, and for every i<j the four signed cross terms +(b_j−a_i), +(a_j−b_i), −(b_j−b_i), −(a_j−a_i), always positive arguments. Use Σ εF(c) to denote the signed sum. Then Z_n=∏D(nc)^ε exactly. Direct identities give Σε=q−1, Σε c=0, Σε c²=ΣL_i²−N²+2Σ_(i<j)L_iL_j=0.

## Unweighted all-order coefficients
The standard real positive Barnes expansion is
  log G(t+1)=(t²/2−1/12)log t−3t²/4 + t log(2π)/2 + ζ'(−1)
       + Σ_(r=1)^J B_(2r+2)/[4r(r+1)t^(2r)] + O(t^(−2J−2)).
For fixed positive c and any J, substitution and the three exact signed identities yield
  log Z_n = n²/2 Σε c² log c − (q−1)/12 log n
      +(q−1)ζ'(−1) − (1/12)Σε log c
      +Σ_(r=1)^J B_(2r+2) Σε c^(−2r)/[4r(r+1)n^(2r)] + O(n^(−2J−2)).
In particular the n²log n, pure n² (excluding shape-dependent term), and n terms cancel; log coefficient −(q−1)/12. The remainder follows from the finite signed sum of large positive real Barnes arguments. Standard Barnes asymptotic may also be obtained directly by Euler–Maclaurin applied to Σ_{k<t}(t−k) log k.

## Weighted all-order coefficients
In the same Petrov signature-volume convention, use weight Q^{−Σ(lower signature entries)}, Q=e^(−β/n), fixed real β; equivalently the principal specialization s_ν(1,Q^−1,…,Q^−(M−1)), including integer signatures by a common shift. The exact ratio to Z_1 is obtained from
  Z_Q=Q^((1−M)|ν|)∏_(i<j) (Q^{x_i}−Q^{x_j})/(Q^{−i}−Q^{−j}),
where x_i=ν_i−i in decreasing order. This is the standard specialization determinant; the signs of numerator and denominator cancel. Write f_β(u)=log(sinh(βu/2)/(βu/2)), with continuous positive real definition at β=0 or u=0. Factoring each q-difference by its midpoint exponential gives
  log Z_Q−log Z_1=β(M−1)|ν|/(2n)+Σε S_n(c),
  S_n(c)=Σ_(h=1)^(nc−1)(nc−h) f_β(h/n).
Indeed the midpoint exponent sums combine with Q^((1−M)|ν|) to the indicated factor, while the remaining pair sums have the same interval inclusion–exclusion identity as the unweighted product. Under the exact half-open convention,
  |ν|=n²[Σ_i(b_i²−a_i²)+N²]/2.
This weighted count is for Petrov's specified signature-volume weighting, which may differ by a deterministic prefactor from a chosen geometric-volume origin.

Let g_c(u)=(c−u)f_β(u). Both endpoints vanish; Euler–Maclaurin gives
  S_n(c)=n² ∫_0^c g_c(u)du
       + Σ_(r=1)^(J+1) B_(2r) n^(2−2r)/(2r)! [g_c^(2r−1)(c)−g_c^(2r−1)(0)]
       + O(n^(−2J−2)).
Expanding through J+2 and absorbing the final term yields the stated remainder; the derivatives are uniformly bounded on fixed positive lengths and a compact real β range. Together with the unweighted formula this supplies all coefficients of the weighted sawtooth partition function.

## Mesh perturbations
For bounded integer endpoint offsets (roundings), replace each exact length argument nc by nc+d_n as determined by the endpoints, and M likewise by the actual count. The exact count identities hold for these actual lengths. Use the formula with c replaced by c+d_n/n and Taylor-expand the smooth shape functions uniformly on a compact positive-length neighborhood. This gives expansions to all orders with explicit bounded polynomial dependence on endpoint offsets (and systematic periodic/quasiperiodic oscillations for rational/irrational floor or ceil rules, respectively). Arbitrary varying offsets need not converge or have a fixed universal list of coefficients. No assertion is made for arbitrary polygon shapes outside this GT top-row class.

## Exact independent finite check
An independent internal researcher tested all 218 distinct top particle sets in {-3,…,4} of sizes 1 through 5. Convert decreasing x to ν_j=x_j+j. Recursive interlacing counts via all integer child signatures ν_(j+1)≤s_j≤ν_j and G(empty)=1; weighted recursion at rational Q=2/3 multiplies by Q^{−Σs_j}. All 218 unweighted counts matched the signed Barnes factorial product grouped by maximal consecutive runs; all 218 weighted counts matched the principal specialization product exactly using rational fractions. This is finite supporting verification, not end-to-end formal proof. Primary top-row convention checked. AI-assisted written derivation with separate exact checks.
