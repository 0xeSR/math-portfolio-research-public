# K024: no mark-preserving correspondence on two entire parallel lines, even with arbitrary spacings

## Scope and contribution

The previous K024 work proved exact equality of all up/left/other marks on a single vertical line. Its earlier global covariance obstruction rules out equality at every site, but does not by itself exclude preserving two selected parallel lines under different spacings or a vertical offset. The following theorem excludes that intermediate goal for *any* two distinct parallel lines, without needing a global site correspondence. It uses the source-specific symbols in K024, deriving a strict irrationality obstruction from the first subleading asymptotics of the two-line covariance. This is a negative theorem for a precise class of geometric weighted correspondences; the source's broader unspecified weighted-bijection question remains beyond it.

## Statement

Select black flag 5 in each dimer primitive cell and let the 6/4 mark mean its upward category. Let the tree up mark denote the parent category with weight 25. Under the same infinite-volume laws as the existing K024 manuscript, there is no coupling simultaneously identifying the full upward marks along dimer columns x=0 and x=m with those along tree columns x=0 and x=n for any nonzero integer spacings m,n, even allowing independent integer vertical offsets and global vertical reversal. Here the marked site correspondence along each line is the native integer row coordinate up to those translations/reversals. The result does not exclude arbitrary configuration-dependent correspondences between sites or nonlocal codings preserving one line only.

## Proof

Use the signed dimer and tree symbols from K024:
    P=11−s−(1+w^−1)z−(1+w)z^−1,
    Q=13−s−5z−(14/5)z^−1,   s=w+w^−1.
The up-mark numerator in each case is 5−w. The positive Laurent inverse coefficients are G^D_{x,y}, G^T_{x,y}. All Fourier coefficients are absolutely summable by the positive geometric expansion. The two-point determinant gives
    C(x,y)=− K_{x,y} K_{−x,−y},
    K_{x,y}=5G_{x,y}−G_{x,y−1},
where C is up-mark covariance. Opposite Fourier conventions do not affect the covariance.

The determinant discriminants coincide:
    (11−s)^2−4(2+s)=(13−s)^2−56=:Δ(s)^2.
Take Δ>0 on the unit w-circle. Set
    B_D=2+s, B_T=14,
    A_D=11−s, A_T=13−s,
    r_J=(A_J−Δ)/(2√B_J).
Then A_J^2=Δ²+4B_J. Direct coefficient extraction in z from 1/(A−az−bz^−1), with ab=B, gives for x≥0:
    [z^x]1/P = w^(−x/2) r_D^x/Δ,
    [z^x]1/Q = (5/√14)^x r_T^x/Δ.
For x≤0 the corresponding factor is the reciprocal phase/gauge and exponent |x|. These expressions are understood through the equivalent single-valued Laurent coefficient formula ((A−Δ)/(2b))^x/Δ for positive x. The latter has removable zeros or singularities at w=−1.

Both models have exact reflection covariance. Central inversion gives G^D_{−x,−y}=G^D_{x,y}. The symmetry of P under exponent map (x,y)→(x,−x−y) gives G^D_{x,y}=G^D_{x,−x−y}; substitution into the marked covariance gives C_D(x,y)=C_D(x,−x−y). For the tree, vertical reflection and reciprocal horizontal gauges give C_T(x,y)=C_T(x,−y). For simplicity first assume m,n>0 and no reversal (negative spacings give the same centers with phase signs and |m|,|n|).

If C_D(m,y)=C_T(n,y+d) for every y∈Z, the sequence on the left has reflection center −m/2 and on the right center −d. Two unequal reflection centers imply invariance under their composition, a nonzero integer translation. Since the coefficients decay to zero at |y|→∞, the common sequence would vanish identically. But the tree sequence has a nonzero tail, as established below. Thus d=m/2, requiring m even. A common vertical reversal merely changes the sign of the offset in this argument. Independent reversal on only one line would make the tree displacement depend on the sum instead of the difference of the row coordinates; joint shifts then force period two and again force zero. It is enough to deal with even m and aligned centers.

For each J and positive integer horizontal spacing k, define the centered function
    H_J,k(w)=r_J(s)^k/Δ(s).
For D we now only need even k; this function is single valued and analytic in a neighborhood of the unit circle, with removable apparent singularities at B_D=0. Write its Laurent coefficients h_J,k(t), t∈Z. Both models then have the same centered covariance form (tree gauge factors cancel):
    C_J(k,y_centered)=−[5h(t)−h(t−1)][5h(t)−h(t+1)].

The common nearest outer singularity in w is w=R>1 determined by
    R+R^−1=s_0:=13−2√14.
Indeed s_0>2; the other zero of the discriminant has s=13+2√14>s_0, and its outer root lies strictly further away. The two inner positive reciprocal roots do not influence positive-index coefficient asymptotics. For D even k the apparent roots at w=−1 are removable because r_D²=(A_D−Δ)/(A_D+Δ), analytic there. Thus on an annulus from a circle just below radius one to a radius slightly beyond R, cut along the positive real axis starting at R, the only obstruction at modulus R is this branch point. Tree has constant B_T>0. In a slit neighborhood of R,
    Δ(w)=a (1−w/R)^(1/2)(1+O(1−w/R)), a>0.
This is because the derivative of (13−s)^2−56 with respect to w is negative at R and nonzero.

Since A_J=√(4B_J+Δ²), near R
    r_J=exp[−asinh(Δ/(2√B_J))],
    H_J,k=Δ^−1 − k/(2√B_J) + [k²/(8B_J)]Δ+O(Δ²).
All coefficients in this convergent local expansion are analytic functions of w near R; the terms with even powers of Δ are analytic through R. Let B_D^*=15−2√14 and B_T^*=14, the respective B values at R.

By the standard coefficient transfer theorem for square-root singularities,
    h_J,k(t) ~ a^−1 /√π · R^−t t^−1/2,
and
    h_D,m(t)−h_T,n(t)
       ~ −a/(2√π) [m²/(8B_D^*) − n²/(8B_T^*)] R^−t t^−3/2
whenever the bracket is nonzero. For clarity, this follows from [w^t](1−w/R)^α ~ R^−t t^−α−1/Γ(−α), with α=−1/2 or 1/2, and the analytically continuing remainder in the slit annulus. For a Laurent rather than Taylor series, split off the negative-index terms; they are analytic at every point near the outer circle, so do not affect this asymptotic. The analytic integer-power terms of the local expansion do not contribute at these power orders. The next nonanalytic term has order 3/2.

The bracket is nonzero for every positive integer m,n: equality would require
    14m²=(15−2√14)n²,
implying rationality of √14, a contradiction. Therefore with g_t=h_T,n(t) and f_t=h_D,m(t), we have
    (f_t−g_t)/g_t = c/t + o(1/t)
for a fixed c≠0. The same holds with t replaced by t±1, and g_(t−1)/g_t→R, g_(t+1)/g_t→1/R. Neither 5−R nor 5−1/R vanishes: R≠5 because s_0 is irrational while 5+1/5 is rational, and R>1. Hence A_t=5g_t−g_(t−1), B_t=5g_t−g_(t+1) are both nonzero eventually, and
    [5f_t−f_(t−1)]/A_t=1+c/t+o(1/t),
    [5f_t−f_(t+1)]/B_t=1+c/t+o(1/t).
The tree covariance −A_t B_t is nonzero eventually and the ratio of dimer and tree covariances equals 1+2c/t+o(1/t). Because c≠0 this cannot be identically one. This contradiction proves the assertion for even m and thereby all m.

## Consequences and remaining scope

The original line construction is maximal among native translated/reflected parallel-line identifications: no preserving two complete lines, even with different nonzero spacings, is possible. This is a stronger obstruction to that geometric plan than a single horizontal mismatch. It still does not disprove existence of a non-equivariant weighted Borel bijection with no all-site mark restriction, which the previous line proof already provides. No claim to full original K024 closure is made.
