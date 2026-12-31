# K181: meromorphic obstruction to all-order accuracy at the compact cube-root endpoint on BOTH sides of the activity transition

Source Kenyon–Wilson, arXiv:math/0111199v4, §4.2 preceding Lemma 1, §5.1 equations (20)–(21). This is a new analytic obstruction, not a finite determinant evaluator. It extends the previous compact B<0 no-all-orders theorem to every bounded B=q log A and bounded detuning alpha whose limiting target is nonsingular, including B>=0 and B=0. The limiting discrete derivatives have a locally finite pole spectrum. The continuum target cannot equal them to every derivative order. Sections 5–6 extend the obstruction to trajectories approaching singular continuum limits, provided each finite-n target is nonsingular. Arbitrary unbounded B/alpha and finite-n exactly singular order-zero trajectories remain unresolved; K181 stays partial.

## Statement and notation

Assume m,n comparable, b in a compact subset of (0,1), q comparable to n^(1/3), p,q positive coprime, beta=nb/[m(1-b)], epsilon=2pi^2 nb/[m²(1-b)²], h=sqrt(q³ epsilon), alpha=pi sqrt(q/epsilon)(beta-p/q), B=q log A, A=(c/(1-b))^n. Fix sigma,tau in {0,1}. Along a subsequence let h→H>0, B→B0 finite, alpha→a finite, eta=(-1)^(tau q+sigma p) fixed. Require 1-eta exp(B0-x²+2iax) never vanish for real x. Write S_l=h(qn)^(-l)(c∂_c)^l log|Z|, I_l the source real integral of the lth B derivative of log|1-eta exp(B-x²+2i alpha x)|. If the exact determinant vanishes infinitely often, simultaneous validity is already impossible. Otherwise **some fixed integer l>=2 must have S_l-I_l not tending to zero**. Hence no trajectory with any such nonsingular compact accumulation tuple satisfies all the source derivatives.

## 1. Arithmetic near-phase lattice

Original mesh k∈Z+sigma/2, centered modulo m. Set x=h k/q. Let r be the centered representative modulo q of p k+q tau/2, so r belongs to r0+Z with r0=0 when eta=1, r0=1/2 otherwise. Select integer v with 0≤v<q and pv=1 modulo q. Select k0∈[0,q)∩(Z+sigma/2) with p k0+q tau/2=r0 modulo q. Then for each possible centered representative r=r0+j, the original mesh points are precisely

    k/q = k0/q + (v/q)j + z, z∈Z,

subject to the original centered k range. Pass to a further subsequence with k0/q→u, v/q→w. For each fixed (j,z)∈Z² define

    X=H(u+w j+z), R=r0+j, P=X²−2iaX−2pi i R.

P occurs with positive multiplicity in the locally finite pole multiset Pcal: bounded real part forces bounded X, bounded imaginary part then bounds R, hence bounds j and z. For all fixed j,z the corresponding mesh eventually exists. Multiplicity is finite. For every fixed j, letting z grow shows that real parts of P are unbounded.

The exact factor has exponent G(k)=-n log[(1-b exp(2pi i k/m))/(1-b)], plus log A and i pi tau. For fixed (j,z), Taylor gives the q-multiplied exponent, after removing its integer 2pi i phase,

    W_n=B-x²+2i alpha x+2pi i r+O(|x|³/sqrt(nq));

thus W_n→B0-P. Indeed the linear and quadratic terms are exact in beta,epsilon, and the remainder follows from uniformly bounded derivatives of the geometric logarithmic mgf near zero. In particular the exact factor is exp(W_n/q).

## 2. Derivative convergence, away from a limiting real pole

For l>=2, q^-l times the lth log A derivative of log(1-exp(W_n/q)) equals the lth W_n derivative of the same expression. When W_n→nonzero W, it converges to (-1)^(l-1)(l-1)! W^-l by the analytic expansion log(1-exp(y))=log(-y)+analytic function of y near zero. Taking real parts gives log modulus derivatives. The c-independent original determinant prefactor disappears for l>=1.

For completeness the convergence can be summed absolutely: the exact radial modulus exponent obeys Re G(k)≤-c x²/q throughout centered representatives, from the explicit log(1+2b(1-cos(2pi k/m))/(1-b)²). When |x|≥c0 sqrt(q) with any fixed c0>0, radial exponent B/q+Re G(k)≤-c' x²/q, hence the lth log derivative is bounded by C_l exp(-c' x²/q). The normalized contribution of this region is O(q^-l · q sqrt(q))=o(1) for l>=2: mesh x spacing h/q and a Gaussian integral bound give that factor. On |x|≤c0 sqrt(q), with c0 fixed small, q times the exact radial exponent is B-x²+O(x^4/(nq)); the phase is 2pi r+2 alpha x+O(x³/sqrt(nq)) modulo 2pi q. In particular phase discrepancy from 2pi r is O(|x|), since x²≤c0² q and q/n→0. Taking circular distance and using |r|≤q/2 gives q*dist(phase/q,2pi Z)≥2pi|r|-C|x|. The elementary identity |1-e^(s+i theta)|²=(1-e^s)²+2e^s(1-cos theta), with bounded s, therefore gives

    q |1-exp(W_n/q)| ≥ c (x²+|r|)

whenever x²+|r| exceeds a sufficiently large fixed constant. To verify: if x² is large, radial absolute value gives c x²; if |r|≥2C|x| then phase gives c |r|; otherwise |r| is bounded by a constant times x² for |x|≥1. B bounded and the radial O(x^4/nq) error is o(x²). For smaller x²+|r| the lattice indices lie in fixed finite sets. The lth logarithmic derivative is a rational function with denominator (1-z)^l and numerator polynomial in z bounded on this radial window. Consequently in the large-index region the normalized derivative is at most C_l (x²+|r|)^-l. Summing in z for fixed j (x-spacing h bounded below), for |R|≥1 the bound is O((1+|R|)^(1/2-l)) via comparison with the corresponding unimodal integral. This is summable in j for l>=2. For bounded j and |z| large, sum O(|z|^-2l). Hence tails uniformly vanish and dominated convergence holds.

If B0 is not a pole in Pcal, we obtain for every l>=2

    S_l→H (-1)^(l-1)(l-1)! Re Σ_(P∈Pcal) (B0-P)^-l.      (1)

The infinite series G(B)=-(H/2) Σ_(P∈Pcal)[(B-P)^-2+(B-conj P)^-2] defines a meromorphic function on C. The preceding absolute summation proof holds uniformly on compact B sets excluding this locally finite multiset and its conjugate. It has a genuine double pole at every member because all contributions have the same negative coefficient; no cancellation by conjugation is possible. Its (l-2)th derivative at real B0 is exactly the right side of (1).

## 3. Discrete poles cannot match continuum derivatives

Since the limiting continuum curve is nonsingular at B0, differentiation under the integral on a small real neighborhood (or complex contour avoiding zeros) gives a real analytic I_0(B), whose lth derivative at B0 is I_l(B0). The source's explicit contour expression (20)–(21) represents this analytic germ by a polylogarithm of eta exp(B-a²), plus finitely many square-root branch terms involving B-a²+i(2pi k+arg eta) whose index set is fixed on the neighborhood. For the second derivative, all its holomorphic continuation branches have no singularities outside the locally finite vertical set

    D={a²+i(2pi k+arg eta):k∈Z}.

This follows either directly from the cited formula (differentiating power-series germ and continuing the polylogarithm, which is locally holomorphic away from z=0,1 and extends along every path there), or from the contour deformation in §5.1: collisions of the quadratic exponent roots occur precisely at discriminant zero B=a²+i(2pi k+arg eta); the square-root terms have the same discriminants. The real part for real B is represented holomorphically by averaging the germ and its Schwarz reflection; D is invariant under conjugation since eta=±1. Branch cuts are choices, not additional local singularities. Thus the germ I_0'' admits continuation along any path avoiding D and is locally holomorphic about every endpoint outside D. This uses no statement about global single-valuedness.

Suppose all derivative asymptotics hold. By (1) and continuity in limiting parameters of I_l at the nonsingular target, all Taylor coefficients of G and I_0'' agree at B0, hence their analytic germs agree. Choose P*∈Pcal whose real part is strictly larger than a² (possible by z→infinity at fixed j). It is not in D. Connect the initial germ neighborhood to a punctured disk about P* by a path avoiding both pole multisets and D; their union is locally finite. If B0 is itself in D but the actual nonsingular germ is analytic there, start just beside B0 within its neighborhood. By unique analytic continuation, G agrees along the path with a branch of I_0''. The branch is holomorphic in a disk around P* because it lies off D. But G has a genuine double pole there. Contradiction. Thus some l>=2 fails whenever no limiting mesh pole occurs at B0.

## 4. Limiting real mesh poles cannot restore validity

If B0 belongs to Pcal, only finitely many fixed indices have W_n→0; all other indices have uniformly bounded total normalized derivatives at each fixed l>=2 by the same tail proof. Let these vanishing exponents be W_(n,1),...,W_(n,d), each nonzero eventually (otherwise exact product vanishes; the argument can restrict to nonzero indices n). Put rho_n=min_i |W_(n,i)|→0 and pass to a subsequence with rho_n/W_(n,i)→u_i∈closed unit disk for all i. Some |u_i|=1. The small-exponent expansion above now yields for each l>=2

    rho_n^l S_l→H (-1)^(l-1)(l-1)! Re Σ_i u_i^l.

The real power sums cannot all vanish for l>=2. Indeed let the multiset of nonzero numbers u_i and their conjugates be {v_i}, with repetitions. If all power sums Σ v_i^l were zero for l>=2, the generating rational function Σ_i v_i²/(1-v_i t) would vanish near 0 and hence identically. At every reciprocal of a distinct nonzero v, the summands have an identical nonzero residue with positive multiplicity, impossible. Therefore some fixed l≥2 yields nonzero limit and |S_l|→infinity on this subsequence. The target I_l stays bounded by nonsingularity. This proves failure also in the presence of arbitrarily tiny discrete factors or limiting radial resonance.

## Scope / gap

All bounded B, alpha with nonsingular limiting target are now analytically ruled out for simultaneous all-order validity at the cube-root scale, regardless of arithmetic cancellations or signs. The argument of Sections 1–4 alone does not cover genuine source-singular limits, since the continuum derivative may also blow up; Sections 5–6 supply the further compact analysis. Unbounded detuning/activity can suppress resonance and cannot be ruled out by this compact argument. The source asks about varying all four parameters and includes order-zero singular cases, so this is a substantial but partial answer. No principal Lean proof or new priority claim.

## 5. Additional simple-crossing limiting targets (B0,a) with B0≠a²

The nonsingularity hypothesis on the limiting target can be weakened significantly: assume instead that every finite-n target is nonsingular (so all derivatives are posed), and either eta=-1 or B0≠a². A limiting simple contour crossing does not obstruct the proof. In fact the real target formula (20) at every finite n consists of the real part of the polylog term and finitely many square-root terms plus a term proportional to |alpha|. The integer set of included branch terms is bounded uniformly since B and alpha are bounded. Pass to a subsequence where that finite index set is constant and the sign of alpha is fixed. The derivative formula (21), or ordinary real analytic differentiation for each nonsingular finite-n target, follows from differentiating this fixed expression. The only possible complex-B branch locations are alpha²+i(2pi k+arg eta), and by the stated separation none of the *limiting* locations equals B0. Choose a fixed small complex disk about B0 avoiding them. The finitely many square roots continue there, with their particular branches constant on a further subsequence; the polylog germ also has locally analytic continuation on this disk and a well-defined limiting branch. For the latter assertion use its real principal branch value for each finite n (approach the positive cut consistently), analytic continuation about any point away from its endpoint, and the real germ represented by conjugate averaging; no unbounded winding occurs as the parameter eta exp(B-alpha²) approaches its fixed nonzero value. The terms involving arg eta/alpha cancel in the real integral and/or after B differentiation, as in source (20), so even alpha→0 does not create a divergence here. Thus I_l has a finite limiting value for all l≥2, and these are the derivatives of a single limiting analytic germ with the same continuation-locus D as before. Both the pole contradiction and the real mesh blow-up contradiction apply verbatim. This covers simple limiting contour crossings even when alpha→0,B0>0,eta=+1. The remaining degenerate real discriminant case eta=+1,B0=a² requires special treatment (unless already covered by the nonsingular-limit hypothesis); finite-n exactly singular target trajectories still have only the order-zero question posed.

## 6. Closing the compact all-derivatives endpoint, including positive-branch degeneracy

Assume all finite-n targets are nonsingular. The only outstanding compact limit is eta=+1 and B0=a². If B0>0, or if B0=a=0 but B>0 along a subsequence, the k=0 term of (21) is always present, regardless of the other branch terms. It *exactly* subtracts the singular part of the polylogarithm at B-alpha²=0, as stated by source after its equation (19), or directly from the expansion

    Li_(3/2)(exp(t))=Gamma(-1/2)(-t)^(1/2)+Σ_(d>=0) zeta(3/2-d)t^d/d!, |t|<2pi.

In the real logarithmic target, the square-root term cancels the first term of this expansion. Taking B derivatives gives an analytic uniform local germ across t=0; all other discriminants are away and their fixed finite terms are handled as in §5. The pole contradiction therefore still applies. If B=0 infinitely often with eta=+1 then x=0 is an actual target zero, contrary to the assumption that derivatives are posed.

Finally consider eta=+1, B<0 with B→0 and alpha→0. Put lambda=alpha²-B>0, lambda→0. For each l>=2 the source target is

    I_l=-sqrt(pi) Li_(3/2-l)(exp(-lambda))
        ~ -sqrt(pi) Gamma(l-1/2) lambda^(1/2-l).

This standard leading term follows also by a Riemann sum of u^(l-3/2) exp(-lambda u) over positive integers, since l>=2. Thus absence of a limiting discrete pole makes all-order matching impossible by boundedness of S_l. If a limiting pole exists at B0=0, the conditions X²=0 and R=0 show there is exactly one lattice index with P=0 (fixed j=0, unique z if any). By the summable tail proof and the exact factor derivative expansion, write this one W_n=d_n exp(i theta_n), d_n→0 and nonzero; then

    S_l=h (-1)^(l-1)(l-1)! d_n^-l cos(l theta_n)+O_l(1).

Pass to a subsequence with theta_n→theta. There exist two distinct integers l1,l2≥2 with cos(l_i theta) nonzero, e.g. circle recurrence gives infinitely many. If simultaneous all-order accuracy held, the ratio S_l/I_l would tend to one for each l_i because |I_l|→infinity. Hence for each l_i, (lambda/d_n)^(l_i)/sqrt(lambda) must tend to a finite strictly positive constant (if the sign is incompatible the contradiction is immediate). Dividing the two asymptotics shows lambda/d_n tends to a strictly positive constant, which makes each expression diverge as lambda^-1/2. Contradiction. This deals with the only potentially divergent compact continuum regime without assuming any rate of proximity of the discrete or continuous singularity.

**Final stronger statement**: for q comparable to n^(1/3), bounded B=q log A and bounded alpha, NO trajectory with nonsingular finite-n targets can satisfy every fixed derivative asymptotic, regardless of whether the limiting target is singular, radial activity is below/above the transition, or any exact multiplicand is arbitrarily close to zero. A finite derivative order ≥2 witnesses failure on a subsequence. Remaining scope: finite-n exactly singular target trajectories where only l=0 is posed; arbitrary unbounded B and alpha (which can give genuine validity). K181 remains partial because the original wording asks general parameter variability and order-zero singular cases, not merely this compact endpoint no-go theorem.
