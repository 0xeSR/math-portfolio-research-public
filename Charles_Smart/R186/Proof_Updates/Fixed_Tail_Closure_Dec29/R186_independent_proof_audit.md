# R186 — independent verification of the effective-ellipticity induction

**Source target:** Armstrong–Smart, *Quantitative stochastic homogenization of elliptic equations in nondivergence form*, arXiv:1306.5340, Theorem 1.2 and §7.2, Question 7.1. Fixed tail parameter \(0<p<d\). The requested exponent should depend on the effective ellipticity ratio \(L\), not the microscopic ratio \(\Lambda\). The prefactor and the finite onset scales may depend on \(\Lambda\).

**Audit conclusion:** The independently reconstructed argument below closes the written induction, including the nonlinear case, subject to the standard cited results of Armstrong–Smart (AS), viscosity comparison, the Pucci-class Harnack inequality and the constant-coefficient \(W^{2,\sigma}/W^{3,\sigma}\) estimates. No additional conjectural predicate is assumed. The argument is a complete written proof of the fixed-\(p\) theorem; this is not a claim of end-to-end Lean formalization, historical priority, or external specialist endorsement. The existing formal bundle covers only auxiliary finite results. The literal interpretation that one positive exponent works simultaneously for all \(p\uparrow d\) is false by R186's additive-forcing lower bound.

## 1. Exact mathematical statement

Under the assumptions of AS Theorem 1.2 (stationarity under integer translations; unit finite range of dependence; uniform ellipticity with constants \(1,\Lambda\); AS spatial regularity for comparison; bounded \(F(0,y)\); smooth bounded domain \(U\); Lipschitz forcing and boundary values), assume that the constant effective operator \(\bar F\) is uniformly elliptic with ratio at most \(L\). For every \(0<p<d\) there are
\[
\alpha\ge c(d,L)(d-p)>0,\qquad C=C(d,L,p,\Lambda,K_0,U,f,g)
\]
such that
\[
\Pr\big[\|u_\varepsilon-u\|_\infty>C\varepsilon^\alpha\big]
\le C\exp(-\varepsilon^{-p}),\qquad 0<\varepsilon\le1.
\]
The dependence restriction applies to \(\alpha\), not the prefactor or scale at which the estimate becomes useful. In particular, no claim of a \(\Lambda\)-uniform prefactor or of an unbounded microscopic-ellipticity theorem is intended.

Below, universal means depending on \(d,L\) only. A fixed dimension-dependent constant may change from line to line.

## 2. Inputs and normalization

Let \(Q=(-1/2,1/2)^d\), \(Q_m=3^m Q\), and \(\mu(V,G)\) be the normalized subgradient measure of supersolutions used by AS. The only stochastic input from the original theorem is the nonuniform-in-\(\Lambda\) initial decay (AS Theorem 2.9 and §2.7):
\[
E\,\mu(Q_j,\sigma(F(M+\sigma\cdot,y)-\bar F(M)))^2
\le C(d,\Lambda)(K_0+\lVert M\rVert)^{2d}\tau(d,\Lambda)^j,
\tag{I}
\]
for \(j\ge0\), either sign, with \(\tau<1\). Centered shifted operators remain in the source class; the constants in (I) are uniform over the matrix. A harmless additive 1 can be included in the data bound.

AS Lemmas 2.1 and 2.4–2.7 supply (a) the ABP boundary-minimum inequality, (b) zero subgradient measure off the contact set, (c) the deterministic \(\mu\) bound by the positive part of the zero-matrix forcing, and (d) subadditivity under a triadic partition. Crucially, AS Lemmas 2.5 and 2.7 remove the subgradient-image contribution of every partition face. This justifies both the upper and lower mass partition bounds used below. The normalized \(\mu\) is unchanged by the parabolic-in-space rescaling \(w(x)\mapsto s^{-2}w(sx)\).

AS Lemma 4.2 implies
\[
E\mu(Q_{j+k},G)^2\le (E\mu(Q_j,G))^2+C(d)3^{-kd/2}E\mu(Q_j,G)^2.
\tag{II}
\]
Expectation and second moment are nonincreasing in the integer side exponent by subadditivity, Jensen, and stationarity. All cubes used probabilistically below have integer centers in microscopic coordinates. We arrange this explicitly in §6.

Choose an effective lower ellipticity constant \(a>0\), so
\[
\bar F(M+X)-\bar F(M)\le aP(X),\qquad
P(X)=-\operatorname{tr}X_+ +L\operatorname{tr}X_- .
\]
For \(\sigma=\pm1\), \(T>0\), \(k\ge0\), use
\[
G^\sigma_{M,T}[k](X,y)=\frac{\sigma}{T}
\big(F(M+\sigma T(X-kI),y)-\bar F(M)\big).
\]
The microscopic lower/upper ellipticity constants of these operators remain \(1,\Lambda\). The effective Pucci operator is used only for matrix shifts.

Two exact facts used in the induction:

* \(T^d\mu(V,G^\sigma_{M,T}[k])=\mu(V,G^\sigma_{M,1}[Tk])\); this follows by scaling the supersolution by \(T\), and hence is nondecreasing in \(T\), constant for \(k=0\).
* If \(q\) is quadratic with Hessian \(H\), \(P(H-kI)\le0\), and \(N=M+\sigma T(H-kI)\), then \(w-q\) is a supersolution for \(G^\sigma_{N,T}[0]\) whenever \(w\) is one for \(G^\sigma_{M,T}[k]\). For \(\sigma=+\) the effective shift contributes \((\bar F(M)-\bar F(N))/T\ge0\). For \(\sigma=-\), write \(M=N+T(H-kI)\), so \((\bar F(N)-\bar F(M))/T\ge0\). Thus both signs work without any bound on the effective absolute constant \(a\).

For fixed \(k>0\), comparison and qualitative AS homogenization yield \(E\mu(Q_j,G^\sigma[k])\ge c_d k^d\) for all integer \(j\ge0\). To see this, solve the oscillatory equation on a ball containing \(\overline Q\) after scaling, with boundary value \(k|x|^2/2\). The limit is that quadratic, since the effective equation is zero at Hessian \(kI\). Uniform convergence in probability implies that for every \(|p|\le c_d k\), the minimum over \(\overline Q\) of the solution minus \(p\cdot x\) is interior. These planes contribute a full slope ball of measure \(c_d k^d\). Fatou and monotonicity give the lower bound. Constants in the lower bound do not involve \(a\) or \(\Lambda\).

## 3. Local geometry driven solely by effective ellipticity

Fix \(D=200(d+1)\). There are \(C,\eta>0\), a triadic \(b=3^{-b_0}\), and a finite universal matrix set \(\mathcal H\) with the following dip estimate. For a supersolution \(w\) of \(G^\sigma_{M,T}[k]\), let \(\pi\) be a global supporting paraboloid from below of opening \(B I\) (Hessian \(-BI\)), with contact at \(z\), \(B\le A\), \(k\le A\). If \(|y-z|\le Ds\), \(B_{(2D+6)s}(y)\Subset Q\), and all test cubes of side \(bs\) with centers on \((bs/3)\mathbb Z^d\) in this ball satisfy
\[
\mu(V,G^\sigma_{M+\sigma T(AH-kI),T}[0])^{1/d}\le \eta A
\quad(H\in\mathcal H),
\tag{T}
\]
then \(\min_{\overline B_s(y)}(w-\pi)\le CAs^2\).

Proof. If \(z\in\overline B_s(y)\) there is nothing to prove. Otherwise let
\(\psi(X)=C_0(|X|^{-a_0}-(D+1)^{-a_0})\) on \(1/2\le|X|\le D+2\).
Its radial Hessian eigenvalue is \(C_0a_0(a_0+1)|X|^{-a_0-2}\) and each tangential eigenvalue is \(-C_0a_0|X|^{-a_0-2}\). Choose \(a_0+1>L(d-1)\), then \(C_0\) large so \(P(D^2\psi-5I)<0\) on this compact annulus. If \(w-\pi>CAs^2\) on the inner ball, then \(w-\pi-As^2\psi((x-y)/s)\) has a negative interior minimum \(x_*\) with \(s<|x_*-y|<(D+1)s\). Choose \(H\) from a fixed finite \(1/4\)-net of the compact collection \(D^2\psi(X)-(B/A)I-2I\), with operator-norm distance at most \(1/4\). Then \(AH-kI\succeq A(D^2\psi-5I)\). The Hessian of the touching function at \(x_*\) exceeds \(AH\) by at least \(7A I/4\). Choose \(b\) triadic sufficiently small from uniform continuity of the Hessian on the annulus, so on the whole selected local cube the touching function exceeds its quadratic Taylor polynomial of Hessian \(AH\) by \(A|x-x_*|^2/2\). The closest grid center is at coordinate distance at most \(bs/6\), so \(x_*\) is at distance at least \(bs/3\) from the cube boundary. The matrix-shift fact from §2 and the AS boundary-minimum inequality yield
\[
A(bs)^2/18\le C_d(bs)^2\eta A.
\]
A universal small \(\eta\) contradicts this. All parameters depend only on \(d,L\); this is the key replacement for invoking microscopic Harnack at each scale.

**Slope spread.** If \(z,z'\) in one cube of side \(s\) are contacts of the same opening \(B\le A\) with affine supporting slopes \(p,p'\) for \(w+B|x|^2/2\), their slopes differ by at most \(C_1As\) under (T) in the prescribed neighborhood. Indeed \(w-\pi\ge(p'-p)\cdot(x-z')\). For \(e=(p'-p)/|p'-p|\), the ball of radius \(s\) around \(z'+2se\) has lower bound \(|p'-p|s\). Apply the dip estimate there. In every use below the ball of radius \((2D+6)s\) is contained in \(Q\); boundary cubes in the initialization are explicitly excluded.

**Flatness alternative.** Fix a universal aperture \(A_{\rm flat}\ge1\) with \(\eta A_{\rm flat}>10\). AS Lemma 3.1 applied to the convex envelope on \(Q/3\), rescaled by \(9\,4^{1/d}\), gives a universal positive lower bound \(c_0\) on \(\partial(Q/3)\), unless the envelope has size at least \(c r^{2-2/d}\) away from a central slab of width \(r/3\), provided its normalized subgradient density is at least \(1/4\) in every sufficiently fine triadic cell and it touches zero centrally. More explicitly, in the second alternative take \(y=(2r/3)e\) and \(s=r/6\); the ball \(\overline B_s(y)\) lies outside that slab for small \(r\) (and the expanded test ball lies in \(Q\)). The central zero is a contact at opening zero. The dip estimate gives a point in the ball with value at most \(CA_{\rm flat} r^2/36\), contradicting \(cr^{2-2/d}\) for small \(r\). Take \(s_0=r/6\) triadic and the central partition depth sufficiently fine. Then the first alternative holds with \(c_0>0\) and these finitely many flat tests (T). The rescaling of the convex envelope multiplies its slope density by 4, so the AS normalization is exactly met. Its minimum remains zero in the central cell.

## 4. Common shrinking-contact chain

Here are full details of the counting mechanism. Partition a cube \(V\) of side \(l\), deep inside \(Q\), into atoms of side \(\theta l\), \(\theta=3^{-n}\), for a fixed universal \(n\). Suppose there is one contact of opening \(A\ge k\), and all tests at openings \(m_1^jA\), \(0\le j\le k_0\), and lengths \(s=\theta l,\ 3^{-i}l/27\) for \(1\le i\le n\) hold.

If a parent cube of side \(3t\) has a contact \(z\) of opening \(B=m_1^jA\), let a child have side \(t\) and center \(y\). The dip estimate at \(s=t/27\) supplies \(z_1\) in its center ball with \(w(z_1)-\pi(z_1)\le CBt^2\). Here \(|z-y|\le2\sqrt d\,t\le D t/27\), and all dilated balls stay in \(Q\) when \(l\) is small as chosen below. Minimize
\[
w(x)-\pi(x)+\tfrac12(m_1-1)B|x-y'|^2,
\qquad |y'-y|\le t/27,
\]
over \(\overline Q\). Outside the child its value is at least \((m_1-1)Bt^2(1/2-1/27)^2/2\); at \(z_1\) it is at most \(CBt^2+(m_1-1)Bt^2(2/27)^2/2\). Their difference is strictly positive if the universal \(m_1>1\) is chosen large. Therefore every minimum is strictly inside the child, a global contact of opening \(m_1B\). As \(y'\) varies, the new affine supporting slopes contain a ball of radius \((m_1-1)Bt/27\). In one atom of side \(\theta l\) their diameter is at most \(C_1m_1B\theta l\) by the slope spread estimate with the atom tests. Covering the slope ball requires at least \(\delta_*(t/(\theta l))^d\) atoms, with
\[
\delta_* = \min(1/2,[(m_1-1)/(27C_1m_1)]^d)>0.
\]
For any opening \(B\), the maximal closed triadic subcubes with no contact have disjoint interiors and each has a parent with a contact. They cover every contact-free atom without covering any atom containing a contact of opening \(B\). The preceding argument in each maximal cube newly covers a \(\delta_*\)-fraction of its atoms. Contacts persist when opening is enlarged; hence the fraction of atom interiors whose closed atom has no contact decreases by at least factor \(1-\delta_*\) at each enlargement. Choose \(k_0\) so \((1-\delta_*)^{k_0}<1/4\).

Take universal \(\theta\) small enough that \(\theta^{-3/4}\ge m_1^{k_0}\). Put \(l_i=l_0\theta^i\), \(A_i=l_i^{-3/4}\). Suppose two nonnegative opposite-sign supersolutions start at zeros in the central cube of side \(l_0\), and their sum is at least \(c_1>0\) on \(Q/3\). If both have a contact of opening \(A_i\) in a common closed cube \(V_i\), more than 3/4 of its atoms contain a contact for each sign at opening \(A_{i+1}\). There is a common atom \(V_{i+1}\). Every stage uses only universal lengths relative to \(l_i\). Require also tests at \((l_i,A_{i+1})\).

Let \(x_i,p_i\) be contacts and paraboloid gradients, choosing \(p_0=0\). Converting both neighboring contacts to the small-scale opening \(A_{i+1}\) preserves their gradients. Applying slope spread on \(V_i\) and subtracting the \(A_{i+1}x_i\) term gives
\[
|p_{i+1}-p_i|\le C A_{i+1}l_i\le C_\theta l_i^{1/4}.
\]
The paraboloid at the new contact gives
\(w(x_{i+1})\le w(x_i)+C|p_{i+1}|l_i+C A_{i+1}l_i^2\).
Summing these geometric series yields uniformly for all \(i\)
\[
|p_i|\le C l_0^{1/4},\qquad 0\le w(x_i)\le C l_0^{5/4}.
\]
Choose \(l_0\) small depending only on \(d,L,c_1\), so all expanded test neighborhoods of stage cubes lie inside \(Q\), and the cube \(D_J\) of side \(9l_J\) concentric with \(V_J\) lies in \(Q/3\). This is possible since all stage cubes lie in the initial central cube and the maximum expanded radius is a fixed multiple of \(l_0\).

At the last stage impose \(\mu(D_J,G^\sigma_{M,T}[0])^{1/d}\le A_J\). Subtract the affine tangent and the quadratic \(k|x-x_\sigma|^2/2\) from the two functions, obtaining \(W_\sigma\) supersolutions of their centered operators, with \(W_\sigma(x_\sigma)=0\), \(W_\sigma\ge-C(A_J+k)l_J^2\), and \(W_++W_-\ge c_1/2\) on \(D_J\). The latter follows by subtracting the preceding uniform value and gradient bounds, plus \(k l_J^2\); \(l_0\) was chosen universally small.

Let \(z_\sigma\) be the two Dirichlet solutions with boundary values \(W_\sigma\), and \(v_\sigma\) the solutions with zero boundary. Opposite operators are dual, so \(v_++v_-=0\) and comparison gives \(z_++z_-\ge c_1/2\). The AS boundary-minimum inequality gives \(|v_\sigma|\le C A_J l_J^2\), by both signs. Comparison also gives \(z_\sigma\le W_\sigma\). The differences \(z_\sigma-v_\sigma+C(A_J+k)l_J^2\) are nonnegative and belong to the homogeneous Pucci class with ratio \(\Lambda\) by the standard difference-of-solutions viscosity inequality. At their respective contact points in \(V_J\) they are bounded above by \(C(A_J+k)l_J^2\). Applying the Pucci Harnack inequality once on the last cube gives at its center a bound \(C(d,\Lambda)(A_J+k)l_J^2\). Adding and using the cancellation of \(v_\sigma\) gives
\[
c_1/2\le C(d,\Lambda)l_J^{5/4}.
\]
This is impossible for sufficiently large \(J=J(d,L,\Lambda)\). Nothing in the earlier chain depends on \(J\).

## 5. Induction: the coefficient exponent is universal

We prove
\[
E\mu(Q_m,G^\sigma_{M,T_m(M)}[k])^2\le1,
\quad T_m(M)=\rho(1+|M|)3^{-\gamma(m-m_0)_+},
\tag{H}
\]
for all matrices and signs, \(m\ge m_*\), with universal \(k>0,\gamma\in(0,1/8]\). The small \(\rho\) and two integers \(m_*\le m_0\) may depend on \(\Lambda,K_0\).

Parameter order is important.

1. Fix the dip and slope constants, \(A_{\rm flat}\), the flat-test length and lower bound \(c_0\); fix the counting constants and \(\theta\).
2. Choose \(k\) universally small enough so \(kd<c_0/2\) and \(C_d C_1^d k^d<1/8\). Set \(c_1=c_0/2\). Choose the initial triadic length \(l_0\) sufficiently small for the chain geometry and for the failure-probability budget in the next paragraph. Fix the central partition length \(t_0=3^{-n_0}\le l_0\) sufficiently small for the flatness test.
3. Choose the plateau tolerance and depth \(n_1\), and plateau length \(\ell\) as below. Choose \(\gamma\) as small as needed for the universal flat-test subdivision, with \(3^{\gamma\ell}\le2\), \(\gamma\le1/8\). These choices do not involve \(J,\Lambda\).
4. Only now choose the finite terminal depth \(J\) using microscopic Harnack. Choose \(\rho\) so all finitely many matrix shifts in the tests satisfy \(\rho |AH-kI|\le1\); include the initialization shift set \(k(H-I)\), if needed.
5. With these choices made, select the initialization scale geometry and the finite integers \(m_*,m_0\) as described below. In particular all microscopic centers and side exponents are valid.

### 5.1 Test budget

Assume (H) for all earlier scales \(m_*\le i<m\), and put \(T=T_m(M)\). For a tested rescaled cube of side \(s'=3^{-k'}<1\) within \(Q_j\), \(m-\ell\le j\le m\), and shifted matrix \(N=M+\sigma T H'\), the bound on \(\rho H'\) gives \(1+|N|\le2(1+|M|)\). The earlier index \(j-k'<m\), together with scaling and monotonicity, gives
\[
E\mu(V,G^\sigma_{N,T}[0])^2
\le (T_{j-k'}(N)/T_m(M))^{2d}
\le (4(s')^{-\gamma})^{2d}.
\tag{B}
\]
The positive-part formula in (H) works even if the earlier scale is in the onset plateau. The relation also holds for the centered terminal test with \(N=M\).

All possible stage-\(i\) test cubes for all possible nested chains lie on fixed grids in \(Q\), with side and spacing bounded below by a universal multiple of \(l_i\). There are at most \(C l_i^{-d}\) such cubes at that stage, including all finite matrix types, both signs, and all candidate terminal centers. Thresholds for \(\mu^{1/d}\) are at least \(c A_i\). Markov's inequality and (B) give total failure probability at stage \(i\) at most
\[
C l_i^{-d-2d\gamma} A_i^{-2d}
\le C l_i^{d/4}.
\]
Sum over all \(i\ge0\); the tail is bounded by \(C l_0^{d/4}/(1-\theta^{d/4})\), independently of terminal depth. Choose \(l_0\) to make it less than \(1/16\). The constants are bounded uniformly for \(0<\gamma\le1/8\), so this choice is not circular.

For each of the finitely many flat-test cubes of side \(s'\), subdivide it into \(3^{dn'}\) subcubes, all at previous scales. By (B), if \((3^{n'}/s')^\gamma\le3/2\), each subcube has first moment at most \(6^d\) and second moment at most \(6^{2d}\). The normalized \(\mu\) of the large cube is at most their mean. Independence of nonneighboring microscopic cubes and a bounded neighbor count give variance of that mean at most \(C_d6^{2d}3^{-dn'}\); choose \(n'\) first large enough for the Chebyshev union bound across the finite flat tests and both signs. Their threshold is \((\eta A_{\rm flat})^d>10^d\), so Chebyshev makes total failure at most \(1/16\). Reduce \(\gamma\) after this choice. Thus all needed tests hold with probability greater than \(3/4\), for each fixed \(M,T,j\).

### 5.2 Start and lattice bookkeeping

For \(T=\rho(1+|M|)\), (I) gives uniformly in \(M\) exponentially decaying second moments for the finitely many centered shifts of every fixed rescaled length. Divide \(Q\) into triadic cells of side \(r_0\); discard cells whose expanded slope-test neighborhoods meet the boundary. The discarded volume is \(O_d(D r_0)\). The deterministic \(\mu\) bound of AS, with data depending on \(\rho,\Lambda,K_0\), bounds their total subgradient contribution by at most \(1/8\) when \(r_0\) is small enough. On all other cells, the tests at \((r_0,k)\) hold with probability tending to one as the microscopic side scale increases, uniformly in \(M\), by (I) and a finite union bound. The slopes of contacts of the convex envelope then have diameter \(C_1kr_0\), so their total subgradient measure is at most \(C_d C_1^d k^d<1/8\). Subgradient images off contacts and on partition faces have zero measure by AS. Hence \(\mu\le1/4\) with probability tending to one. Deterministic boundedness yields \(E\mu^2\le1/2\) for all \(m\ge m_*\) at this fixed T once \(m_*\) is large.

All lengths in the tests are negative integer powers of 3 up to fixed factors that are themselves powers of 3: choose \(b,s_0,t_0,r_0,l_0,\theta\) triadically. Neighborhoods are merely spatial extent, not test lengths. Test centers are on their side-length/3 grids; tree-chain atom centers are on compatible triadic grids, and the terminal side \(9l_J\) is triadic. Dividing a triadic test cube into an odd number per direction preserves integer microscopic centers when its child side exponent is positive. Let \(K_*\) dominate every length/grid depth and all subdivision depths, including the flat variance subdivisions and initialization. Choose \(m_*\) large enough for initialization and integer centers, and choose \(m_0-m_*>\ell+K_*+2\). This gives every earlier-scale application in (B) a valid exponent \(\ge m_*\), with microscopic center integer and cube side larger than the unit dependence range. For \(m_*\le m\le m_0\), the initialization directly establishes (H).

### 5.3 Plateau and contradiction

If (H) first fails at some \(m>m_0\), fix its matrix and the bad sign. Set T=T_m(M) and define, at this fixed T and k, \(a_\sigma(j)=(E\mu(Q_j,G^\sigma[k]))^2\) and \(b_\sigma(j)=E\mu(Q_j,G^\sigma[k])^2\). The four functions are nonincreasing, bounded below by a universal \(c k^{2d}>0\) (§2), and at \(m-\ell\) bounded above by \(2^{2d}\) by scale monotonicity and (H). In the bad sign \(b_\sigma(j)>1\) up through \(j=m\). Choose \(n_1>n_0\) and \(\delta>0\). Partition a plateau of sufficient length \(\ell\) into blocks of length \(n_1\). If one of the four functions drops by more than factor \(1+\delta\) in each block, their product drops by more than that factor in each block, eventually below the fourth power of its known positive lower bound. Thus there is a block ending at j on which all four vary by factors at most \(1+\delta\). Using (II) with \(j-n_1\) and \(j-n_0\) gives
\[
b_\sigma(j-n_0)
\le(1+\delta)a_\sigma(j)+C3^{-(n_1-n_0)d/2}(1+\delta)b_\sigma(j-n_0).
\]
For any prescribed small universal \(\delta_0\), take \(\delta\) sufficiently small, then \(n_1-n_0\) sufficiently large; rearranging gives \(b_\sigma(j-n_0)\le(1+\delta_0)a_\sigma(j)\). All these choices are universal, and \(\ell\) is chosen after them, before \(\gamma\).

Put \(A=\sqrt{a_\sigma(j)}\) separately for each sign. After rescaling \(Q_j\) to \(Q\), for every triadic partition cube \(V\) of side \(t_0\) (and for Q), stationarity, monotonicity and the last inequality give \(E\mu(V)\ge A\) and \(E\mu(V)^2\le(1+\delta_0)A^2\). Hence \(E(\mu(V)-A)^2\le\delta_0 A^2\). Take \(\varepsilon_1<t_0^d/12\) and \(\delta_0\) so small that the Chebyshev union bound for all cells, Q and both signs is less than 1/4. The resulting event has \(\mu(Q)\ge(1-\varepsilon_1)A\) and \(\mu(V)\le(1+\varepsilon_1)A\) everywhere in this finite partition. At the deterministic plateau index j, the test event from §5.1 has probability greater than 3/4 as well, so the events intersect. No uniform probability over an uncountable matrix grid is needed in this induction.

For each sign choose a supersolution whose total convex-envelope slope measure is at least \((1-2\varepsilon_1)A\). Restricting to each partition cell preserves its supporting slopes, so its measure in that cell is at most \((1+\varepsilon_1)A|V|\). The partition faces have no slope image measure; subadditivity of measure and the total lower bound consequently give
\[
|\partial\Gamma_w(V)|\ge A|V|-3\varepsilon_1 A\ge 3A|V|/4.
\]
Each central cell must contain a contact. Subtract its support plane, obtaining opposite-sign nonnegative supersolutions with central zeros. For the bad sign \(A^2\ge1/(1+\delta_0)\), so the actual slope density is at least 1/4 everywhere in the partition. By flatness, the bad function is at least \(c_0\) on \(\partial(Q/3)\). The other is nonnegative. Subtracting \(k|x|^2/2\) from both and comparing one minus the other for the centered dual operators gives \(u_++u_-\ge c_0-kd\ge c_1\) throughout \(Q/3\). But the common chain of §4 forbids this on the same realization of all required tests. Contradiction. This proves (H) for every m, with universal gamma.

## 6. Consequence: quantitative centered decay and concentration

By scale equality at shift zero and (H), with constants absorbing the finite onset,
\[
E Z_j(M,\sigma)\le C3^{-d\gamma j},\quad
Z_j=(1+|M|)^{-d}\mu(Q_j,\sigma(F(M+\sigma\cdot,y)-\bar F(M))).
\tag{D}
\]
The random variable \(Z_j\) is nonnegative and uniformly bounded by a constant depending on the microscopic data. Let \(q\in(0,d)\), \(a'=(d-q)/(2d)\), \(\beta=\gamma(d-q)/4\). Triadically subdivide \(Q_j\) into \(N_j=3^{d(j-\lfloor a'j\rfloor)}\) cells of side \(3^{\lfloor a'j\rfloor}\). By subadditivity \(Z_j\) is bounded by their mean. Color the cells by residues modulo 3 in each coordinate so all cells in one class have separation greater than the unit range; the source finite-range condition gives joint independence of the class (using a union of earlier cells at each induction step). For bounded nonnegative Y, \(E\exp(Y)\le1+C E Y\). Apply exponential Markov and Hölder across classes at a fixed exponential parameter to obtain
\[
\Pr[Z_j>C3^{-\beta j}]
\le C\exp(-cN_j3^{-\beta j}+C N_j3^{-d\gamma\lfloor a'j\rfloor})
\le C\exp(-c3^{qj}).
\tag{C}
\]
Indeed \(d\gamma a'=2\beta\) and \(d(1-a')-\beta\ge q\). All the powers here use only d,L,q. Small j are absorbed in the prefactors.

## 7. Independent deterministic transfer with heterogeneous boundary barriers

The following reconstructs the modified AS Proposition 6.2 rather than relying on a global heterogeneous Hölder exponent. The exact source proof (arXiv:1306.5340, pp. 31–34) uses a globally stated bound (6.7); only cross-boundary control and constant-coefficient quadratic expansions enter the power.

For a smooth bounded domain there is a uniform exterior tangent ball of radius \(2r>0\) at each boundary point z, with outward direction e. Using its concentric-in-direction half-radius tangent ball centered \(c=z+re\), every \(x\in\overline U\) satisfies \(|x-c|^2-r^2\ge|x-z|^2/2\). Let \(B_z(x)=r^{-a_0}-|x-c|^{-a_0}\), with \(a_0+1>\Lambda(d-1)\). On the bounded domain its Pucci-lower value is strictly positive, since its radial Hessian eigenvalue is negative and dominates the worst tangential positive eigenvalues. Also \(c'|x-z|^2\le B_z(x)\le C'|x-z|\) by the exterior-ball inequality and boundedness. For \(0<\delta\le1\), the functions \(g(z)\pm C(\delta+B_z/\delta)\) are super/subsolutions with the required boundary comparison, using \(\operatorname{Lip}(g)|x-z|\le C(\delta+|x-z|^2/\delta)\) and bounded forcing. Comparison and minimizing at \(\delta\asymp|x-z|^{1/2}\) give
\[
|u_\varepsilon(x)-g(z)|+|u(x)-g(z)|\le C |x-z|^{1/2}.
\tag{E}
\]
Here and below all constants in this deterministic transfer may depend on \(\Lambda\); only exponents must not.

Let \(v=u_\varepsilon\), and assume \(E=\max(u-v)>0\). A fixed normalization in the dependent variable allows \(U\subset B_1\) after scale adjustment and \(0<E\le1\); the transformed operator has the same ratio and prefactors absorb the normalization. Perturb v to the solution v' of the same boundary problem with forcing \(f+\nu E\), for small fixed \(\nu>0\). By comparison with a suitable positive multiple of \(E(1-|x|^2)\) (or with a larger containing-ball paraboloid), \(0\le v'-v\le C\nu E\), so \(\max(u-v')\ge E/2\). The bound (E) applies to v' as well. Taking the closest boundary point to whichever of x,y has smaller boundary distance gives
\[
|u(x)-v'(y)|\le C\operatorname{dist}(\{x,y\},\partial U)^\sigma+C|x-y|^\sigma
\]
for every \(0<\sigma\le1/2\).

Take \(\sigma\) to be the minimum of 1/2 and the constant-coefficient \(W^{2,\sigma}/W^{3,\sigma}\) exponent for \(\bar F/a\) (the AS Remark 6.3 estimates). It depends only on d,L. Set \(\delta=c E^{(2-\sigma)/\sigma}\), with c small, and maximize
\[
\Phi=u(x)-v'(y)-|x-y|^2/(2\delta)-p\cdot x-q\cdot y
\]
over \(\overline U^2\) for all \(|p|,|q|\le c' E\). Its maximum is at least \(E/4\) at an initial diagonal test point. Young's inequality and the cross-boundary bound, with c,c' sufficiently small, force every maximizing pair to satisfy
\[
\operatorname{dist}(\{x,y\},\partial U)\ge c'' E^{1/\sigma},\qquad
|x-y|\le C\sqrt{\delta}\le C\sqrt c,E^{3/2}.
\tag{F}
\]
The second bound follows from bounded solution/tilt values and the penalty; \(\sigma\le1/2\). Choose the coefficient c small also relative to the forcing perturbation so \(|f(x)-f(y)|\le \nu E/8\) at any maximizing pair. All such pairs remain an interior compact set (take weak inequalities after a smaller interior margin).

AS Lemma 6.1 controls the Lebesgue measure of the tilt image for maximizing pairs by \((2K+C(d,\Lambda)/\delta)^{2d}\) times the pair-set measure; this introduces only a constant, not a new microscopic exponent. The tilt ball has measure \(c E^{2d}\), so the pair-set measure is at least \(c\delta^{2d}E^{2d}=cE^{4d/\sigma}\). Its projection onto the x-coordinate retains at least a fixed multiple of that measure, since U is bounded. AS Remark 6.3 says that the complement of points having a quadratic expansion of u with Hessian norm at most t and cubic error at most \(t|z|^3/6\) has measure at most \(Ct^{-\sigma}\), using only the constant effective equation. Thus for \(t\ge CE^{-4d/\sigma^2}\) there is a maximizing pair \((x_1,y_1)\) with such an expansion, with gradient \(\xi\) and Hessian A. The viscosity equation evaluated by the two local touching cubic expansions gives \(\bar F(A)=f(x_1)\).

Let z=y-y_1. Evaluate the same doubled maximum at \((x_1+z,y_1+z)\). This is legitimate whenever \(|z|\) is smaller than the interior margin in (F); the quadratic penalty is unchanged. It implies the local touching inequality
\[
v'(y)-v'(y_1)\ge (\xi-p-q)\cdot z+\tfrac12z^TAz-\tfrac16 t|z|^3.
\tag{G}
\]
Only this local version is needed. In particular no assertion that x_1+z is in U for every y in U is necessary.

Choose a symmetric matrix \(A_*\succeq A\) with entries in \(h\mathbb Z\) and \(\lVert A_*-A\rVert\le C_d h\) (round entries to the grid, then add \(d h I\)). Define locally
\[
W(y)=v'(y)-v'(y_1)-(\xi-p-q)\cdot z
-\tfrac12 z^T(A-\nu_0 E I)z+\tfrac16t|z|^3.
\]
By (G), \(W(y_1)=0\) and \(W(y)\ge\nu_0 E|z|^2/2\) locally. Choose \(\nu_0>0\) sufficiently small depending on the allowable microscopic constants. Uniform ellipticity implies, in the viscosity sense,
\[
F(A_*+D^2W,y/\varepsilon)
\ge f(y)+\nu E-C_{d,\Lambda}(h+\nu_0 E+t|z|).
\]
On a local cube within \(|z|\le c E/(t+1)\), for small c, large enough lower bound on E/h and the choice of \(\nu_0\), the right-hand side is at least \(f(x_1)+\nu E/2\). Here the forcing difference is bounded by (F) and \(\operatorname{Lip}(f)|z|\); the strict retained margin is important. Also \(\bar F(A_*)\le\bar F(A)=f(x_1)\). Thus W is a supersolution of the centered shifted microscopic equation on the cube.

Set the deterministic exponent \(\kappa_1=(1+4d/\sigma^2)^{-1}\) (or a smaller positive value) and \(t=h^{\kappa_1-1}\). For \(E\ge K h^{\kappa_1}\) with large fixed K, the required \(t\ge CE^{-4d/\sigma^2}\) is met and \((t+1)h\ll E\). Moreover \(h\ll E^{1/\sigma}\) for h sufficiently small, since \(\kappa_1<\sigma\). Both smallness inequalities follow directly from these powers; the first inequality involving the interior margin is the direction required (not the reversed \(h\ge C E^{1/\sigma}\) expression printed in the source at (6.16)). Choose a center \(y_*\) on \(\varepsilon\mathbb Z^d\) nearest \(y_1\), assuming \(\varepsilon\le h\); each coordinate displacement is at most \(h/2\). The cube \(Q_*\) of side \(2h\) centered at \(y_*\) is contained both in the interior neighborhood where (G) is valid and the forcing neighborhood. The distance from \(y_1\) to its boundary is at least h/2. Applying AS Lemma 2.1 to W gives
\[
\mu(Q_*,F(A_*+\cdot,y/\varepsilon)-\bar F(A_*))\ge c E^d,
\quad |A_*|\le C h^{\kappa_1-1}.
\tag{T2}
\]
This establishes the deterministic transfer with effective-only exponent. The opposite sign of u-v follows by replacing \((F,\bar F,u,v,f,g)\) with their dual negatives.

## 8. Final exponents

Take \(q=(p+d)/2\), \(\beta=\gamma(d-q)/4\), \(\delta_1=\beta/(4d)=\gamma(d-p)/(32d)\), and let m be the largest nonnegative integer with \(3^{(1+\delta_1)m}\le\varepsilon^{-1}\). Put \(h=\varepsilon 3^m/2\). For small epsilon, m large, \(h\ge\varepsilon\), and \(h\asymp 3^{-\delta_1 m}\asymp\varepsilon^{\delta_1/(1+\delta_1)}\).

The microscopic cube of (T2) has side \(3^m\) and integer center because \(y_*\in\varepsilon\mathbb Z^d\). The number of possible centers and rounded matrices is bounded by a fixed polynomial in \(\varepsilon^{-1},h^{-1}\), hence by \(\exp(Cm)\). Union bound (C) across them and both signs gives outside probability \(C\exp(-c3^{qm})\) the bound
\[
\mu(Q_*)\le C(1+|A_*|)^d3^{-\beta m}
\le C3^{-3\beta m/4}.
\]
In view of (T2) the error is bounded by
\(C[h^{\kappa_1}+3^{-3\beta m/(4d)}]\).
Both terms are at most \(C\varepsilon^\alpha\) for
\[
\alpha=\frac{\min(\kappa_1,1)\gamma(d-p)}{32d(1+\delta_1)}.
\]
This is at least \(c(d,L)(d-p)\). Finally \(q-p-p\delta_1=(d-p)(1/2-p\gamma/(32d))>0\), so \(q/(1+\delta_1)>p\), and \(C\exp(-c3^{qm})\le C'\exp(-\varepsilon^{-p})\) upon absorbing the finite remaining range. This proves the full claimed nonlinear fixed-p theorem in \(d\ge2\). In \(d=1\) the source's scalar inversion reduces directly to independent-cell integration: the inverse of F in the Hessian is 1-Lipschitz, so freezing f on microscopic unit cells costs \(O(\varepsilon)\); coloring cells into three separated classes, Hoeffding and a union bound over partial sums give size \(O(\varepsilon^{(1-p)/2})\) for the primitive of the centered field with the stipulated exceptional probability. Integrate once more and adjust the affine boundary constants. The effective inverse equals the stationary-phase average of the scalar inverses, either by the ergodic theorem or by identifying the resulting qualitative limit.

## 9. Remaining boundaries and prior comparisons

* The proof is scoped to the precise elliptic finite-range setting in AS Theorem 1.2. It establishes the dependence requested in §7.2 for each fixed tail parameter.
* No microscopic-ratio-independent prefactor, random onset scale uniform in ratio, optimal exponent, degenerate limit, or end-to-end Lean proof follows from this audit.
* Armstrong and Lin, arXiv:1602.03813, prove optimal approximate-corrector rates for linear uniformly elliptic equations under their stronger product-structure assumption (P3); their stochastic moment exponent depends on microscopic ellipticity. This is relevant prior work, not a replacement for the present fully nonlinear finite-range assertion. Armstrong–Smart arXiv:1208.4570 treats effective ellipticity under moment conditions but is qualitative in the stochastic homogenization component, not the above fixed-tail rate.
* The original R186 manuscript's additive IID forcing lower bound correctly rules out the literal stronger claim of one exponent independent also of p: its moderate-deviation argument gives \(\alpha\le(d-p)/2\) even at effective ratio 1. That is separate from the fixed-p affirmative theorem.
* The present proof is an independent mathematical reconstruction/audit of the existing manuscript. It does not claim a new separate discovery or external referee confirmation. Targeted prior-source searches did not identify a theorem exactly matching the nonlinear conclusion, but priority is not certified.

## 10. Formal verification and scope

The fresh file `R186TransferArithmetic.lean` proves five exact real-number statements: `transfer_exponent` verifies the deterministic scale identity and the strict exponent comparison; `cell_exponents` verifies the concentration partition powers; `plateau_rearrange` verifies the quantitative plateau inequality; `partition_mass` verifies the local-mass extraction inequality; and `retained_margin` verifies the strictly retained forcing margin. Strict Lean 4.29.0-rc4 compilation passed, with each endpoint reporting only the standard axioms propext, Classical.choice and Quot.sound. The preceding original six bookkeeping declarations and the previously archived finite concentration results remain separate and retain their own replay receipts. These checks do not verify the underlying viscosity PDE, stochastic integrals and expectations, Monge–Ampère geometry, or the complete induction in Lean. Sections 1–9 are a written proof relying on the specified established analytic inputs.

## References

1. S. N. Armstrong and C. K. Smart, *Quantitative stochastic homogenization of elliptic equations in nondivergence form*, Arch. Ration. Mech. Anal. **214** (2014), 867–911. [arXiv:1306.5340](https://arxiv.org/pdf/1306.5340).
2. S. N. Armstrong and J. Lin, *Optimal quantitative estimates in stochastic homogenization for elliptic equations in nondivergence form*, [arXiv:1602.03813](https://arxiv.org/pdf/1602.03813).
3. S. N. Armstrong and C. K. Smart, *Regularity and stochastic homogenization of fully nonlinear equations without uniform ellipticity*, Ann. Probab. **42** (2014), 2558–2594. [arXiv:1208.4570](https://arxiv.org/abs/1208.4570).

**Sources checked directly:** https://arxiv.org/pdf/1306.5340 (Lemmas 2.1, 2.4–2.7, 3.1, 4.2, 6.1; Theorem 2.9 and §2.7; Prop.6.2 and Remark 6.3; §7.2); https://arxiv.org/pdf/1602.03813 and https://arxiv.org/abs/1208.4570.

**AI assistance.** I relied heavily on AI tools to write and revise this manuscript, explore proof strategies, check arguments, and prepare verification materials. I directed the research and take responsibility for the claims in this manuscript.
