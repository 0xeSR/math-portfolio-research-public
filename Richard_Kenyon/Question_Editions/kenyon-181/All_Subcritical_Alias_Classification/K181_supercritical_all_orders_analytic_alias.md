# K181 — structural all-fixed-derivative Gaussian-polynomial aliases at arbitrary polynomial q on the compact supercritical activity range

**Scope:** We generalize the preceding cubic alias estimate to **every fixed derivative order** (except genuinely singular target curves, for which only order zero is asserted as in source), every polynomial denominator q, arbitrary detuning, compact supercritical activity 1≤A≤A_max<∞, with unrestricted exact near-zero factors. The cost is keeping at most O(n^δ) individual radial-near factors for ANY chosen fixed 0<δ<1/4, not O(1). All other terms are explicit finite signed aliases of Gaussian-polynomial kernels plus elementary radial polynomials. The number of modes, frequencies, and fixed-degree expansion terms is polynomial in n; no determinant evaluator or unknown limiting function appears in the criterion. This is a computable necessary-and-sufficient criterion for each source normalized derivative, hence for their simultaneous validity on this range (tested at every fixed order). Combined with the separate subcritical entropy criterion, it covers the entire compact positive activity range with polynomial q and arbitrary p and detuning. It is less elementary to evaluate than the scalar unique-ray rate criteria. It does not claim classification of unbounded activity A or superpolynomial q. Source: Kenyon–Wilson arXiv:math/0111199v4, §4.2 before Lemma 1. No principal Lean formalization or exhaustive priority claim.

## 1. Notation and explicit formula

Use the standard b,m,n compact and comparable ranges, β=nb/[m(1−b)], ε=2π²nb/[m²(1−b)²], g=√ε, h=q^(3/2)g, α=π√(q/ε)(β−p/q), positive reduced p/q, L=log A∈[0,L_max], a=√L, η=(−1)^(τq+σp). Assume q≤n^C for fixed finite C. Set
    Z products factors z_k=(−1)^τ A exp G(k),
    G(k)=−n log[(1−b exp(2π i k/m))/(1−b)],
    x'=gk,
    S_l=h(qn)^(-l)(c∂_c)^l log|Z_στ|,
    I_l=∫_R ∂_B^l log|1−η exp(B−x²+2iαx)| dx, B=qL.
If some exact factor z_k=1, the source log determinant is not finite and its ordinary asymptotic cannot hold at that n; assume Z≠0 for the formula. The target is nonsingular for l≥1, and its integral exists at real singularities for l=0.

Fix arbitrarily small δ∈(0,1/4), set d=g n^δ (radial buffer), and retain exact exceptional mesh nodes
    E = { k : ||gk|−a|≤4d }
in the original centered shifted grid. Its cardinality is O(n^δ+1) independent of q, with possible overlap if a≈0. Let
    J=ceil((log n)^2/[d(a+d)]),
    r(t)=L−t², χ(t)=+1 for r(t)>0, −1 otherwise.

Expand the exact analytic exponent G(k) to sufficiently high FIXED order D in θ=2π k/m at zero, removing the exactly quadratic and linear parts. Write P_n(t) for the remaining Taylor polynomial (degrees 3,...,D), with t=g k, so G(k)=−t²+i2πβ k+P_n(t)+remainder. This is entirely explicit: Taylor coefficients can be obtained by differentiating the geometric(b) logarithmic mgf, or by summing its convergent scalar series of b^j j^d. For any fixed D, coefficient of t^u is bounded by C_u n^(1−u/2), and actual P_n is complex with real even terms and imaginary odd terms. D may be chosen as a sufficiently large constant depending on C,l,δ, not on n.

Choose another sufficiently large fixed integer H (perturbation order), and define the following explicit piecewise polynomial-Gaussian kernels:
    R_l(t)=1_{r(t)>0}·[r(t)+Re P_n(t) if l=0; 1 if l=1; 0 otherwise],
    F_(j,l)(t) =
        (−χ(t))^l j^(l−1) exp(−j|r(t)|)
          Σ_{u=0}^H (j[-χ(t) Re P_n(t)+i Im P_n(t)])^u/u!,
        1≤j≤J.
The definitions at the two radial roots are immaterial for the Fourier transforms. Let w=n^(−B0) with a sufficiently large fixed constant B0, and use the normalized triangular convolution kernel
    K_w(t)=w^(−1)(1−|t|/w)_+,  Khat_w(ξ)=sinc²(π w ξ),
where Fourier convention is e^(−2πiξt) and sinc(x)=sin(x)/x. Write a tilde for convolution by K_w.

For each exceptional k compute the exact individual normalized (in log A) derivative
    D_l(k)=(A∂_A)^l log|1−z_k|,
and its explicit model comparison at the same node
    B_l(k)=Rtilde_l(gk) − Re Σ_{j=1}^J (−1)^(τj) exp(2π i jβ k) Ftilde_(j,l)(gk).
Define E_l=h q^(−l) Σ_{k∈E}(D_l(k)−B_l(k)). This is the ENTIRE exceptional-factor correction; their magnitude is not assumed bounded or small. Only these O(n^δ) nodes require evaluating the original factor G(k). Their individual derivatives are elementary finite rational functions of z_k for l≥1 (−Re Li_(1−l)(z_k)), and log moduli for l=0.

Then with a sufficiently large fixed N0 and V=n^N0 we have the absolute uniform asymptotic

    S_l = E_l + q^(3/2−l) [
            Σ_{v∈Z, |v|≤V} (−1)^(σv) Khat_w(v/g) Rhat_l(v/g)
          − Re Σ_{j=1}^J (−1)^(τj)
                      Σ_{v∈Z, |v−jβ|≤V} (−1)^(σv)
                         Khat_w((v−jβ)/g) Fhat_(j,l)((v−jβ)/g)
           ] + o(1).                                         (1)

Consequently the expression before +o(1), minus the ordinary normalized target I_l, tends to zero **if and only if** the source derivative approximation is valid. Testing this for each fixed l gives a necessary-and-sufficient criterion for simultaneous source-allowed derivatives. The target itself can be evaluated by the explicit contour/polylog expressions (20),(21) of Kenyon–Wilson at nonsingular parameters and their logarithmic continuous extension. Formula (1) is not a simple one-dimensional rate window; signed arithmetic cancellations, radial and exact-near-root corrections are retained.

### Why the kernels are structural, not arbitrary numeric approximants

On |t|≤a and |t|>a, each F kernel is a finite polynomial times respectively exp(−jL+j t²) and exp(jL−j t²). Its Fourier transform is a finite linear combination of derivatives in ξ of the elementary Gaussian integrals
    e^(−jL)∫_{−a}^a exp(j t²−2πiξt)dt,
    e^(jL)∫_{|t|≥a} exp(−j t²−2πiξt)dt.
They are explicit by completing the square (erf/erfi), with moments from differentiation. Rhat_l is the elementary transform of a compactly supported polynomial. The same convolved kernels at the exceptional evaluations involve only finite Gaussian-polynomial integrals weighted by a triangular (piecewise affine) function over a finite interval. Convolution factors at every alias are the displayed sinc². There are O(n^δ) exceptional exact factors, J≤O(n^(1−2δ) log² n), and at most O(V) retained v per j; expansion degrees D,H are constants. Thus the formula replaces the original log product by a universal perturbative Gaussian alias expansion and a sparse explicit correction. No need to solve operator eigenvalues, enumerate webs, or reconstruct the original product on the remaining n−O(n^δ) nodes. For h→0,l=0 the sharper preceding cubic theorem gives O(1) exceptional factors and eliminates the selected radial target exactly.

## 2. Uniform cutoff and radial separation

The exact modulus estimate Re G(k)≤−c t² on the centered original mesh, with t=gk, follows from
    Re G(k)=−(n/2)log(1+2b[1−cos(2πk/m)]/(1−b)^2).
The exact factor and all fixed log derivatives outside central |t|≤T=√(L_T log n) are negligible after multiplying by h q^(−l), by Gaussian decay and elementary convergent series when |z_k|≤1/2. Choose L_T fixed sufficiently large depending on the eventual degrees and polynomial exponents. Extending the later Gaussian-polynomial kernels to all t outside this window will also be negligible: external Gaussian has e^(−j(t²−L))≤e^(−c t²) for large |t| and j≥1, with at most fixed polynomial t powers and polynomial n coefficients. We may first specify desired inverse powers and expansion degrees, then L_T; logarithmic T does not alter any strict inverse-power exponents in the estimates.

On the central window, Taylor's analytic remainder can be made O(n^(−M0)) for any desired fixed M0 by choosing D fixed large, since θ is O(√log n/sqrt n) and G has factor n. The exact departure δ_n(t)=G(k)+t²−2π iβ k satisfies Re δ_n=O(t^4/n) (parity) and |δ_n|≤C|t|³/sqrt n, and P_n satisfies the same bounds. The claims hold uniformly on this window.

On nonexceptional nodes, |r(t)|=||t|−a|(|t|+a)≥c d(a+d). To see this, outside a+4d the second factor is ≥a+4d, while inside a−4d (if nonempty) one has a≥4d and the second factor ≥a. Moreover t^4≤C(a^4+r²), whence
    |Re δ_n|/|r| ≤ C[a^4/(n d(a+d))+|r|/n] = o(1)
uniformly (a bounded, n d grows at least n^(1/2+δ), |r|≤O(log n)). Thus Gaussian and true radial signs coincide, and |r_true|=|L+Re G(k)|≥(1/2)|r|. The same is true for the Taylor radial approximation.

Since J≥log²n/[d(a+d)], logarithmic/derivative Fourier tails on retained nodes are superpolynomially negligible:
    h q^(−l) m Σ_{j>J} j^(l−1) exp(−c j d(a+d)) = o(1).
For proof, split the exponential in half at J and bound the remaining geometrically decaying polynomial sum by an inverse power of d(a+d), which is polynomial in n. In particular no assumption on the phase distance to singularities is made away from the explicitly excluded radial band. J=O(n^(1−2δ) log² n), since d≍n^(−1/2+δ).

## 3. Perturbative Gaussian-polynomial expansion

For a factor with r_true≠0, elementary geometric-log series gives the exact derivative value
    D_l(k) = (r_true)_+ if l=0, 1_{r_true>0} if l=1, 0 otherwise,
          minus Re Σ_{j≥1} (−1)^(τj) (−χ)^l j^(l−1)
                        exp(−j|r_true|+i j Im G(k)),
where χ=sgn(r_true) at this factor. If positive radial exponent, factor out the leading modulus before expanding the reciprocal, and conjugate the reciprocal's phase since a real part is taken. This yields exactly the factor (−χ)^l and the same positive phase as in the negative radial region. Differentiation is valid locally in A at each nonsingular factor; no derivatives of the masks are taken. On retained nodes χ=χ(t).

Using |r_true|=χ r_true, the residual exponential factors as
    exp(−j|r|+2π i jβ k) exp(j[−χ Re δ_n(t)+i Im δ_n(t)]).
Replacing δ_n by P_n costs arbitrarily small inverse powers in the total sum: each j≤J is polynomial, the true exponentially damped factor has modulus ≤1, and the ratio after replacement changes by exp(O(j n^−M0))−1. The radial polynomial error in the zeroth derivative is separately O(n^−M0) per node; first derivative sign is unchanged. Choose M0 sufficiently large after C,l; absolute total o(1) follows.

It remains to justify truncating the second exponential at FIXED polynomial order H, even for j as large as J. Since |P_n(t)|≤C|t|³/sqrt n and |t|³≤C(a³+|r|^(3/2)), for j≤J and |t|≤T,
    j|P_n(t)| ≤ u_n + v_n j|r|,
    u_n = O(n^−δ (log n)^2), v_n=O(n^−1/2 sqrt(log n)).
Indeed J a³/sqrt n≤C log²n a³/[sqrt n d(a+d)]+O(a³/sqrt n)≤C n^−δ log²n since a bounded; and |r|^(1/2)≤O(√log n) accounts for the second coefficient. With H fixed, the exponential Taylor remainder bounded by |z|^(H+1) exp(|z|)/(H+1)! then satisfies
    exp(−j|r|) · absolute remainder
       ≤ C_H (u_n^(H+1)+v_n^(H+1)) exp(−c j|r|).
Use v_n→0 and boundedness of x^(H+1)exp(−x/4) for x≥0. The right hand side is ≤n^(−δ(H+1)+o(1)). Multiplying by all remaining prefactors h q^(−l), m=O(n), Σ_{j≤J}j^(l−1) grows at most a fixed polynomial in n depending C,l. Choose H fixed sufficiently large depending C,l,δ, yielding absolute o(1). Consequently the retained grid derivative equals the unsmoothed R_l/F_(j,l) model up to total o(1) after scaling.

All estimates used actual damped exponents, not an undamped exponential power series at the radial roots; the latter would fail at large j. The buffer size d with arbitrary positive δ is what makes H genuinely fixed, not growing with n. It leaves only a sublinear, arbitrarily small power-sized exact-factor correction.

## 4. Structural convolution and Poisson aliases

Kernels F may jump at ±a, especially for odd l, and an unqualified absolute Fourier sum of the unsmoothed functions need not converge at radial-root grid coincidences. We remove this issue without changing any retained mesh values at the required accuracy by the explicitly chosen narrow triangular mollifier.

On the retained central grid, distance to each possible discontinuity exceeds 4d, whereas w=n^−B0≪d for large fixed B0. In the small w-neighborhood the piecewise formulas for each kernel have derivative bounded by a fixed polynomial in n: j≤J polynomial; P_n finite-degree coefficients polynomial and t=O(√log n); direct differentiation inserts a bounded number of factors and exp(−j|r|)≤1. Thus replacing kernels by their convolutions changes each retained sampled value by ≤w times that polynomial. Choose B0 large to overcome the total polynomial prefactors. All tail estimates persist because w≤1 and the Gaussian-polynomial bounds extend outside the central window. On exceptional nodes reinsertion of the smoothed model is corrected exactly by E_l. We may therefore sum over the whole shifted integer mesh, including all exceptional nodes in the smoothed approximation, and obtain absolute o(1) error to the actual log product plus corrections.

The Fourier transforms of the convolved kernels equal Khat_w times their known elementary transforms. The raw transform of each is bounded by its L¹ norm, uniformly by some fixed polynomial in n: piecewise polynomial terms have bounded-interval polynomial size and Gaussian times fixed polynomial tails for j≥1. For the radial term, a compactly supported finite polynomial gives the same. And
    |Khat_w(ξ)|≤min(1,C/(w² ξ²)).
It follows that Poisson sampled transforms converge absolutely. Ordinary periodization (continuous convolved kernels with rapidly decaying sampled tails) and the absolutely convergent Fourier series give exactly
    Σ_{k∈Z+σ/2} Rtilde_l(gk) = g^−1 Σ_{v∈Z}(−1)^(σv)Khat_w(v/g)Rhat_l(v/g),
    Σ_{k∈Z+σ/2} Ftilde_(j,l)(gk) exp(2π i jβ k)
       = g^−1 Σ_{v∈Z}(−1)^(σv)Khat_w((v−jβ)/g)Fhat_(j,l)((v−jβ)/g).
The first identity is periodic summation; for the second simply apply it to the modulated function. Fourier truncating tails |v−jβ|>V and |v|>V costs at most constant times
    polynomial(n) w^(−2) g²/V
per kernel, by sum of 1/(v−jβ)². Multiply by q^(3/2−l), sum the polynomial number J of kernels, and choose N0 sufficiently large to secure absolute o(1). This is a uniform argument for any detuning, since the lattice tail bound is translation-independent. Reinsert h q^(−l)/g=q^(3/2−l), and the c-independent original determinant prefactor is negligible (exponential despite polynomial q). Formula (1) follows.

This completes the analytical finite-alias characterization for compact supercritical activity, arbitrary polynomial q and fixed derivatives. All retained mode kernels are universal Gaussian-polynomial expressions with bounded fixed expansion degree, and the very sparse exceptional factors take care of exact and near singularities. Except at exactly zero determinant, no tiny-factor lower bound is necessary. No claim is made that every trajectory satisfying the criterion has a simple asymptotic exponent description, or that this settles the entirely unconstrained p,q,A,α question.
