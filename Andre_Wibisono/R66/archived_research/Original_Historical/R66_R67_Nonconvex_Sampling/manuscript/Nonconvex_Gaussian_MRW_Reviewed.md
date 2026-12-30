# A lazy Gaussian Metropolis walk for nonconvex bodies with Poincaré and volume growth
**Author: Sai Suhas Rangineeni**
Written research candidate with independent scoped Lean checks; not peer reviewed.

## Abstract
For compact positive-volume bodies with a Poincaré inequality and a polynomial parallel-volume growth bound, the lazy Gaussian Metropolis walk admits a polynomial warm-start mixing estimate by comparison with the ideal proximal sampler. The proof does not require convexity or star-shapedness. The result addresses the algorithmic question in Vempala–Wibisono, The Geometry of Efficient Nonconvex Sampling (COLT 2026, arXiv:2603.25622, Section 4). The step-size logarithm is corrected to a dimensionless positive expression. A companion original slanted-needle geometry claim concerning the rejection sampler is held separately, not a verified theorem or general algorithm lower bound.

## 1. Setting and precise candidate rate
Let X⊂Rⁿ, n≥2, be compact with positive volume, π its uniform law, and X_r its r-parallel enlargement. Assume Var_π f ≤ C E_π||∇f||² with C>0 and Vol(X_r)/Vol(X)≤α(1+rβ)ⁿ (α≥1, β>0). Begin with an M-warm law, M≥1, and ε∈(0,1/2).
The Gaussian Metropolis kernel proposes Y=X+√(2h)Z and stays put upon rejection outside X. Its lazy version additionally stays put with probability one-half. Each move uses at most one membership query.
Define B=α(n+1) M²(2+4n²β²C)/(2ε²), L=max{n,1,ln B}, and h=min{C,1/(4n²β²L)}. These quantities are positive and the logarithm is dimensionless. Then T=ceil[2e² α(C+h)²M²/(h² ε²)] steps suffice for χ²≤4ε², KL≤4ε² and TV≤ε, under the analytic comparisons below. This is polynomial, up to logarithmic factors, in the declared parameters, with explicit dimension dependence. The expression remains valid for arbitrary scaling; in particular it does not suppress the additive baseline when Cβ² is small. No claim about a relative improvement over every other sampler is needed.

## 2. Ideal proximal sampler form and Poincaré contraction
Let γ_h be the density of N(0,hI), p_h(y)=∫_X γ_h(y−x) dx and π_h=π*γ_h. The proximal chain samples y|x from γ_h then x′|y from the conditional law proportional to 1_X(x′)γ_h(x′−y). Its Dirichlet form is the quadratic form of I−T*T, where Tf=E[f(X)|Y]. No truncated rejection scheme is required in this analytic comparator.
For f of mean zero, smooth bounded approximation permits differentiation along Gaussian convolution. Let u_t=(fπ)*γ_t, g_t=u_t/π_t, where π_t=π*γ_t. Both u_t and π_t evolve under one-half Laplacian. Direct differentiation and integration by parts yield
d/dt ∫g_t² dπ_t = −∫||∇g_t||² dπ_t.
Poincaré constants add under independent convolution, so C_PI(π_t)≤C+t; mean g_t is zero. Grönwall gives ||Tf||²≤C/(C+h)||f||². Thus E_PS,h(f,f)≥h/(C+h) Var_π f. The operator and heat-flow arguments are written-only, including the approximation from bounded measurable test functions.

## 3. Dirichlet-form comparison and acceptance tail
The proximal form is
E_PS,h(f,f)=1/(2Vol X) ∫_X∫_X (f(x)−f(x′))² [∫γ_h(y−x)γ_h(y−x′)/p_h(y) dy] dx dx′.
On p_h≥τ, replace its reciprocal by 1/τ and integrate the product of Gaussian densities to get γ_2h(x−x′), the Metropolis form. On p_h<τ, bound the squared oscillation by osc(f)², integrate x,x′ yielding p_h², and divide by p_h. Hence
E_PS,h ≤ E_MRW,2h/τ + osc(f)² P_(π_h)(p_h<τ)/2.
Fix δ∈(0,1). For h≤[2n²β² max(n,ln(2α(n+1)/δ))]⁻¹ let r=√h(√(2n)+√(2 ln(2α(n+1)/δ))). Then nrβ≤2. The original comparison uses Vempala–Wibisono Lemma 6 and Gaussian norm concentration, giving π_h(X_r^c)≤δ/2. Alternatively, since Y=X+√h Z with X∈X, dist(Y,X)≤√h||Z||, so the same bound follows directly from Gaussian norm concentration with the given larger radius. The growth assumption gives Vol(X_r)/Vol X ≤ αe². Set τ=δ/(2e²α). The probability under π_h of p_h<τ is at most δ/2+τ Vol(X_r)/Vol X≤δ. These bounds are uniform on compact nonconvex X.

## 4. Nonlinear variance recurrence
Put f_t=dρ_t/dπ−1, v_t=χ²(ρ_t||π). Warmness is preserved by the reversible Markov kernel, so osc(f_t)≤M. For the self-adjoint Metropolis kernel with eigenvalues λ∈[−1,1], laziness gives scalar inequality 1−((1+λ)/2)²≥(1−λ)/2. Therefore v_t−v_(t+1)≥E_MRW,2h(f_t,f_t)/2.
As long as v_t≥4ε², take δ_t=h v_t/((C+h)M²) and τ_t=δ_t/(2e²α). Since v_t≤M² and C>0, δ_t∈(0,1). The corrected step-size choice gives (C+h)/h≤(2+4n²β²C)L. Consequently 2α(n+1)/δ_t ≤ B L, so ln(2α(n+1)/δ_t)≤ln B+ln L≤2L. The low-acceptance bound applies because h≤1/(4n²β²L) and n≤L.
Combining the proximal lower form bound, comparison and osc(f_t)≤M yields E_MRW ≥ τ_t h v_t/[2(C+h)]. Hence
v_(t+1)≤v_t−c v_t², where c=h²/[8e² α(C+h)²M²].
If v_(t+1)=0 the goal has already been attained. Otherwise the recurrence gives 1/v_(t+1)−1/v_t≥c while v_t≥4ε². Monotonicity handles all later times after hitting the target. The choice of T ensures cT≥1/(4ε²), whence v_T≤4ε².
The inequalities KL≤χ² and TV≤√χ²/2 give the remaining error bounds. The estimator uses no rejection-sampling abort. The nonlinear recurrence is polynomial in 1/ε, not a logarithmic dependence like the specific In-and-Out guarantee.

## 5. Held companion claim: slanted-needle cube
The original shared source also proposes a single-scale and multiscale construction with bounded outer perimeter ratio and Poincaré constant but extremely small acceptance at particular regions. That candidate is R67, retained unchanged in the source archive, not certified in the current manuscript. The source's unrestricted conclusions about necessary exponential query complexity do not follow simply from a per-step rejection lower bound. At a stationary warm start, returning the initial sample needs no mixing; a worst-case mixing lower bound at small h would require a separate argument. The uniform multiscale strips, exact floor and periodic Gaussian acceptance estimates require independent repair. No counterexample to the outer-isoperimetry sampling conjecture or proof that volume growth is necessary for every rejection sampler is claimed. A successful verification of R66 does not validate R67.

## 6. Verification and attribution
The reconstructed companion Lean source checks eleven matched finite/scalar declarations, including lazy spectral inequality, form comparison arithmetic, reciprocal recurrence step/telescope/final bound, tail and cutoff inequalities, positive-log and corrected ratio bound, and TV implication. Lean 4.33.0 compilation with strict warnings and separate leanchecker pass are documented. The entire infinite-dimensional Gaussian comparison, Markov operator/Poincaré and geometric tail arguments are written proofs. The original finite numerical diagnostic script was independently rerun after redirecting only its hardcoded result output path and passed; these finite simulations do not validate R67.
The target is Vempala and Wibisono, The Geometry of Efficient Nonconvex Sampling, Section 4, arXiv:2603.25622, https://arxiv.org/abs/2603.25622 . This note uses their body assumptions and proximal comparison and does not claim to replace or improve every aspect of their algorithm. Independent literature and specialist proof review remain necessary.

## AI disclosure
AI was used extensively for mathematical development, computational checks, proof drafting, formalization, review and manuscript preparation under the author's direction. Formal verification applies only to the stated scoped declarations; this disclosure does not assert personal derivation of every argument or independent human checking of every line.
