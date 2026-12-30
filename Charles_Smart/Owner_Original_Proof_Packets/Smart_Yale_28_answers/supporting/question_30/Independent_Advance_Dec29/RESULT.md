# Smart Q30 / OP 7.1: strictification and necessary critical-jet obstruction

**Status: partial; not a resolution or publication recommendation.** Exact source: Armstrong–Smart, *A finite difference approach to the infinity Laplace equation and tug-of-war games*, arXiv:0906.2871 §7, OP 7.1. Comparison for normalized viscosity equation `-Δ∞^N u=f` with arbitrary continuous f≥0. The source separately establishes discrete nonnegative comparison; a continuum passage for arbitrary continuous vanishing sources is exactly what is missing. The user's 15 prior drafts already handle numerous zero-set geometries. No novelty claim is made for the elementary composition method or this criterion.

## Necessary obstruction (arbitrary continuous source)

Let Ω be bounded, f≥0 continuous on closure, u subsolution, v supersolution, both continuous on closure and u≤v on boundary. Assume max(u-v)>0. Take an increasing concave scalar map G(t)=t+ε(A+Bt-t²) (on the bounded range of v), with constants selected so G≥identity, G'≥1+δ>1, G''=-2ε<0. For small ε>0, m=max(u-G(v))>0 and all its maximizers are interior.

Write w=G(v). A lower test ψ for w transfers to G^{-1}∘ψ for v. For nonzero p=Dψ, its normalized directional inequality is

  -⟨D²ψ p̂,p̂⟩ ≥ G'(v) f + (-G''(v))/(G'(v))² |p|².

For p=0, the lower-test inequality is instead -λ_min(D²ψ)≥G'(v)f. These inequalities extend to closed lower jets, using the directional form if p≠0 and the eigenvalue form when p=0.

Maximize u(x)-w(y)-α|x-y|⁴/4 on closure² as α→∞. The maximizers are interior for large α, |x-y|→0, and limit points satisfy u(z)-w(z)=m. The theorem of sums supplies closed jets with equal p=α|x-y|²(x-y) and X≤Y. If p≠0, comparison of directional tests gives

  f(x) ≥ (1+δ) f(y) + b|p|²,

where b>0 is uniform on the range of v. Since f uniformly continuous, f(y)→0 and |p|→0. If p=0, x=y, and the Hessian of the quartic penalty is zero, so theorem of sums gives Y≥0. The supersolution inequality implies 0≥(1+δ)f(y) and hence f(y)=0. Thus in either case every convergent subsequence of these doubled maximizers approaches a zero-source location where the original supersolution has approximating lower-test gradients tending to zero (invert G and approximate the closed jets).

### Sufficient source-independent comparison criterion
If at every interior point z with f(z)=0 there exist a neighborhood of z and c_z>0 such that every smooth lower test for v touching at any point in that neighborhood has gradient length ≥c_z, then comparison follows, by the preceding contradiction. The condition is imposed on the supersolution, not on geometric shape or regularity of f's zero set. In particular if v∈C¹(Ω) and its gradient is nonzero at every interior zero of f, it holds: all lower tests at y have identical gradient Dv(y) and continuity gives a local lower bound. It does not establish that condition for arbitrary viscosity supersolutions; flat points remain possible.

For a C² **solution** v at a critical point z where f(z)=0, the Hessian must vanish: otherwise choose a unit eigenvector e with nonzero eigenvalue λ. Along z+te its gradient is tλe+o(t), hence nonzero for sufficiently small nonzero t. Equality in the classical normalized equation there yields f(z+te)→-λ by continuity of the Hessian and gradient direction, whereas f(z)=0. Contradiction. This identifies flat critical locations as the obstruction in the C² case; it does not exclude them.

## Verification
`Q30JetStrictification.lean` proves the exact scalar strict-margin, uniform-margin and eigenvalue-zero algebra. Fresh Lean 4.29.0-rc4 mathlib strict replay succeeded; ordinary axioms only. The viscosity chain rule, doubling theorem, test/eigenvalue interfaces and analytical conclusions above are written external arguments, not formalized. No whole-theorem Lean claim.

## Literature boundary
- Armstrong–Smart, source above: strict sign or zero, discrete sign, generic uniqueness. https://arxiv.org/abs/0906.2871
- Lu–Wang, *A PDE perspective of the normalized infinity Laplacian*: strict positive/negative forcing; does not resolve nonnegative f with zeros. 
- *Two-scale methods for the normalized infinity Laplacian: rates of convergence*, IMA J. Numer. Anal. 44(5) (2024), comparison II is discrete. https://academic.oup.com/imajna/article/44/5/2603/7326027
- Fejne, *On the comparison principle for a nonlocal infinity Laplacian*, Adv. Calc. Var. 19(4) (2026), 555–567, nonlocal operator only. https://arxiv.org/abs/2501.04506
- User-provided Q30 archive, especially infinity_curves.pdf theorem 2 (strict scaled contact only on zero source), fourth_order.pdf (higher-order contact under smooth source), and infinity_generic.pdf. The present elementary criterion is compatible with these and not a substitute for their full geometric research.

Remaining: exclude simultaneous zero-source, flat-jet contacts by a genuinely new continuum argument, or yield a counterexample. No credible full resolution presently.
