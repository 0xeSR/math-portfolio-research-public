# K181 — unrestricted finite circular-alias criterion for the normalized resonance asymptotics

**Exact scope and interpretation.** This supplies a necessary-and-sufficient real-arithmetic criterion for validity of the source normalized logarithmic-integral approximation and every allowed fixed derivative for *arbitrary moving parameters*, without compactness of b,m/n, positivity gap at criticality, polynomial q, bound on A, detuning bound, or tiny-factor lower bound. It is a structural radial/circular-convolution transform with finitely many elementary interval characters and modular polynomial powers, not an exponent-rate classification. The number of computed modes/required precision need not be polynomial in input size, and the criterion allows signed cancellation of huge coefficients; do not present it as an efficient algorithm or an easy scalar threshold. The stronger explicit unique-ray/rate theorems in companion notes supply actual parameter-window answers in the physically important regimes. This note gives the general finite arithmetic test, preserving exact source normalization and all possible small multiplicands, even outside that physical range. Whether such a computable iff formulation alone is enough to answer the source's informal “how much these parameters can vary” is interpretive; this does not claim a simpler uniform growth-rate classification for all trajectories. No principal Lean proof or priority certification claimed.

Source Kenyon–Wilson, *Critical resonance in the non-intersecting lattice path model*, arXiv:math/0111199v4, equations (5),(8),(13) and Lemma 1, §4.2 before the lemma (printed p.12). Use its a=1 normalization. Assume m,n→∞, 0<b<1, c>0, arbitrary A=(c/(1−b))^n>0, arbitrary reduced positive p/q, β=nb/[m(1−b)], ε=2π²nb/[m²(1−b)²], h=√(q³ ε), α=π√(q/ε)(β−p/q), η=(−1)^(τq+σp). Let
    S_l=h(qn)^(-l)(c∂_c)^l log|Z_στ|,
    I_l=∫_R ∂_B^l log|1−η exp(B−x²+2iαx)| dx, B=q log A.
As in source, at a genuinely singular target only assert l=0 (an ordinary logarithmic integral). If Z_στ=0, no finite log determinant exists; such n are separately flagged, not assigned artificial finite corrections. All other exact factors, however small, are allowed. For l≥1 on nonzero determinants the real logarithmic derivatives agree with the real source expressions. The target integrals are explicitly given by the source contour/polylogarithm formulas (20),(21) and logarithmic continuation.

## 1. Exact radial split with at most O(1) exceptional factors

Let k run over the m centered representatives of Z+σ/2 modulo m; θ_k=2πk/m (use representative |θ_k|≤π). Define
    G(k)=−n log[(1−b exp(i θ_k))/(1−b)],
    L=log A,
    ψ(t)=(n/2) log[1+u(1−cos t)], u=2b/(1−b)^2,
    r_k=L−ψ(|θ_k|), 0≤t≤π,
    z_k=(−1)^τ A exp G(k).
Then r_k=log|z_k|. The radial function ψ is strictly increasing from 0 to ψ(π). If 0≤L≤ψ(π), let t_* be its unique radial level root ψ(t_*)=L, explicitly
    cos t_* = 1−(exp(2L/n)−1)/u.
If L<0 put t_*=0; if L>ψ(π) put t_*=π. Let
    E={ k : ||θ_k|−t_*|≤4π/m },
    P={ k∉E : r_k>0 }, N={ k∉E : r_k<0 }.
Then E has at most an absolute constant (e.g. 12) members, and P,N each are unions of at most an absolute constant number of contiguous shifted-grid blocks. The sets are given by thresholds θ, not by scanning exact determinant factors. For k∉E,
    |r_k|≥γ,   γ=min(1,n u/[m²(1+2u)])>0.                     (1)
Indeed ψ'(t)≥n u sin t/[2(1+2u)]. The integral of sin over any interval of length d⊂[0,π] is at least 1−cos d≥2d²/π²; proof: midpoint sine is at least sin(d/2), so ∫sin≥2sin²(d/2). Thus
    |ψ(t)−ψ(t_*)|≥ n u |t−t_*|²/[π²(1+2u)].
Since t outside E is farther than 4π/m, (1) follows generously. If L outside range, adding its distance from the endpoint only strengthens the bound. This handles the second stationary maximum at π, arbitrarily close approaches to it, and b→0 or b→1. No compactness assumption is needed.

## 2. Explicit circular arithmetic kernels

Let M=2m and work in the ring of polynomials modulo X^M−1. Put
    g_b(X)= (1−b)/(1−b^M) Σ_{r=0}^{M−1} b^r X^r,
    f_b(X)= (1−b X)/(1−b).
The first is the cyclic geometric probability vector; equivalently (1−bX) g_b(X)≡1−b modulo X^M−1. For each j≥1 define coefficient vectors p_(j,r), a_(j,r), r=0,...,M−1 by
    g_b(X)^(nj) mod (X^M−1) = Σ_r p_(j,r) X^r,
    f_b(X)^(nj) mod (X^M−1) = Σ_r a_(j,r) X^r.
These are explicit exact finite arithmetic via circular convolution powers. The outer vector p is nonnegative and sums to 1, the distribution of a sum of nj geometric variables modulo M. The inner vector a is a signed binomial polynomial folded modulo M. All can be constructed by modular multiplication and powering, not by reading determinant factors.

For a union S of shifted-grid blocks define its interval character
    D_S(r)=Σ_{k∈S} exp(i r θ_k).
No long mesh sum is needed to compute D_S: on a block k=k0,k0+1,...,k0+ℓ−1 it equals exp(2πi r k0/m) [1−exp(2πi r ℓ/m)]/[1−exp(2πi r/m)] if the denominator is nonzero, and ℓ exp(2πi r k0/m) otherwise. Sum over the bounded number of blocks. For all shifted-grid k, exp(i θ_k)^M=1 even when σ=1. Therefore exact identities hold:
    Σ_{k∈N} exp(j G(k)) = Σ_{r=0}^{M−1} p_(j,r) D_N(r),
    Σ_{k∈P} exp(−j conjugate(G(k))) = Σ_{r=0}^{M−1} a_(j,r) D_P(−r).

Proof: g_b(exp(i θ_k))=(1−b)/(1−b exp(i θ_k)) by the finite modular geometric identity; f_b(exp(−i θ_k)) is its inverse conjugate. Since G(k) already includes n, exp(j G(k))=g_b(exp(i θ_k))^(nj), and exp(−j conjugate G(k))=f_b(exp(−i θ_k))^(nj). Apply the modular identities and interval sums. This proves the two circular kernels exactly. No approximation of either huge signed coefficients or their cancellations is used.

## 3. Source-preserving finite formula and arbitrary cutoff parameters

Set X0=2+n+m+q+h+γ^(−1)+(1−b)^(−1). Choose integers
    J=ceil(γ^(−1)(log X0)^2),
    U=ceil((log X0)^2/(-log b)).
Both are explicit even if q grows superpolynomially or b approaches endpoints extraordinarily fast. They can be very large; this theorem asserts exact arithmetic and asymptotic validity, not practical efficiency.

Define the radial contribution R_l as
    R_0 = |P| L + n Re Σ_{r=1}^U (b^r/r)(D_P(r)−|P|),
    R_1 = |P|,
    R_l = 0 for l≥2.
Define the exact exceptional factor derivatives D_l(k)=(A∂_A)^l log|1−z_k| for k∈E (ordinary log modulus if l=0; −Re Li_(1−l)(z_k) rational function for l≥1). The determinant prefactor from the source product is kept **exactly**, not supposed small:
    P_l = 1_{l=0} h n log(1−(−1)^σ b^m).
The argument is positive since b∈(0,1).

Then define
    C_l =
      P_l + h q^(−l) [
         Σ_{k∈E} D_l(k) + R_l
          − Re Σ_{j=1}^J (−1)^(τj) j^(l−1) {
               A^j Σ_{r=0}^{M−1} p_(j,r) D_N(r)
               + (−1)^l A^(−j) Σ_{r=0}^{M−1} a_(j,r) D_P(−r)
                                     } ].

**Theorem.** For every fixed source-allowed l≥0, along every such sequence of parameters,
    S_l = C_l + o(1).                                        (2)
Thus S_l−I_l→0 iff C_l−I_l→0. The simultaneous source-allowed criterion is the set of these explicit scalar tests for every fixed l (the logarithmic test always, derivative tests where target integrals are defined). This covers all unrestricted A and q trajectories with finite arithmetic based on radial thresholds, boundedly many exact factors, modular polynomial convolution, and elementary interval characters. It is an exact computable test for computable input parameters, not a claim of a polynomial-time decision algorithm for real inputs or asymptotic limits.

## 4. Proof of uniform additive remainder

The exact finite source determinant factorization is
    Z_στ = (1−(−1)^σ b^m)^n ∏_{k}(1−z_k)
(up to the fixed convention for overall signs; only the log modulus is used). Since A=(c/(1−b))^n, its normalized derivative S_l equals P_l+h q^(−l) Σ_k D_l(k).

On k∈N (negative radial) the log series is absolutely convergent because |z_k|<1:
    D_l(k)=−Re Σ_{j≥1}(−1)^(τj) j^(l−1) A^j exp(j G(k)).
On k∈P (positive radial), factor out z_k from 1−z_k, expand the reciprocal, and conjugate inside the real part:
    D_l(k)= [r_k if l=0; 1 if l=1; 0 otherwise]
                 −Re Σ_{j≥1}(−1)^(τj) (−1)^l j^(l−1)
                                       A^(−j) exp(−j conjugate G(k)).
The factor (−1)^l is required because differentiations with respect to log A act on the reciprocal. Both equalities are exact; derivatives are taken locally around the given factor (radial masks are not differentiated). On the exceptional set use exact D_l, so no series at unit modulus is required.

Across all retained nodes, the true modulus of each of the two residual exponential terms is exp(−j|r_k|)≤exp(−γ j) by (1). Consequently the omitted j>J terms, after scaling, are bounded by
    C_l h q^(−l) m γ^(−max(l,1)) exp(−γ J/2) = o(1).
For integer l≥1, use j^(l−1)≤C_l γ^(−l+1) exp(γ j/2) and sum the remaining geometric tail (γ≤1). For l=0, use j^(−1)≤1 with the same weaker bound. All prefactors are polynomial in X0 for fixed l, whereas γJ≥(log X0)^2 and X0→∞. This estimate uses the **actual damped sums before circular expansion**, so arbitrarily huge A^j or binomial coefficients do not threaten rigor; they may affect evaluation precision but not the remainder.

For the positive radial base at l=0, use the analytic geometric logarithm series
    G(k) = n Σ_{r≥1} b^r [exp(i r θ_k)−1]/r.
Hence Σ_{k∈P}r_k=|P|L + n Re Σ_{r≥1} (b^r/r)(D_P(r)−|P|). Its tail beyond U costs at most 2 h n m b^(U+1)/(1−b)=o(1), since b^U≤exp(−(log X0)^2). The other radial derivatives are exactly R_l. All retained finite j sums are transformed by the exact circular convolution formulas (§2); no additional approximation is involved. Adding the exact prefactor, exceptional factors and radial approximation proves (2).

The result preserves the original logarithmic and derivative integrals and proves uniform absolute rather than relative accuracy. It is applicable without testing the minimum exact multiplicand on the full mesh because the only exceptions are known radial-level locations. It gives a computable general criterion even when original q-independent physical approximations fail spectacularly. It should be paired with the companion explicit sharp exponent windows, unique-ray criteria and Gaussian/entropy asymptotic expansions to explain *how much* parameters may vary concretely. This unrestricted arithmetic formulation alone is not advertised as a simpler closed-form growth law or full geometric/analytic classification of every signed cancellation.
