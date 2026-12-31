# K181 — exact simultaneous all-fixed-order classification in the nearcritical unique-ray region

This proves the full simultaneous derivative validity criterion for the Kenyon–Wilson asymptotic Lemma 1 throughout 0<A≤1−c n^(−a), 0≤a<1/3, arbitrary reduced rational p/q with polynomial denominator, arbitrary detuning. It strengthens the parent order-zero unique-ray theorem, based on weighted Farey uniqueness, and prior uniformly subcritical polynomial-denominator Appendix F. No restriction on h=sqrt(q³ ε). Sections 6–7 extend beyond the initial unique-ray region to all subcritical activity; a companion reviewed theorem treats compact supercritical activity. The broad K181 remains partial. Source https://arxiv.org/pdf/math/0111199v4#page=12, question preceding Lemma 1. Written proof; no full Lean check or comprehensive priority audit.

## Statement

Use standard notation m,n comparable, b in compact (0,1), β=nb/[m(1−b)], ε=2π²nb/[m²(1−b)²], h=sqrt(q³ ε), coprime p,q>0, α=π sqrt(q/ε)(β−p/q), η=(−1)^(τq+σp), A=(c/(1−b))^n. Define S_l=h(qn)^(-l)(c∂_c)^l log|Z_{στ}|, I_l the real normalized integral (as in source/portfolio). Let q≤n^C with fixed C, and 0<A≤1−c_0 n^(−a) as above. Use the **same cutoff for every fixed derivative order**:

    M=ceil(n^a (log n)^2),  Δ_s=(log n)/sqrt(n s).

Search among reduced positive r/s, 1≤s≤M, for |β−r/s|≤Δ_s. At most one exists for all sufficiently large n. If it exists, put α_s=π sqrt(s/ε)(β−r/s), η_s=(−1)^(τs+σr), R=q/s, U=A^s exp(−α_s²), λ=−log U.

Then simultaneous S_l−I_l→0 for EVERY fixed integer l≥0 holds precisely when the following conditions hold on the corresponding subsequences (empty subsequences vacuous).

* **No ray:** always valid.
* **Matched ray** r/s=p/q, η=−1: always valid.
* **Matched ray** r/s=p/q, η=+1: valid iff log^+(1/λ)=o(log n), i.e. λ does not decay at any fixed polynomial rate. This applies even if A→1 or α→0; simply staying at exact rational with p,q fixed does NOT imply simultaneous all-order validity.
* **Mismatched ray:** valid iff U→0 and for every fixed l≥0, R^(3/2−l) U→0. Equivalently, when R≥1 it suffices that R^(3/2)U→0; when R≤1 require λ→∞ and λ−L log(1/R)→∞ for every fixed L>0. These conditions are independent of signs. They are explicit scalar thresholds, not a requirement to evaluate the original determinant.

Here and below l refers to normalized derivatives of log determinant modulus, not unscaled cumulants.

## 1. Weighted uniqueness and uniform exponential cutoff

The original finite product gives, exactly except for the c-independent exponentially negligible prefactor,

    S_l=−hm q^(−l) Σ_{j≥1} (−1)^(τj) A^j j^(l−1)
                          Σ_{v≥0}(−1)^(σv) P(X_{nj}=mv),

where X_N is the sum of N geometric(b) variables on {0,1,...}. All these series converge absolutely since A<1 at every finite n. The j>M absolute tail is o(1) for EVERY fixed l, since A^j≤exp(−c_0 j n^(−a)), hm q^(−l) is polynomial, and M=n^a(log n)^2. Indeed factor exp(−c_0 M n^(−a)/2) then sum the remaining geometrically decaying series with polynomial j powers. In each retained j restrict the standardized displacement to |mv−μ_j|/σ_j≤c_b log n, choosing a fixed positive c_b small enough that |β−v/j|≤log n/sqrt(nj). Here μ_j=njρ, σ_j²=njρ(1+ρ), ρ=b/(1−b). The identity σ_j/(mj)=sqrt(nρ(1+ρ)/j)/m ≍(nj)^−1/2 and compact ratios justify this uniform choice. Geometric mgfs give Chernoff tail exp(−c log² n) uniformly, since log n/sqrt(nj)→0, so discarded terms are absolute o(1) after any fixed polynomial factors.

Every retained pair reduces to r/s with s≤j≤M and |β−r/s|≤Δ_s. If two distinct reduced rationals have this property, then 1≤|rs'−r's|≤(log n)/sqrt n (s'√s+s√s')≤2(log n)M^(3/2)/sqrt n→0 since a<1/3, impossible. Hence the retained terms lie on at most one ray (j,v)=(s u,r u), u≥1. Restore all omitted terms on the selected ray, including j>M, at absolute o(1) cost by the previous bounds. If no ray exists S_l=o(1). The target is exactly

    I_l=−√π Li_(3/2−l)(η A^q exp(−α²))

by termwise Gaussian integration, valid for A<1. If no ray or mismatched ray, the target argument modulus decays faster than any inverse polynomial: if q>M use A^q≤exp(−c_0 M n^(−a)); if q≤M the selected p/q fails the tolerance and α²≥c_1 log² n. Thus I_l=o(1) for every fixed l.

## 2. Exact single-ray entropy expansion to arbitrary order

On a ray, N=nsu, x=mru, and **y=x/N=mr/(ns)** is independent of u. Define

    φ_b(y)=(1+y)log(1+y)−y log y+log(1−b)+y log b,
    D=−ns φ_b(y), C_y=sqrt(ρ(1+ρ)/(y(1+y))),
    λ_e=−s log A + D, U_e=exp(−λ_e).

The tolerance ensures ρ stays in compact (0,∞), y−ρ=−sqrt(2ρ(1+ρ)) α_s/sqrt(ns)=O(log n/sqrt(ns)), so y stays in a compact positive interval. Strict concavity of φ, whose maximum is φ_b(ρ)=0, gives D≥0. Taylor yields uniformly

    D=α_s²+O(|α_s|³/sqrt(ns))=α_s²+o(1), C_y=1+o(1).

In particular, U_e/U→1 and when λ→0 we also have λ_e/λ→1 because |D−α_s²|≤C |α_s| α_s²/sqrt(ns) and α_s²≤λ.

Exact mass P(X_N=Ny)=Γ((1+y)N)/(Γ(N)Γ(Ny+1)) (1−b)^N b^(Ny). Stirling's remainder at arbitrarily high fixed order, uniformly on compact positive y, gives

    P(X_N=Ny) = exp(N φ_b(y))/sqrt(2π N y(1+y)) *
                 [Σ_{d=0}^K c_d(y) N^(−d)+O_K(N^(−K−1))].

The smooth real coefficients are those of the formal expansion in z of

    exp( Σ_{k≥1} B_(2k)/[2k(2k−1)]
              [(1+y)^(−(2k−1))−1−y^(−(2k−1))] z^(2k−1) );

B_j are Bernoulli numbers. In particular c_0=1 and c_1(y)=[1/(1+y)−1−1/y]/12<0. This follows by applying log-Stirling to the three gamma functions and exponentiating a bounded finite expansion, with the remainder preserved uniformly. No expansion in u or in large standardized deviations is required once the ray is isolated.

The normalization identity hm/sqrt(2π n s u ρ(1+ρ))=√π (q/s)^(3/2) u^(−1/2) then yields the following **absolute-error formula for every fixed l**, any fixed sufficiently large K (e.g. K≥l+2+ceil(2C)):

    S_l = −√π R^(3/2−l) C_y
              Σ_{d=0}^K c_d(y)(ns)^(−d)
                    Li_(3/2−l+d)(η_s U_e) + o(1).             (2)

Indeed after summing the mass remainder its absolute contribution is ≤constant R^(3/2−l)(ns)^(-K−1) Σ_{u≥1} u^(l−3/2−K−1), finite for specified K; if l=0,1 the R prefactor is bounded by n^(3C/2), and if l≥2 it is at most s^(l−3/2), absorbed by the ns power. Absolute o(1) follows. This proves the all-order explicit entropy correction, beyond the relative local limit: near criticality high derivatives of the polylogarithm may diverge, so replacing D by α_s² is not generally valid.

## 3. Mismatched rays

For order zero, |Li_(3/2)(η U_e)| is comparable to U_e uniformly 0<U_e≤1 for both signs (positive series or alternating first-minus-second). The Stirling approximation at first order also gives a relative O((ns)^−1) error against R^(3/2)U_e, since all u powers in the series are summable even at U_e=1. Thus S_0−I_0→0 iff R^(3/2)U→0.

Suppose U fails to tend to zero. On a subsequence U≥δ>0, the order-zero condition forces R→0. For positive sign, the l=2 ray series has all terms of one sign and absolute magnitude ≥constant U_e; the same uniform relative Stirling error O((ns)^−1) follows termwise. Hence |S_2|≥constant R^(−1/2)−o(1), impossible. For negative sign Li_(-1/2)(−U_e) is strictly negative and bounded away from zero on δ/2≤U_e≤1. To verify this use the absolutely convergent Fermi integral and differentiate:

    Li_(1/2)(−v)=−1/√π ∫_0^∞ t^(−1/2) v/(e^t+v)dt,
    Li_(−1/2)(−v)=−1/√π ∫_0^∞ t^(−1/2) v e^t/(e^t+v)^2 dt<0.

The first follows by expansion v<1, then analytic continuation or dominated limiting at v=1. The second follows by dominated differentiation on compact positive v. All other polylogs at negative argument used in (2) are bounded on [-1,0] by analytic continuation; thus the terms d≥1 of (2) after dividing by R^(−1/2) are O((ns)^−1). Again |S_2| diverges. This proves U→0 is necessary.

If U→0, U_e/U→1 and for every fixed l the first u=1 term dominates the ray sum; indeed Σ_{u≥2} U_e^u u^(l−3/2)=O_l(U_e²), and exact relative Stirling remainders are O((ns)^−1) termwise. Therefore

    S_l=−√π η_s R^(3/2−l) U [1+o(1)] + o(1).

Since target I_l=o(1), this proves precisely the mismatched criteria in the theorem, for each fixed l and all signs. Their simultaneous form is independent of arbitrary finite truncation constants.

## 4. Matched negative sign, and sufficient positive sign criterion

When R=1 and η_s=η=−1, every polylog in (2) is bounded, and its derivative with respect to U is bounded on [-1,0]. Since C_y→1, U_e−U→0, and ns→∞, the d=0 term tends to the target and all other terms tend to zero. Thus every fixed derivative succeeds, even arbitrary subcritical polynomial activity decay.

When R=1 and η=+1, write λ=−log U>0. If λ is bounded below, the same argument works by absolute convergence and bounded derivatives on a compact argument interval [0,e^−δ]. If λ→0 with log(1/λ)=o(log n), the polylog derivatives grow at most fixed powers of λ^−1 (or logarithmically at boundary), hence n^o(1) for every fixed order. The shift D−α_s²=O(log³ n/sqrt(ns)) changes each polylog by n^(−1/2+o(1)); use λ_e/λ→1 and a derivative bound from its sum. Likewise C_y−1=O(log n/sqrt(ns)) and the Stirling terms vanish. Formula (2) proves sufficiency. Mixtures of the two cases are covered by subsequences.

## 5. Matched positive sign: necessity of subpolynomial singular separation for all orders

Suppose λ≤n^(−γ) along a subsequence for some γ>0. We show a fixed finite derivative order must fail. Pass to subsequences as needed. Use α_s²≤λ, set

    T=α_s/sqrt λ∈[-1,1],  d=sqrt(λ/(ns)),  v_b=ρ(1+ρ)>0,
    a_b=(1+2ρ)/sqrt(2 v_b)>0,  c_b=c_1(ρ)<0.

Here d→0 and a_b,c_b are bounded away from zero in magnitude on compact b. Taylor of exact saddle prefactor and entropy, using y=ρ−sqrt(2v_b) α_s/sqrt(ns), gives

    C_y=1+a_b T d+O(T² d²),
    λ_e−λ=D−α_s²=(2/3) a_b α_s³/sqrt(ns)+O(α_s⁴/(ns))
                = (2/3) a_b λ T³ d+O(λ T⁴ d²).

Indeed φ_b''(ρ)=−1/v_b and φ_b'''(ρ)=(1+2ρ)/v_b², which gives the coefficient ratio 2/3 exactly.

Let fixed l≥3 and r_l=l−1/2. Write L_l(λ)=Li_(3/2−l)(e^(−λ))=Σ_{u≥1} e^(−λu)u^(r_l−1). A Riemann-sum argument gives

    L_l(λ) ~ Γ(r_l) λ^(−r_l),
    L_(l+1)/L_l ~ r_l/λ,
    L_(l−1)/L_l ~ λ/(r_l−1),
    L_(l−2)/L_l = O(λ²).

The latter holds since l≥3 gives r_l−2>0. For rigorous expansion of (2), directly truncate Stirling after c_1 term. Using positivity of the ray and the uniform O((nsu)^−2) mass remainder gives normalized error O(d⁴) after division by L_l; the off-ray and j-cutoff errors remain absolute o(1). Taylor the d=0 polylog in λ_e; its second-order remainder divided by L_l is O(T^6 d²), since λ_e/λ→1 and L_(l+2)/L_l=O(λ^−2). The c_1 correction divided by L_l is c_b d²/(r_l−1)+o(d²), using y→ρ, C_y→1 and λ_e/λ→1. Consequently the signed difference satisfies

    −(S_l−I_l)/(√π L_l)
      = a_b T d [1−(2/3)r_l T²]
        + c_b d²/(r_l−1)
        + o(|T|d)+O(T² d²)+o(d²)+o(1)/L_l.                  (3)

For the o(|T|d) term note the only coefficient approximation not already bounded quadratically is λ L_(l+1)/L_l−r_l=o(1), multiplied by T³ d, which is O(|T|d). Thus when |T|=O(d) this o term is indeed o(d²), not a larger uncontrolled o(d).

Choose two consecutive fixed l≥3 so large that γ(r_l−1)>1+C; then L_l d² ≍ λ^(−(r_l−1))/(ns)≥constant n^(γ(r_l−1)−1−C)→∞, since s=q≤n^C. The final o(1)/L_l in (3) is negligible even compared with d². Take a further subsequence b→b_* and T→T_*. Either |T|/d→∞, or T/d remains bounded after a further subsequence.

* If |T|/d→∞, divide (3) by T d. The normalized limiting coefficient for each l is a_b*[1−(2/3)r_l T_*²]. It cannot vanish for both consecutive l: the affine functions in T_*² have distinct positive roots. For at least one l, the absolute error grows without bound, since L_l|T|d≫L_l d²→∞.
* If T/d→t_* finite, then T→0. Divide (3) by d². The limiting coefficient for each l is a_b* t_*+c_b*/(r_l−1). These are distinct for the two consecutive l since c_b*<0, so at least one is nonzero. Again L_l d²→∞ implies divergence of that fixed derivative error.

This contradicts simultaneous all-order convergence on any such polynomial-close subsequence. Necessity follows, and the theorem is proved.

### Concrete source warning, even q=1

Take m=n, b=1/2, p=q=1, α=0, σ=τ=0, so η=+ and A=1−n^(−a), with fixed 0<a<1/3. The ray is exactly central y=ρ=1. Its exact mass (2N−1 choose N)4^(−N)=(1/2)(2N choose N)4^(−N) has relative correction −1/(8N)+O(N^−2). Therefore for every fixed l≥2,

    S_l−I_l ~ √π Γ(l−3/2)/(8n) (−log A)^(−(l−3/2)),

provided the main term is bounded away from zero or growing (choose cutoff constants for absolute o(1)); it certainly diverges once a(l−3/2)>1. One may prove the full equivalent for all fixed l≥2 by choosing off-ray/cutoff errors smaller than this polynomial main term, as the common cutoff yields superpolynomial estimates. Thus even q fixed cannot preserve all derivative orders at polynomially approaching singular positive activity. This is not a deficiency of the particular Gaussian approximation but a true finite-product correction.

## 6. Multiple-ray extension: every polynomial activity gap (no assumption a<1/3)

Drop the uniqueness hypothesis; fix arbitrary finite a≥0, C<∞, q≤n^C, 0<A≤1−c_0 n^(−a), and use the same M=n^a(log n)^2 and tolerance Δ_s=(log n)/sqrt(ns). Let R_n be the finite set of ALL reduced positive candidate rationals satisfying s≤M and |β−r/s|≤Δ_s. Their total number is polynomial: β is bounded, so for a given s there are O(s) possible numerators, hence O(M²) altogether. Define for each ray y,D,C_y,U_e,η_s as in §2.

For every fixed l and sufficiently large fixed K depending only on a,C,l, we have the uniform absolute-error formula

    S_l = −√π Σ_{r/s∈R_n} (q/s)^(3/2−l) C_y
                Σ_{d=0}^K c_d(y)(ns)^(-d)
                        Li_(3/2−l+d)(η_s U_e) + o(1).         (4)

Consequently the displayed explicit signed entropy/polylog sum, minus the known Gaussian target −√π Li_(3/2−l)(η A^q exp(−α²)), tends to zero **if and only if** that derivative approximation is valid. Testing this for every fixed l gives the exact simultaneous iff criterion across all these polynomial denominators, activity gaps and detunings, including arbitrary super-cube-root q. It does not require resolving an unknown spectrum or summing unbounded exact probabilities; each candidate is obtained by a rational tolerance test and a finite set of polylog evaluations. Sign cancellation between different rays is permitted and is why the scalar single-ray tests do not extend verbatim.

Proof: the j cutoff and NB Chernoff estimates in §1 did not use a<1/3. For large retained j, the standardized lattice spacing may tend to zero; nevertheless the omitted total probability over all allowed v is bounded by the full NB tail. No Gaussian tail envelope assumption is needed for the entropy expansion. Each retained (j,v) reduces to exactly one candidate ray. Restoring omitted pairs on any candidate ray, and restoring beyond j>M, introduces no duplicate terms; the restored pair set is a subset of the original cutoff or Chernoff tail, so has aggregate absolute o(1) by §1. Now apply the uniformly valid entropy expansion raywise. The remainder after summation in u is bounded as in §2. For l≥2 the factor R^(3/2−l) s^(-K−1)≤1 whenever K≥l, and for l=0,1 the entire per-ray error ≤constant n^(3C/2−K−1). Multiplying by O(M²)=O(n^(2a)(log n)^4) still gives absolute o(1), e.g. K≥l+ceil(2C+2a)+3. This proves (4) without assuming uniqueness.

## 7. Full subcritical and singular-activity extension with explicit zero-mode removal

There is in fact no need for **any** polynomial lower bound on 1−A. Fix q≤n^C as before, but now allow arbitrary 0<A≤1, including ultra-close approaches, and arbitrary p/q, α. Exclude the only possible exactly zero determinant at subcritical activity, namely A=1, σ=τ=0. For a target that is singular (A=1, η=+1) assert only the ordinary logarithmic integral l=0, as in source Lemma 1; for η=−1 and A=1 every fixed derivative is allowed. For A<1 all fixed derivatives are allowed.

Let

    M=ceil(n (log n)^2),
    R_n={ reduced positive r/s : s≤M, |β−r/s|≤(log n)/sqrt(ns) },
    P_(ν,L)(z)=Σ_{u=1}^L z^u/u^ν       (a finite incomplete polylog polynomial).

Use exact y=mr/(ns), D,C_y,U_e,η_s from §2. Define the explicit zero-mesh-point correction

    E_l=1_{σ=0} h q^(−l) [
          −Li_(1−l)((−1)^τ A) + Σ_{j=1}^M ((−1)^τ A)^j j^(l−1) ].

For l=0, −Li_1(r)=log|1−r|. For σ=0 and A=1,τ=1 the polylog and derivative values at r=−1 are understood by analytic continuation (finite values); the excluded exact zero is never assigned a finite correction.

Then for every fixed l and K≥l+ceil(2C)+7 we have the uniform additive asymptotic

    S_l = E_l − √π Σ_{r/s∈R_n} (q/s)^(3/2−l) C_y
                 Σ_{d=0}^K c_d(y)(ns)^(-d)
                     P_(3/2−l+d, floor(M/s))(η_s U_e) + o(1).    (5)

Therefore (5)'s explicit finite signed sum, **including E_l**, minus I_l is a necessary-and-sufficient asymptotic error criterion across the entire subcritical activity range, with no prior tiny-factor condition and no restriction h→0, all polynomial q and arbitrary detuning. In particular it covers any superpolynomial closing of the activity gap 1−A; neither the extremely small exact zero-grid multiplicand nor the truncated Gaussian target tails are incorrectly discarded. This is a finite computable rational-ray criterion with analytic saddlepoint coefficients; not a simple rate window and not the full original supercritical question.

**Proof of uniform cutoff at A=1.** On the original m-point shifted grid k∈Z+σ/2 (centered representatives |k|≤m/2), the exact exponent is G(k)=−n log[(1−b exp(2π i k/m))/(1−b)]. Its real part obeys

    Re G(k) = −(n/2) log(1 + 2b(1−cos(2πk/m))/(1−b)²)
                       ≤ −c k²/n.

This follows from 1−cos θ≥c'θ² on [−π,π], log(1+x)≥constant x on bounded nonnegative x, and compact b,m/n. Remove k=0 exactly when σ=0. The nearest retained nonzero |k|≥1/2, hence all logarithmic/derivative Fourier series converge absolutely on each retained point even if A=1. Their summed tail for j>M, after multiplying by h q^(−l), is bounded by

    h q^(−l) m Σ_{j>M} j^(l−1) exp(−c' j/n)=o(1)

for every fixed l, because m,h are polynomial and M=n(log n)^2 supplies exp(−c''log²n) times a polynomial. The exponentially small original determinant prefactor is still negligible. At the removed k=0 the exact factor contribution equals −h q^(−l) Li_(1−l)((−1)^τ A) (ordinary derivative in a neighborhood of A=1 if τ=1). Reinsert this grid point into the finite j≤M Fourier sum, subtract its finite series contribution, and keep its complete exact value separately. This yields exactly E_l plus

    −hm q^(−l) Σ_{j=1}^M (−1)^(τj) A^j j^(l−1)
                           Σ_{v≥0}(−1)^(σv)P(X_{nj}=mv),

with uniform absolute o(1) remainder. This manipulation uses finite series only at the reinserted point. Consequently no false assertion of absolute NB-series convergence at A=1 is used.

Use the same NB Chernoff truncation as §1; here M=O(n log²n), still polynomial, so the aggregate errors remain superpolynomially small. Each retained pair belongs to exactly one reduced candidate ray. Restore omitted standardized pairs within 1≤j≤M at aggregate o(1) cost; do NOT restore frequencies j>M to infinite polylogs. On each ray y lies in a compact positive interval and D≥0; the exact same finite-order Stirling expansion gives (5) with u≤floor(M/s). Its normalized omitted coefficient series is bounded by the same summable u powers provided K≥l+2, even if U_e=1. There are O(M²) candidates; the specified K makes the aggregate absolute error vanish.

The target I_l for A<1 is the same exact Gaussian polylog as §1. For A=1, η=−1, at fixed parameters the curve is separated from 1, so local dominated differentiation and Abel continuation A↑1 establish the same formula and ordinary finite limit at negative argument (including α=0). For A=1, η=+1, l=0 the same formula follows by absolute summability of the integrated logarithmic series (u^(-3/2)), or dominated limit using the radial lower bound |1-A^q e^(−x²+2iαx)|≥1−e^(−x²). This covers exactly the source's logarithmic singular qualification. Hence comparison with the target is fully explicit.

The formulas in §§6–7 are stronger than a relative Gaussian endpoint approximation because high-order derivatives near criticality can magnify both the exact saddle entropy correction and the single zero-grid factor; both are retained to absolute o(1). At polynomial activity gap one may use (4), with infinite ordinary polylogs and no E_l; in the entire A≤1 range (5) works with finite incomplete polylogs. No claim that all possible positive-supercritical singular trajectories have been classified.
