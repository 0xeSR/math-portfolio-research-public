# A two-frequency annulus cannot have a unique tight extension

December 29, 2026. Independent reconstruction of the no-equivariant-extension argument for Sheffield–Smart Question 5.1, *Vector-valued optimal Lipschitz extensions*, arXiv:1006.1741. The recovered owner packet's `tight_symmetry.pdf` already cites an earlier internal no-equivariant-annulus result (the separately cited source manuscript is not present in the recovered folder). The model ODE variation in `tight_model.pdf`, pp. 2–3, is also prior internal work. The proof below checks the actual Euclidean annular problem directly, including Lipschitz regularity, the allowed variable speed, the third-order expansion and strict tighter comparison. It is an independent proof repair/reconstruction, not a new historical priority claim.

## Theorem

Let U={x∈R²:1<|x|<4}, identify the target R⁴ with C², and prescribe the Lipschitz data

g(e^{iθ})=(e^{iθ},e^{2iθ}),    g(4e^{iθ})=0.

There is no tight extension equivariant under all rotations (in particular, none equivariant under O(2)). Hence these boundary data have either no tight extension or uncountably many. Universal existence together with uniqueness is false; this does not decide whether a tight extension exists for these data, or in general.

As in Sheffield–Smart Definition 1.4, let L_u(x)=inf_{ρ>0} Lip(u,U∩B_ρ(x)). An extension v is tighter if sup{L_u:L_v<L_u}>sup{L_v:L_u<L_v}, with empty nonnegative suprema zero.

## 1. Rotational equivariance forces real profiles in the inner collar

Rotations act on target by R_β(z,w)=(e^{iβ}z,e^{2iβ}w). An equivariant map has the form u(re^{iθ})=(A(r)e^{iθ},B(r)e^{2iθ}) with complex Lipschitz profiles A,B. Its local slope is radial. Complex conjugation on source and target preserves the boundary data and transforms u into another extension v with L_v=L_u, since reflection preserves the radius. We first show that tightness forces u=v wherever L_u>0.

Put p=(u+v)/2, q=(u−v)/2. The parallelogram identity gives L_(p,q)≤max(L_u,L_v)=L_u. For sufficiently small δ>0, the smooth map F₀(p,q)=p/(1+δ|q|²) on the bounded image of (p,q) has derivative norm at most 1 and strictly less than 1 where q≠0. Indeed

D F₀ D F₀^T=(1+δ|q|²)^−2 I+4δ²|q|²(1+δ|q|²)^−4 pp^T.

Choose δ with 4δ sup|p|²≤1, and write t=δ|q|². The largest eigenvalue is bounded by (1+t)^−2+t(1+t)^−4, which is ≤1 and strictly below 1 for t>0. The composition w=F₀(p,q) agrees with g on the boundary and satisfies L_w≤L_u, strictly at positive-slope points where u≠v. To justify the latter, continuity puts the near-point image in a small convex product ball on which the derivative norm remains uniformly below 1. Any such point would give a strict improvement with no increased slope, contradicting tightness.

The angular derivative of u gives L_u(re^{iθ})≥sqrt(|A(r)|²+4|B(r)|²)/r. This is positive throughout a sufficiently small inner collar by A(1)=B(1)=1 and continuity. Hence u=v there, so A,B are real there, denoted a,b. Shrink the collar so a,b>0 and r<2. No symmetry of the map beyond that collar will be used below.

## 2. Exact strict tail comparison

Write P(r)=(a(r),b(r)) and D=diag(1,2). Let α(r)=|D P(r)|/r. The angular derivative is orthogonal in R⁴ to the radial derivative because the profiles are real; the operator norm almost everywhere in the collar is therefore max{|P'(r)|,α(r)}. At every point, L_u≥α(r) by angular difference quotients.

Given q in the collar, consider the competitor which equals u on r≤q and has profile P(q)(4−r)/(4−q) for r≥q. Its radial speed on r>q is |P(q)|/(4−q), strictly less than α(q) because |P(q)|≤|D P(q)| and q<2. Its angular speed on r>q is

α(q) · q(4−r)/(r(4−q)),

strictly less than α(q). At the splice r=q there is no increase: the unchanged side has local slope bound L_u(q), and the new side has bound α(q)≤L_u(q). Formally the local Lipschitz bound across the interface follows by splitting short line segments or by integrating the piecewise Lipschitz restrictions along segments. The glued map is globally Lipschitz (the two pieces agree on the circular interface; for a cross pair use the first intersection of its segment with the interface), and it agrees with the outer boundary 0.

If some point of radius r>q had L_u>α(q), the decreased slope supremum would exceed α(q), while all increases are ≤α(q). This contradicts tightness. Thus L_u(r,θ)≤α(q) for all r>q. For every r in the collar take q↑r; continuity gives L_u≤α(r), hence L_u=α(r) there. Also α is nonincreasing because α(r)≤α(q) for r>q in the collar.

In fact α is strictly decreasing. If α(q)=α(t) with q<t in the collar, α is constant on [q,t]. The same tail competitor strictly reduces its slope on (q,t), whereas any increase must occur at r≥t, where its slope is bounded by

max{|P(q)|/(4−q), α(q) q(4−t)/(t(4−q))}<α(q).

Thus it is tighter, a contradiction.

We will use the following immediate consequence. Suppose at some q in the collar a competing real profile Q agrees with P at q, is Lipschitz on [q,t] for some t>q still in the collar, and satisfies radial speed |Q'|≤|D Q|/r almost everywhere and |D Q(r)|/r<α(r) for every q<r≤t. Keep u unchanged for r≤q, use Q on [q,t], and then interpolate linearly from Q(t) to 0 at r=4. At q no slope increases for the same splice reason (α_new(q)=α(q)). At t the two sides have local slope at most α_new(t)<α(q). Inside the replacement interval slopes are exactly α_new by continuity and the speed inequality, so all decrease. The only possible increases, on r≥t, have supremum at most α_new(t)<α(q). Meanwhile the decreased supremum is at least α(q) by continuity of α and decreases approaching q. The competitor is strictly tighter. Thus no such Q is allowed in a tight map.

## 3. An a priori Lipschitz profile must solve the greedy ODE

Switch to log-radius s=log r. Write the same real profile as P(s), and let F(P)=|DP|. In the collar, L_u=α=e^(−s)F(P). The operator norm inequality forces |P_s|≤F(P) almost everywhere, since ordinary radial speed is e^(−s)|P_s|. At almost every s,

(d/ds)F(P) = (D²P/F(P))·P_s ≥ −|D²P|.

If at a point s₀ of differentiability this inequality were strict, the smooth trajectory Q starting from P(s₀) and solving

Q_s=−F(Q) D²Q/|D²Q|

has the allowed speed F(Q) and strictly smaller F(Q(s)) than F(P(s)) for every sufficiently small s>s₀, by the first-order expansions at s₀. In ordinary radius this is the forbidden competitor of §2. Therefore equality holds almost everywhere. Since P has positive coordinates, equality in Cauchy–Schwarz and in the speed bound forces exactly

P_s=−F(P) D²P/|D²P|

almost everywhere. The profile is Lipschitz, so integration converts this identity into the integral equation for a continuous smooth vector field. It follows that P is C¹ and then smooth in the collar by repeated differentiation. This smoothness is a consequence of tightness, not an assumed regularity of the extension.

## 4. A third-order feasible improvement of the greedy ODE

Fix any log-radius s₀ in the collar. Reparametrize the greedy trajectory by Euclidean arclength t from s₀. It becomes γ(t), with unit tangent

v(t)=γ'(t)=−D²γ(t)/|D²γ(t)|,    ds/dt=1/F(γ(t)).

Set v₀=v(0), μ=v'(0). Since |v|=1, μ⊥v₀. Also μ≠0: let M=D²=diag(1,4). Differentiating v=−Mγ/|Mγ| gives v'=−(I−vv^T)Mv/|Mγ|. The vector v has both coordinates nonzero (a,b>0), so Mv is not parallel to v.

Define a second unit-speed trajectory η by η(0)=γ(0) and

η'(t)=(v(t)+tμ/2)/|v(t)+tμ/2|.

As v(t)=v₀+tμ+O(t²), v(t)·μ=t|μ|²+O(t²). Hence

|v(t)+tμ/2|²=1+(5/4)t²|μ|²+O(t³),
1/|v(t)+tμ/2|=1−(5/8)t²|μ|²+O(t³).

Subtract γ' and integrate from 0 to t to obtain exactly

η(t)−γ(t)=(t²/4)μ−(5t³/24)|μ|²v₀+O(t⁴).

Set T(t)=|∇F(γ(t))|>0. Then ∇F(γ(t))=−T(t)v(t). Taylor expansion at γ(t) has remainder O(|η−γ|²)=O(t⁴). Moreover

v(t)·(η−γ)=(1/4−5/24)t³|μ|²+O(t⁴)=t³|μ|²/24+O(t⁴).

Consequently

F(η(t))−F(γ(t))=−T(0)|μ|² t³/24+O(t⁴)<0

for every sufficiently small t>0. This is not yet the correct log-radius speed. Define s_η(t)=s₀+∫₀ᵗ1/F(η(τ))dτ and analogously s_γ. Because F remains bounded away from zero and their difference is O(t³), the log-radius difference is O(t⁴). Both s functions have derivative bounded above and below by positive constants; their inverse arclengths at equal s therefore differ by O((s−s₀)⁴). Smoothness gives only a fourth-order change in F from this inverse reparametrization. Thus at equal log-radius the new path Q(s)=η(t_η(s)) satisfies F(Q(s))<F(P(s)) on a small right interval, while |Q_s|=F(Q) exactly. Returning to ordinary radius, the new angular slope e^(−s)F(Q) is strictly smaller and bounds the radial speed. It is precisely the forbidden competitor constructed in §2.

The contradiction proves that no rotationally equivariant tight extension exists.

## 5. Uniqueness consequence and exact limitation

If even one tight extension exists, every rotation of it is another tight extension of the same boundary values, as isometries preserve the local slopes and the tighter relation. The stabilizer subgroup of SO(2) is closed by continuity. It is proper by the theorem, hence finite (the only infinite closed subgroup of the circle is the full circle). Its orbit is therefore uncountable. In particular, no unique tight extension exists for these data.

This addresses the universal uniqueness assertion in Q5.1 negatively. The separate existence question remains unresolved: an arbitrary nonsymmetric extension need not obey the one-dimensional profile reduction, and no argument above rules such extensions out. No full Lean verification is asserted.

AI assistance contributed to the mathematical investigation and exposition.
