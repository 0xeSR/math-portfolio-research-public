# K147: factorial face weights — two giant faces and an exact critical digon threshold

**New written theorem for an exceptional family**, not arbitrary-weight macroscopic classification. Source KMSW arXiv:1511.04068v2 Remark 1 after Theorem6. Take fixed unit boundary lengths (encoding from origin to origin), and face weights a_k=(k!)^κ for k≥2, any κ>0. These all have radius zero but fall outside the earlier superlinear growth sufficient condition `log a_k=k g(k)`, `min_s 2N[g(N)−g(N−s)]/s−9log(N+1)→∞` (factorial g(k)≈κ log k−κ has bounded local gap). All limits below are along integer N≥2, all admissible.

**Theorem.** Let F be number of face moves, let K_(1)≥K_(2) be the two largest face degrees. Then for every κ>0,

1. F=o_P(N), both K_(1)/N and K_(2)/N tend to 1; the total degree of the other faces is o_P(N). The same holds almost surely under any coupling since fixed positive-fraction failure probabilities are summable. On each compact interval inside (0,1), the scaled contour N^−1 S_floor(Nt) converges uniformly almost surely under any coupling to (t,1−t). This is interior uniform convergence, not a claim of continuous endpoint limit, since the two giant jumps occur near endpoints.
2. If κ>1/2, the unique two-face word (0,N−2), then N−2 southeast steps, then (−(N−2),0) has probability tending to one; more precisely probability of any other word is asymptotic to 2^κ N^(1−2κ). This exact-word conclusion is almost sure eventually under any coupling if κ>1.
3. If κ=1/2, F−2 converges to Poisson(√2), and with probability tending to one every other face is a digon (degree2). In particular the two-face word has probability tending to exp(−√2), and the two large faces each have degree N−(F−2) on the same event.
4. If 0<κ<1/2, probability of the unique two-face word tends to zero, although (1) remains true. The finer count law is established in the final section below.

## Proof

### Exact constraints and reference word

For a word of N steps let F≥2 be the face steps and L=N−F the southeast steps. Each face width w=k−2 is at most L: horizontal share ≤# preceding southeast steps, vertical share ≤# succeeding southeast steps, their sum ≤L. Return to origin forces sum widths=2L, hence sum face degrees=2N. This also shows F≥2 for N>1 (if F=1 then 2L≤L forces N≤1). Put s=F−2, so L=N−s−2. There is exactly one word with F=2, since both widths must equal L, the first face must supply all the vertical share and the second all the horizontal share, no southeast step can precede the first or succeed the last. Its weight W0=(N!)^(2κ).

### Exponential localization of F and of the two largest widths

Since the integer function w↦log((w+2)!) has increasing adjacent increments log(w+3), a sum over w_1,...,w_F with 0≤w_i≤L, sum2L is maximized at L,L,0,...,0. To see this, whenever two entries are strictly between 0 and L, move one unit from the smaller to the larger; increment in objective nonnegative, and sum squares strictly increases, so terminate with at most one nonsaturated entry. Sum2L is multiple of L, hence none if L>0; when L=0 assertion trivial. Thus any word at fixed s has weight ratio to W0 bounded by

`[(N−s)!/N!]^(2κ) · 2^(κs)`.

For s≥εN, the factorial ratio contains at least floor(εN/2) reciprocal factors ≥N/2 (for 0<ε≤1). Total number of words ≤32^N: choose face positions in ≤2^N ways and encode their 2F nonnegative shares summing to 2L≤2N in padded 2N slots, with at most binom(4N,2N)≤16^N possibilities. Therefore the total weight of s≥εN divided by W0 is exp(−c_εκ N log N) for all large N. In particular F=o_P(N), with summable errors at fixed fractions.

Choose the two largest-width faces (break ties deterministically) and denote their widths L−a, L−b, in chronological order, where a,b≥0. Denote t=a+b; sum of the other widths is exactly t. We prove the total weight of t≥δN divided by W0 is exponentially small. Restrict initially to F≤εN for small ε chosen depending on δ,κ; the complementary event just treated is negligible even relative to W0. If t≥δN, the smaller giant width ≤L−δN/2, hence every degree other than largest is ≤N−δN/2. Those other degrees total at least N because the largest itself ≤N. Thus

`Σ_f k_f log k_f ≤ 2N log N + N log(1−δ/2)`.

It suffices to consider δ in (0,1). The uniform elementary Stirling estimate log(k!)=k log k−k+O(log(k+1)) gives for the log weight contrast after cancellation of linear terms an upper bound

`κ N log(1−δ/2)+ O_κ(F log(1+2N/F)+log(N+1))`,

using Jensen on the sum of logarithmic errors. For F≤εN this is ≤−c_δκ N when ε sufficiently small. At fixed F, exact overcount of all words by binom(N,F)binom(2N−1,2F−1) follows from selecting their face positions, then their 2F ordered nonnegative shares summing to 2L=2N−2F. Entropy of these two binomial factors is exp(N o_ε(1)) uniformly F≤εN; e.g. binom(n,k)≤(en/k)^k and x log(e/x)→0 as x↓0. Summing at most N choices of F and taking ε smaller if necessary shows total weight relative to W0 ≤exp(−c'_δκ N). Hence t=o_P(N) with summable fixed-fraction errors.

Both giant degrees N−s−a,N−s−b are N−o(N), and other degrees sum t+2s=o(N). For geometry note there are at most t southeast steps before the first giant, since Y starts zero and preceding small faces have total vertical share at most t; likewise at most t southeast steps after the last giant, by X ending zero. Thus first giant occurs at step ≤s+t+1 and last within s+t+1 steps of end. First giant horizontal share ≤t and second giant vertical share ≤t. Between them, cumulative changes due to all small faces have total L¹ norm ≤t; the number of southeast steps up to step j differs from j by at most F=s+2. It follows uniformly for j strictly between the giant steps that X_j=j+O(s+t+2) and Y_j=N−j+O(s+t+2). Fixed interior intervals eventually lie between giants under any coupling by Borel–Cantelli from the exponential estimates, yielding (1).

### Refined exact count with s,t fixed

For s≥1 and t≥0, overcount the choices of words as follows:
* choose the s small-face positions in binom(N,s) ways;
* choose the first and second giant positions each in ≤s+t+1 possibilities (previous paragraph);
* choose deficits a,b with a+b=t in t+1 ways;
* choose first giant horizontal share and second giant vertical share at most t, so ≤(t+1)^2 ways; their remaining shares are determined by widths;
* choose all 2s small-face shares nonnegative summing to t, in binom(t+2s−1,t) ways.

These might count impossible words or extra choices, but include every actual word with its chosen giant pair. Thus count ≤

`binom(N,s) (s+t+1)^2 (t+1)^3 binom(t+2s−1,t)`.

Write f(w)=(w+2)!/2 for w≥0. It is supermultiplicative: f(u+v)/f(u)=product_{i=1}^v(u+2+i)≥product_{i=1}^v(2+i)=f(v). Hence product of small-face factorials ≤2^s f(t)≤2^s(t+2)^t. For s+t<N, the ratio of two giant factorials to (N!)² is bounded by

`[(N−s)!/N!]² (N−s−t)^−t`.

Indeed a+b=t and every factor removed from each (N−s)! is at least N−s−t. Let W(s,t) be total weight of such words. It follows that

`W(s,t)/W0 ≤ binom(N,s)(s+t+1)^2(t+1)^3 binom(t+2s−1,t) · 2^(κs)[(N−s)!/N!]^(2κ) [(t+2)/(N−s−t)]^(κt).`       (★)

The expression in square brackets with exponent zero is 1. For s≥1, crude factors obey `(s+t+1)^2≤4^(s+t)`, `(t+1)^3≤8^t`, `binom(t+2s−1,t)≤2^(t+2s)`, hence their product ≤16^s 64^t. Fix ε>0 so small (depending only on κ) that `64[2ε/(1−2ε)]^κ<1/2`. For sufficiently large N and 1≤s≤εN, 0≤t≤εN, bound binom(N,s)≤N^s/s!, factorial ratio ≤[(1−ε)N]^−s and t+2≤2εN. Thus

`W(s,t)/W0 ≤ (C_κ N^(1−2κ))^s/s! · 2^(−t)`,     (★★)

where C_κ=16·2^κ·(1−ε)^−2κ. The omitted region s>εN or t>εN has total weight relative to W0 at most exp(−c_κ N) by the exponential localization above. This is a normalization statement, not merely small probability under an unknown partition function. For each fixed s≥1 and each fixed t≥1, (★) yields the sharper ratio bound O_{s,t,κ}(N^{(1−2κ)s−κt}).

When t=0, all extra widths vanish and the two giant widths equal L. Deleting digons recovers the unique two-face word of length N−s; conversely inserting s zero moves into any s of the N positions produces exactly one feasible word. This proves the exact weight ratio

`W(s,0)/W0 = binom(N,s) · 2^(κs) [(N−s)!/N!]^(2κ)`       (†)

for 0≤s<N−2. At s=N−2 all widths zero and designation of giants may be ambiguous; no formula needed there, it is in the exponentially small region. For fixed s the right side of (†) is asymptotic to `(2^κ N^(1−2κ))^s/s!`. For s=0 exactly one baseline word and t=0.

### Critical threshold

If κ>1/2, let λ_N=N^(1−2κ)→0. Sum (★★) over s≥2 and t≥0 to get O(λ_N²). For s=1,t≥1, divide (★★) by λ_N and use summable domination in t and sharper fixed-t bound from (★), which tends to zero; sum is o(λ_N). Omitted region exponentially small. Finally (†) with s=1,t=0 equals `2^κ N^(1−2κ)` exactly. Thus Z_N/W0=1+2^κ λ_N+o(λ_N), and probability any other word asymptotic to 2^κ λ_N. Summability for κ>1 gives the asserted eventual exact form under any coupling.

If κ=1/2, (★★) dominated by C_κ^s/s! times 2^−t. Fixed s,t≥1 terms tend to zero by (★); for t=0 their limits are (√2)^s/s! by (†). Dominated summation over the localized region and exponential omitted region show Z_N/W0→exp(√2), weighted probability of t≥1 goes to zero, and point masses for s converge to e^(−√2)(√2)^s/s!. This proves (3).

If κ<1/2, (†) at s=1 gives a single family with mass ratio 2^κ N^(1−2κ)→∞, hence baseline weight probability→0. The global two giant and interior contour result did not use κ≥1/2, so still holds. No claim of Poisson in this regime.

All arguments use exact combinatorial counts, elementary inequalities and entropy estimates on the known weighted quadrant encoding. No additional regular variation or stochastic scaling input. No full Lean or exhaustive literature priority assertion. The existing K147 source's broader exceptional-weight clause remains open for arbitrary irregular sequences.

## Further subcritical precision: exact asymptotic number of excess faces for every κ<1/2

The fourth bullet above can be sharpened without a new input. For 0<κ<1/2 put μ_N=2^κ N^(1−2κ). Then `(F−2)/μ_N→1` and `t/(F−2)→0` almost surely under any coupling (ratio defined 0 at s=0). In particular almost all the extra faces are digons, even though their number diverges. Also `log(Z_N/W0)~μ_N`. Both fixed-positive-fraction deviation probabilities are exponentially small in μ_N, so the a.s. claim follows Borel–Cantelli. This does **not** claim Poisson fluctuations of s in this range, only the exact LLN scale and constant.

Proof: the t=0 weight ratio (†) has exact alternative expression

`(μ_N)^s/s! · ∏_{i=0}^{s−1}(1−i/N)^(1−2κ)`.

Since κ<1/2 the product ≤1; at s=floor μ_N=o(N), its log magnitude is O(s²/N)=o(μ_N) and Stirling for s! gives log of the first factor =μ_N−o(μ_N). Thus `Z_N/W0 ≥ exp(μ_N−o(μ_N))`.

For the upper bound, the first binomial/factorial factors of (★) are exactly the preceding expression, bounded by μ_N^s/s!. Bound `(s+t+1)^2(t+1)^3` by `(2N+1)^5`, and take a small constant ε>0 depending on κ and the δ below. Restrict to s,t≤εN; omitted total weight relative to W0 ≤exp(−c_κ,ε N) already proved. Fix δ>0. When t≤δs, the elementary binomial estimate gives

`binom(t+2s−1,t) ≤ exp(h(δ)s)`,  `h(δ)=δ log(e(2+δ)/δ) →0`.

This follows from `(e(2s+t)/t)^t` for t>0 and monotonicity of x log(e(2+x)/x); for t=0 the inequality is automatic. The final factorial ratio factor `[(t+2)/(N−s−t)]^(κt)` is ≤1 for ε small and N large. Summing over at most N+1 t values costs only a polynomial N^6. When t>δs, the binomial bound is instead `[e(1+2/δ)]^t`. For any q in (0,1), choose ε so small that `e(1+2/δ)[2ε/(1−2ε)]^κ≤q`; then the product of binomial and final ratio is ≤q^t. Its sum over t>δs is ≤q^(δs)/(1−q). Combining, for each s≥1 in the localized region, and some polynomial P(N) with coefficients depending on fixed parameters, the summed normalized mass is at most

`P(N) (μ_N)^s/s! · (exp(h(δ)s)+q^(δs)/(1−q))`.

Summing over all s≥1 and adding the unique s=0 baseline and omitted weights gives `log(Z_N/W0) ≤ μ_N exp(h(δ))+O(log N)` for every δ>0. Sending δ↓0 proves logarithmic equivalence since μ_N grows as a positive power of N.

To derive LLN, fix ζ∈(0,1). In upper/lower deviations `s≥(1+ζ)μ_N` or `s≤(1−ζ)μ_N`, bound normalized mass by the same `P(N)` factor times the sum of `(μ_N exp(h(δ)))^s/s!` on the respective deviation (since q^(δs)≤exp(h(δ)s)). The s=0 term 1 is harmless. Apply exponential tilting to this power series: for upper deviation use θ=log(1+ζ)>0, for lower use θ=log(1−ζ)<0, giving upper bound

`P'(N) exp(μ_N[e^(h(δ)+θ)−θ(1±ζ)])`.

At h(δ)=0 the bracket is strictly smaller than 1 for both signs (the function u−u log u uniquely maximized at u=1). Choose δ small so it remains ≤1−c_ζ. Divide by the lower weight bound exp(μ_N−o(μ_N)); polynomial factors log N=o(μ_N) and omitted region negligible. This proves exponential probability bound and the almost-sure s/μ_N→1 assertion.

Finally for any fixed δ>0, the t>δs mass bound alone sums to `P(N)/(1−q) exp(μ_N q^δ)`. Because q^δ<1, dividing by the same lower bound gives exp(−c_δ μ_N) for all large N. The event s=0 cannot cause t>δs; localization omitted mass negligible. Thus t/s→0 a.s. under any coupling. The number of nondigon extra faces is at most the total extra width t, so their proportion tends to zero. All claimed constants and scales are exact; no additional phase transition for this LLN is assumed or implied.
