**Sai Suhas Rangineeni** — Research supplement (December 24, 2026)

**Verification and scope:** Sections on renewal pressure, fixed-depth spectral CLT and uniform persistent-cut-regime concentration independently mathematically audited PASS. No late-time pressure or full Lean formalization claimed.

# Exact fixed-depth renewal pressure for actual Born normalized posterior spectrum

Ordinary even periodic nearest-neighbor Haar-projective circuit, d≥2, fixed integer depth t≥1 and fixed 0<p<1, maximally mixed input purified by product EPR. All gate/mask/outcome labels retained in defining posterior. This proves a renewal expression and analyticity near β=1 for the **averaged spectral moment of the normalized posterior under actual Born law**. It is an annealed-in-record average of already normalized spectra, NOT a quenched log moment nor a surrogate unweighted network partition function; no replica continuation or late-time uniform pressure claim. Natural logarithms inside derivatives, bits for entropy.

## 1. Persistent segments and exact independence of their state ensembles after marginalizing redundant crossing controls

Let n=L/2≥2 candidate bonds be the inactive first matching (active second matching). A cut is persistent if both endpoints monitored after every one of t layers. Candidate bonds are disjoint pairs of physical sites, so indicators iid Bernoulli π=p^{2t}. Conditional on a specific cut set, cut-pair masks fixed all monitored; every noncut pair's 2t mask variables have their original independent Bernoulli law conditioned on not-all-monitored, independently across candidate pairs.

If k≥1 cuts exist, the circular segments between consecutive cuts have even lengths 2ℓ_i, where spacings ℓ_i positive integers sum n. First layer has no gate across any cut, so product EPR initial state and internal first-layer instruments factor across segments. For every later crossing gate at persistent cut, both endpoint input physical states known computational pure states from previous monitor, and both output sites measured rank one. Its branch operator on fixed product input yields prescribed output product states times scalar Haar matrix element (as in the exact separator factorization). Global normalized pure reference+physical state thus factors over segments; each segment vector may be constructed using internal gates/records and resetting its crossing endpoint(s) to their own recorded basis outputs, ignoring crossing scalar/gate labels.

For independence of the **distribution of those normalized segment states**, integrate out these crossing Haar gate controls (not the crossing outcomes). They do not enter any normalized segment state's construction, and their prior is fresh independent Haar. For any known product input at a crossing, expected squared amplitude of each product computational output is 1/d² exactly. Consequently crossing pair outcomes, after integrating its fresh control, are independent uniform single-site labels, independent of all earlier records (conditional fixed mask pattern). Different crossing gates disjoint within a layer and independent. Internal layer operations act on separate segment quantum states, with independent internal gate labels and independently selected masks per segment as above. Induction over layers shows the reduced record distribution needed to construct normalized segment states factors over segments, conditional on cut positions. The original fine classical labels including crossing controls can remain statistically correlated; integrating them is legitimate for this spectral moment because the conditional normalized state is independent of them once the endpoint outcomes are fixed. No replacing actual Born law or asserting full fine record independence.

Define ρ_seg,ℓ as normalized reference (or physical) posterior on a segment of 2ℓ sites with the following exact law: endpoints at the two bounding cut bonds monitored throughout; all ℓ−1 internal candidate pairs are noncuts (their masks independently conditioned not-all-monitored); internal gate/outcome dynamics actual Haar/Born; boundary endpoints at crossing times reset to independent uniform recorded computational basis states. This law depends only on ℓ,d,p,t, not other segment lengths or positions (even translation). It also applies when the ring has exactly one cut: the two segment endpoints are joined by that same persistent crossing gate, but their known pure inputs and averaged Haar+both measurement outcomes give independent uniform outputs just as two separate bounding crossings; the normalized full segment state does not depend on crossing control. Thus no exceptional single-cut weighting. ℓ=1 is valid open two-site segment; physical L=2 ring degeneracy irrelevant (n≥2). If there are zero cuts, keep separate full-ring term, no factorization claimed.

For real β>0 set z_β(ℓ)=E Tr ρ_seg,ℓ^β. Bounds d^{-2ℓ(β−1)}≤z≤1 if β≥1, and 1≤z≤d^{2ℓ(1−β)} if β≤1. Conditional cut pattern moment of global tensor-product posterior is exactly product over segments of z_β(ℓ_i).

## 2. Exact cyclic renewal expression and pressure

Let Z_n(β)=E_actual Tr ρ_{L,t}^β, L=2n. Zero-cut contribution Z_n^0 is between 0 and [(1−π)d^{2 max(1−β,0)}]^n. Set
w_β(ℓ)=π(1−π)^{ℓ−1} z_β(ℓ),  W_β(x)=Σ_{ℓ≥1} w_β(ℓ)x^ℓ.
For k≥1 cuts with spacing composition ℓ_1+...+ℓ_k=n, cut pattern probability π^k(1−π)^{n−k}, and segment moment product as above. Count ordered compositions by distinguished anchor cut: n possible anchor positions and any ordered ℓ-composition specify the cut set and distinguished cut uniquely; each physical cut set counted k times (including equal/repeated lengths, no symmetry exception). Hence exact
Z_n(β)−Z_n^0(β)
= Σ_{k=1}^n (n/k) Σ_{ℓ_1+...+ℓ_k=n} Π_i w_β(ℓ_i).       (1)
For formal power series of cut contribution defined by (1), including artificial n=1 coefficient if desired,
Σ_{n≥1}(Z_n^cut/n)x^n = Σ_{k≥1} W_β(x)^k/k = −log(1−W_β(x)).
This equality excludes zero-cut ring term.

Define ordinary open renewal u_n=Σ_{k=1}^n Σ_{ℓ_1+...+ℓ_k=n}Πw, u_0=1. All weights positive for real β>0. Since 1≤n/k≤n, u_n≤Z_n^cut≤n u_n. Also u_{n+m}≥u_n u_m by injectively concatenating ordered compositions with a renewal at n. Thus lim_n (1/n)ln u_n exists by superadditive Fekete (finite because weights bounded exponentially). Its exponent is negative ln of radius of convergence of Σ_n u_n x^n=(1−W_β(x))^−1 by Cauchy-Hadamard and existence of limit.

## 3. Analytic root near one and zero-cut term negligible

At β=1, z_1(ℓ)=1 and W_1(x)=πx/[1−(1−π)x], W_1(1)=1, ∂_xW_1(1)=1/π>0. Each z_β(ℓ) is holomorphic for Re β>0: define eigenvalue power exp(β ln λ), zero eigenvalues contribute0, and on every compact Re β>0 domain use |Trρ^β|≤Trρ^{Reβ}≤d^{2ℓ max(1−Reβ,0)} for dominated integral. Joint series W analytic in a complex neighborhood of (β,x)=(1,1) since choose |x| near1 and |Reβ−1| small so (1−π)|x|d^{2|Reβ−1|}<1. Analytic implicit function theorem gives simple root R_β near1 with W_β(R_β)=1, real positive for real β near1 by uniqueness and conjugation. For real β, W positive coefficients increasing on positive domain, unique root before convergence radius in that neighborhood. For |x|<R_β, |W_β(x)|≤W_β(|x|)<1; at positive R_β, simple pole of (1−W)^−1. Thus its exact convergence radius R_β. Renewal exponent from §2 is −ln R_β.

By continuity from β=1, shrink neighborhood so (1−π)d^{2 max(1−β,0)} < 1/R_β. Therefore zero-cut contribution upper bound exponentially smaller than cut contribution, even though no conditional spectrum of zero-cut ring analyzed. Actual normalized-posterior averaged moment pressure exists and equals
Φ_t(β)=lim_{L even→∞} L^{-1} log₂ Z_{L/2}(β)=−(1/2) log₂ R_β
for real β in that neighborhood, real analytic there (analytic continuation of root locally). Neighborhood depends on p,d,t and may shrink badly as π=p^{2t}→0. No uniform-in-t analyticity radius.

## 4. Entropy derivative and actual spectral concentration

z'_1(ℓ)=E Trρ lnρ=−ln2 E S(ρ_seg,ℓ). Differentiate W_β(R_β)=1 at β=1:
R'_1=π ln2 E_{ℓ~Geom(π)} E S(ρ_seg,ℓ),
where geometric ℓ≥1 has weights π(1−π)^{ℓ−1} and Eℓ=1/π.
Thus Φ'_t(1)=−(π/2) E_geom S_seg =−h_t.
To verify last equality without exchanging derivative/thermodynamic limit, count entropy by anchor cut. Each anchor candidate is cut with probability π; conditional on cut, next cut distance ℓ has geometric law truncated at n (mass (1−π)^{n−1} at ℓ=n if no other cuts). Add expected entropy of that outgoing segment for each cut, no factor 1/k because summing individual entropies over each anchor. Divide by 2n, zero-cut contribution ≤log₂d (1−π)^n, and use segment entropy≤2ℓ log₂d to pass to geometric limit. This equals h_t defined from actual mean full posterior entropy.

Let W_L=−log₂ λ_eig when one eigenvalue is sampled with its spectral mass from actual normalized posterior (first draw actual Born record, then spectral eigenvalue). Exact E 2^{u W_L}=Z_{L/2}(1−u). Pressure derivative at u=0 equals h_t. For any fixed ε>0 choose small positive u in analytic neighborhood with Φ_t(1−u)<u(h_t+ε/2); Chernoff gives Pr(W_L/L≥h_t+ε)≤2^{−cL+o(L)}. Negative u similarly gives Pr(W_L/L≤h_t−ε)≤2^{−c'L+o(L)}. Thus both actual expected high/low eigenmass tails exponentially small at fixed t. This agrees with earlier segment-coloring concentration and supplies exact pressure/root and rates, not a late-time claim. p=0 or t=0 gives trivial mixed π pressure −(β−1)log₂d; p=1 all physical sites projected each layer gives pure reference posterior, pressure0. No novel general renewal theory claimed; specific exact reduction uses persistent Haar crossing independence after integrating redundant recorded controls.

## 5. Quasi-power and spectral central limit theorem (fixed t)

The renewal expression gives an additional exact asymptotic. Choose a fixed circle radius R0 with 1<R0<1/(1−π). At β=1, 1−W_1(x)=(1−x)/(1−(1−π)x) has exactly one zero in |x|<R0, simple at1, and no pole/zero on circle. W_β analytic uniformly in |x|≤R0 for sufficiently small complex |β−1| by earlier geometric bound. Rouché gives exactly one simple zero R_β there. Factor 1−W_β(x)=(1−x/R_β)H_β(x), H_β analytic zero-free on disk, H_β(0)=1. Choose analytic log H_β continuously on disk; uniform bounds on a slightly smaller fixed radius R1>sup|R_β| follow by shrinking β-neighborhood and compactness. Then generating identity −log(1−W)=−log(1−x/R_β)−log H_β gives
Z_n^cut(β)= R_β^{-n}+O(n R1^{-n})
uniform complex β near1, by Cauchy coefficients. Zero-cut moment analytic and uniformly bounded by [(1−π)d^{2 max(1−Reβ,0)}]^n, which after shrinking neighborhood is O(R1^{-n}), since R1<1/(1−π). Finite n=1 artificial coefficient has no asymptotic effect. Therefore full Z_n has same quasi-power expansion and exponentially small relative error uniformly near1.

Let ℓ~Geom(π), and W_seg=−log₂ λ sampled by spectral mass from segment posterior (both actual segment record and spectral eigenvalue sampled). Its exponential moments near0 jointly with ℓ finite: conditional moment at u is z_{1−u}(ℓ)≤d^{2ℓ max(u,0)}, geometric ℓ tail. Put Ψ(u)=−(1/2)log₂ R_{1−u}, analytic near0. Root equation is E 2^{u W_seg−2ℓ Ψ(u)}=1. Differentiate at0: Ψ'(0)=h_t, and
Ψ''(0)=ln2 · E[(W_seg−2h_tℓ)^2]/(2 Eℓ).
Actual whole-ring spectral surprisal W_L has E 2^{u W_L}=Z_{L/2}(1−u). Uniform quasi-power plus Taylor at u=i v/(ln2 sqrt L) proves characteristic-function convergence
(W_L−h_t L)/sqrt L ⇒ Normal(0, V_t),
V_t=E[(W_seg−2h_tℓ)^2]/(2 Eℓ).
This is a CLT for spectral sampling under the actual Born record law (not just entropy across records). It is nondegenerate for 0<p<1 and fixed t≥1: ℓ=1 has positive geometric probability and both sites monitored throughout, hence segment posterior pure, W_seg=0. Also h_t>0: choose ℓ>t with all interior sites unmonitored and both bounding endpoints monitored throughout, a positive-probability mask pattern compatible with all internal candidates noncut. Segmented instrument's monitoring can reveal at most 2t log₂d bits of reference info (chain rule on the at most two endpoint monitor outcomes per layer; any fresh uniform boundary reset labels carry no immediate reference info, boundary controlled gates unitary). Initial entropy 2ℓ log₂d, so this allowed pattern has strictly positive average segment entropy. Thus at ℓ=1, W_seg−2h_tℓ=−2h_t≠0, proving V_t>0. p=0,1 trivial degenerate cases. Constants and CLT fixed t only; analytic neighborhood and separator density may shrink with t.

## 6. Uniform renewal-reward concentration while persistent cuts abound

The exact renewal representation also gives a uniform-in-depth two-sided spectral tail in regime nπ=n p^{2t}→∞, with no uniform analytic-root neighborhood needed. Let (ℓ,W) have the geometric-segment spectral law above, for the current t. Then E(W−2h_tℓ)=0 exactly for every t. Dimension alone gives P(W>2ℓ log₂d+x|ℓ)≤2^{−x} for x≥0. Put Z=W−2h_tℓ, |Z|≤4ℓ log₂d+X with X=(W−2ℓ log₂d)_+ whose conditional tail uniformly exponential. Elementary geometric mgf derivatives and conditional exponential tail integration give E[Z² e^{u|Z|}]≤C_d/π² whenever |u|≤c_d π (choose c_d small; E ℓ² e^{4u logd ℓ}≤C/π² uniformly, conditional E X^j e^{uX} uniformly bounded). Centering and Taylor e^{uZ}≤1+uZ+u² Z² e^{|uZ|}/2 imply
E e^{u Z}≤exp(C_d u²/π²), |u|≤c_d π.
All constants independent of t,π.

Condition that candidate bond 1 is a cut. Generate iid geometric spacings ℓ_i and independent conditional segment spectral draws until their cumulative length reaches/exceeds n. Every completed segment before the final one has original iid (ℓ_i,W_i); the last is truncated to remaining length r≤ℓ_i and draw its reward conditionally on that length independently. This is exact cyclic Bernoulli cut model anchored at bond1, using geometric memorylessness and independent segment law; endpoint wrapping imposes forced next cut after n. Number of actual cuts under this conditioning =1+Bin(n−1,π), so with probability≥1−e^{−c nπ} it is ≤ceil(2nπ+1) when nπ large. For magnitude of completed centered sum, use iid Z_i exponential supermartingale and maximal Chernoff bound up to N=ceil(2nπ+1) draws: for fixed 0<ε≤1, choose u=c'_d ε π of either sign, yielding
P(max_{j≤N}|Σ_{i≤j} Z_i|>ε n) ≤2 exp(−c''_d ε² nπ).
This does not condition iid draws on final count; simply apply maximal bound and union count exceptional event. Final truncated segment r is last gap before anchor; P(r>a|anchor)≤(1−π)^{floor(a)−1} for a≥2 by absence of cuts, and its W_tail conditional tail ≤2^{−x} above 2r log₂d. Thus |W_tail−2h_t r| exceeds ε n with probability≤C_d exp(−c_d ε nπ), adjusting constants. Hence anchored P(|W_total−2h_t n|>2ε n)≤C_d exp(−c_d ε² nπ).

Unconditioned bad event with any cut is union over possible distinguished anchors: by even translation same anchored probability, multiply by nπ. No-cut event contributes ≤(1−π)^n≤e^{−nπ}. Therefore for sufficiently large nπ and any fixed ε>0 (cap at1 in estimates),
P_actual,spectral(|W_L/L−h_t|>ε) ≤ C_d(1+nπ) exp(−c_d min{ε²,1} nπ),   n=L/2.
This is uniform along t=t(L) with L p^{2t}→∞ (e.g. logarithmic window below separator threshold) and centers the exact finite-depth thermodynamic h_t, not only h∞. It cannot extend to winding T≫log L by this mechanism: actual no-persistent-cut probability approaches one when L p^{2T}→0. No late-time pressure/varying-t CLT claimed here.

## AI disclosure
This research and manuscript were developed with AI assistance. Independent mathematical audit here refers to separately conducted proof review, not external peer review or complete machine formalization.
