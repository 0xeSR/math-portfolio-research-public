# Exact entropy cutoff at p=κ log n/n² for a small fixed universal κ

This pushes BINARY_SPECTRAL_TREE_FULL_LOG_BOUNDARY into a true Θ(log n) noise class. For fixed local d and constant edge coverage b full perfect matching independent exact-design circuits on connected graphs, there exists κ0=κ0(d,b)>0 such that arbitrary homogeneous local CPTP noise with p=1−λmax normalized Choi, a=ln1/p=o(n), and
    n² p <=κ0 ln n
has exact same full minimum/restart/τ entropy cutoff t*=2ln d/S(J(N)) when t p a→c≠2ln d. In particular EVERY fixed 0<κ<=κ0 at p=κ ln n/n² included. Constant κ0 depends only local dimension/coverage (moment gap), NOT entropy slack c−2ln d. We do not assert all κ, because available long singleton bins vanish for larger total rate.

## 1. Centered suffix extends

The same centered Choi estimate exp(−Ω(S=n/a)) above entropy holds for R=n²p<=κ0 ln n by spectral cluster geometric ratio cost O(k ln(2+R))=o(n) (a≥2lnn−O(lnlnn), k~n/a), exact first-exit boundaries unchanged. Noncentered Choi output closeness also, lower uniform comparator same. Align Uhlmann witness as binary tree theorem. Subsequence a>3ln n covered before; focus a=Θ(ln n), S=Θ(n/ln n).

## 2. Constant but sufficiently long active bins

Let L=C_bd n be fresh moment mixing length. Choose FIXED C0 large, bin m=ceil(C0 n). Then retained residue samples j0=floor(m/L)−1 >=J, where J fixed as large as needed depending d,b. In binary tree raw high-tail step, discard row op penalty ≤d Rcap L/m; choose C0 so d L/m<1/8. Raw threshold Rcap/4 plus discard and O(ε) filter error then <Rcap/2, exact clipping works. High relative trace exponent gain coefficient c2 j0 with c2>0 depending fixed d only (CP mean constant / normalized sample bound), as in Section3 there. Choose J sufficiently large so
    g0=c2 J>1
(e.g.≥2), independent of suffix entropy slack. Conditional θ scales incoming exponent u, not a fixed slack, hence c2 uniform.

Now take κ0>0 small with C0 κ0<=1/4 (adjust rounding for large n, e.g. κ0=1/(8C0)). Then bin scalar mean λ=nmp≈C0 R <=(1/4)ln n, exactly-one weight w~λ e^-λ. Set h=(ln n)^2, ε=n^-1/4, B_bins=ceil(h/w), prefix T=B_bins m. Total scalar volume b=B_bins λ~h e^λ<=polylog n n^1/4=o(S), T=o(t), B_bins w ε~hε→0, log B_bins=O(ln n) on a<=3ln n. All-site pair concentration exponent nm ε²=Ω(n^(3/2))≫n; no-jump martingale exponent ε²/(nm p²)=Ω(n^(3/2)/R²)≫n, since R=O(ln n). Thus direct canonical singleton CP split and independent active indicator surrogate holds with expected diamond error o(1), active count~h, output trace amplification global exp(O(b+h))=exp(o(S)). No dependence of these parameters on entropy slack.

## 3. Binary tree with constant high-gain multiplier

Use exact binary spectral split (actual CPTP output Z<=Rcap I, low=min(Z,Rcap/2 I), high=(Z−Rcap/2 I)_+) from BINARY_SPECTRAL_TREE theorem. Both cap Rcap/2; relative low trace exponent loss ≤ln2+active ℓ_j, high exponent u→>=c2 j0 u>=g0 u with failure exp(−Ω(u j0)) even though j0 only fixed ≥J. This proof uses θ=u/(2d Rcap) so raw high trace exponential in u j0; all constants independent cap/slack. Discard row and filter error controlled by chosen C0 fixed large, ε→0. No final max Chernoff.

Choose
    r=ceil[8 ln(a+e)/ln g0 + ln ln ln(n+e^e^e)] =O(ln ln n)→∞,
active count h≫r. Reveal r selected active bins backward as before, propagate exact binary components, cap mass total4, global additive trace loss budget o(S)+r ln2=o(S). Union ≤r2^r exp(-Ω(S J))→0 (2^r polylog). For H<r/4 high branches, cap mass ordinary Bin(r,1/2) tail→0. For H>=r/4, exponent u>=g0^(r/4)(c0 S−o(S))≥Ω(S a²)≫n, deterministic op≤D τ comp, sum cap≤4 gives zero. Hence surrogate prefix witness smooths, actual prefix diamond-close, Uhlmann full upper, actual restart/τ comparators, lower prior. Every entropy slack fixed positive, no required quantitative relation to κ beyond κ<=κ0(d,b).

This is still a restricted Θ(log n) boundary: κ0 not necessarily large, no arbitrary κ or R≫ln n claim. Further extension needs multi-jump active bin smoothing or shorter effective mixing stretches. Internal binary-tree proof audited by root; this direct constant-j variant awaits separate audit, no priority/Lean/external claim. AI-assisted research.
