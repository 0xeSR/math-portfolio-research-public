# Growing spectral-tail steps near logarithmic boundary

This extends MULTIBIN_SPECTRAL_TAIL_BOUNDARY beyond fixed logarithmic powers under an explicit condition. Fixed d, bounded-coverage full-matching connected graph, arbitrary homogeneous local CPTP, p Choi impurity, a=ln1/p=o(n). Suppose
    R=n²p=o(ln n),
and on the subsequence a<=3ln n set
    S=n/a,   Jslow=ln S/[4(1+R)].
Assume
    ln a / [sqrt(Jslow) ln Jslow] ->0.                  (C)
Then exact same min/actual restart/τ full diamond entropy cutoff t*=2ln d/S(J_N). On subsequence a>3ln n previously proved n²p→0 applies, no condition needed there. Example sufficient R <= ln n/(ln ln n)^(2+δ) for fixed δ>0, vastly closer to arbitrary o(ln n) than fixed log powers. No claim if (C) fails or R∼ln n.

## 1. Adapt prefix parameters to growing number of selected active bins

As in MULTIBIN note, m=ceil(n Jslow), λ=nmp<=ln S/4+o(1), w=nm p(1−p)^(nm−1)~λ e^-λ. R=o(ln n) ensures Jslow→∞ and Jslow<=O(ln n); a=Θ(ln n) on this subsequence. Let
    r=ceil(4 ln a/ln Jslow),    h=sqrt(r sqrt(Jslow)),
    ε=1/sqrt(h sqrt(Jslow)),   B_bins=ceil(h/w),   T=B_bins m.
By (C), r/sqrt(Jslow)→0, hence h/r→∞, h/sqrt(Jslow)→0, ε→0, h ε=√(h/sqrt(Jslow))→0, ε sqrt(Jslow)=√(sqrt(Jslow)/h)→∞. Active indicators count ~h, so ≥r selected active bins and <=2h with high probability (relative concentration, h/r→∞). Here r may grow O(ln ln n), not treated as fixed. Total scalar jump volume b=nTp~h e^λ<=polylog(n) S^1/4=o(S), T=o(t), log B_bins=O(log n).

Canonical one-jump bin splitting proof applies with changed ε: one-copy concentration m ε²/n≈Jslow ε²=√Jslow/h→∞. No-jump martingale exponent ε²/(nm p²)≈n²/(R² h Jslow^(3/2))≥n²/(R² Jslow²)≫n since h<=√Jslow and R Jslow<=ln S/4. Union all bins succeeds. Total prefix approximation B_bins w ε~h ε→0; residual output trace amplification exp[O(b+hε)] = exp[o(S)] as before. Centered suffix Choi error exp(−Ω(S)) and noncentered output closeness hold for R=o(ln n) by same spectral cluster expense O(k ln(2+R))=o(n).

## 2. Iterate more tail steps, no final max concentration needed

Let j0=floor(m/L)−1≥c Jslow fresh moment residue sample count with L=C_bd n. Set α=j0^-1/2. Each tail split of MULTIBIN Section3 applies exactly: actual CPTP active adjoint on PSD X cap4 and trace exp(−u) gives low scalar α'=α+C/j0+Cε plus actual PSD tail cap4, trace exp(−c_* u sqrt(j0)) except failure exp(−Ω(u sqrt(j0))) and own bin-bad probability. Constants absolute depending fixed d,coverage; no dependence on step index. Outside adjoints preserve scalar and op, amplify trace at most exp(o(S)) across ANY subpath, not per layer exponent growing separately. Thus as in prior note choose deterministic exponent recurrence u_{i+1}=c_*' u_i sqrt(j0), absorb outside trace amplification every time since u_i≥Ω(S) and sqrt(j0)→∞. Initial u0=c0 S/2, conditional independence from next selected bin holds after revealing selected bins in backward order. Select r active bins; union failure over r=O(ln ln n) tends0 (smallest exponent Ω(S sqrt j0)). Accumulated scalar
    r α' = O(r/sqrt(Jslow)+r ε+r/Jslow) ->0
because r/sqrt Jslow→0 and r≤h eventually with hε→0. Cap remains4 by actual-tail positive-part trick, no d^r growth.

For large n, c_*' sqrt(j0)>=Jslow^(1/3) because j0>=const Jslow and Jslow→∞. Hence after r steps,
    u_r >= u0 Jslow^(r/3) >= Ω(S a^(4/3)) ≫ n.
After all remaining outside adjoints, tail trace still <=exp(−u_r+o(S)); deterministic op<=D Trτ tail=e^(n ln d−u_r+o(S))→0. Thus no final matrix max step required in this parameter choice. Average patterns/gates and approximation exactly as prior MULTIBIN proof; actual physical prefix op witness→0, Uhlmann full diamond, comparators lower/upper same. This extension remains conditional on (C); no proof claimed for arbitrarily slow divergence of Jslow. AI-assisted research.
