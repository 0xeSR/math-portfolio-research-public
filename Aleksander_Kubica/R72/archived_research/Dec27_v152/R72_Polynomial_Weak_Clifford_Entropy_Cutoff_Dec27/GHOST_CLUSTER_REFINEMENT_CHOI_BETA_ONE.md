# Ghost-cluster refinement: exact Choi entropy threshold for all fixed β>1 arbitrary CPTP

This improves Sections1,4–6 of TEMPORAL_REGULARITY_NONUNITAL_CENTERED. Its complete upper for β>3/2 remains unchanged (predictable pair-twirl prefix variance), but CENTERED+NONCENTERED Choi exact entropy upper now all fixed β>1, matching arbitrary-comparator full lower. No full upper β<=3/2 claimed. Main change: charge at most (1+1/K) lost pair clusters per ghost rather than2, by strengthening physical-history temporal regularity across bounded numbers of ghosts.

Fixed β>1 with a=ln1/p~β ln n. For β>=4/3 prior proof sufficient; choose a fixed integer K>=2 large enough, if β<2, that
    (2−β)(1+1/K)−β <0
(equivalently (2−β)/K <2(β−1)). Possible for every β>1. All constants may depend on this fixed β via K. Strengthen crowded definition: original physical event crowded if another event of same history within time 2K L0, where L0=A ln n as prior moment-tail cutoff, unchanged. Because K fixed, pair matching probability bound in Section1 and forced-event boundary remains exp[−Ω(δ S ln n)] for δ=1/sqrt ln n, np K L0→0. Thus multivariate first-exit term exp−ΩS and actual atypical CP Choi mass exp−ΩS unchanged.

## Refined deterministic cluster deficit

Within each spectral Q/E cluster, split at LONG internal E gaps (>L0) as before. In each resulting short chunk, ignore ghost events when forming ordered ORIGINAL event list (good, one-side defect, common overlap). Split this original list between consecutive original events ONLY if at least K ghost events occur between them in the full chunk sequence. Each such split consumes K distinct ghosts from disjoint gaps between consecutive original events, so number extra run splits ≤g_bad/K. Remaining original runs have consecutive original event time gaps ≤K L0: between them fewer than K ghosts, at most K original consecutive short gaps, each ≤L0 (same-row 0 allowed). Any sliding triple then contains two same-color events within2K L0, so previous crowded inequality run length l<=2+3 crowded unchanged with stronger definition. Bad runs with any crowded count total good≤5 C_crowd. Clean runs length≤2; common overlap shares both histories, so if it has any other original event in clean run within K L0, both crowded contradiction. Thus clean overlap singleton zero good; clean run containing one-sided defect contributes ≤1 good, total ≤d_bad.

Count clean good-only original runs:
- Pure-good non-singleton spectral clusters c_g, no ghosts, splitting long gaps gives total ≤c_g+L_pure runs.
- Defect-containing cluster with L_C long gaps and g_C ghosts, ignoring ghosts except deserts gives ≤1+L_C+g_C/K original runs. If cluster has any original defect, at least one run not good-only, so good-only count ≤L_C+g_C/K. If cluster has only ghost defects (no original defect), then if it has good events its g_C>=1, so good-only count ≤1+L_C+g_C/K<=L_C+g_C(1+1/K). If no original events, count0. In all cases clean good-only runs <=L_C+(1+1/K)g_C.
Each contributes at most2 goods. Summing yields in no-pure-singleton case:
    Gd <=2 c_g+2 L_long+2(1+1/K)g_bad+d_bad+5 C_crowd.
Thus h=floor(Gd/2) satisfies
    h−c_g <=L_long+(1+1/K)g_bad+d_bad/2+(5/2)C_crowd.
Compared earlier 2g term, reduced ghost loss near1 per ghost. This is deterministic, including same-time ordering; long gap and ghost-separated runs count upper even empty/duplicate splits.

## Entropy compensation

All weighted spectral cluster counting unchanged except no-singleton ratio cost for ghosts now [C(2+R)]^((1+1/K)g). Sum ghost probability weights <= (C Mloc p²)^g/g! times ratio, hence
    Σ_g weighted <=exp[C Mloc p² (2+R)^(1+1/K)].
Since Mloc p²=Θ(S p), and for β<2 p R^(1+1/K)=n^{(2−β)(1+1/K)−β+o(1)}→0 by K choice (for β>=2 trivial bounded R or subpoly), exponent=o(S) thus exp(o(n)). Long gap n^-4 weights pay R per long, crowded spend exp(o(n)), one-sided defects excess p^{d/2} pays R^{d/2} because p R=n²p²→0, common overlaps p^s exact no extra ratio, ghost tail g>=k_- paid p^k_- as earlier. Thus q-scaled no-singleton amplitude <=q p^floor((k+l)/2) exp(o(n))=exp(-Ωn) above true entropy coefficient. Singleton errors still exp(-Ωn) for any β>1. Multivariate first-exit exp(-ΩS) unchanged. Centered actual Choi E||J−Φτ⊗τ||1<=exp(-ΩS), noncentered I/q trace→0 via positive domination baseline1+O(S p), and arbitrary comparator full lower below entropy, all fixed β>1.

For β>3/2 predictable pair-twirl full prefix upgrade already proven. For 1<β<=3/2 the remaining gap is operational fixed-witness smoothing; exact Choi now no ghost-count restriction. Historical priority unconfirmed; no full claim in this range. AI-assisted research.
