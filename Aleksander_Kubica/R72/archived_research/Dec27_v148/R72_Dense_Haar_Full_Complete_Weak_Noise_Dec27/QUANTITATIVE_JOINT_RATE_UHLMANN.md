# Quantitative weak-noise joint regime via tagged reset weight and local hypercontractive prefix

2026-12-27. Candidate refinement of universal fixed-noise coefficient. Uses primary Mele-contributed Hexagon v2 Lemma D.2 (localizing its previously credited hypercontractive argument) and standard Uhlmann fidelity; does not require harmonic prefix or exponential-in-1/ν onset. Precise restricted joint regime, not arbitrary vanishing noise. Periodic even 1D alternating full pair matching, independent Haar/exact 2-design.

## Statement

There exist absolute constants C,c,ν0>0 such that for any fixed or n-dependent nonunitary qubit channel with dissipation ν=1−||B||F²/3∈(0,ν0], problem size n even, accuracy/failure ε,η∈(0,1), sufficient depth
    d ≥ C [ ln(n/(εη)) + ν^-1 ln( 2+ν^-1+ln(n/(εη)) ) ]       (1)
achieves actual-restart full half diamond≤ε with probability≥1−η, whenever the constructed suffix+prefix fitting intervals below have size<n. More concretely choose ℓ and T as specified in Sections4–5, and require n>4ℓ+4m+2T+O(1); additional layers preserve attained error. For ν≥ν0, prior Mele v2 Theorem1 gives absolute O(log(n/(εη))) depth, no fitting restriction. All constants in weak-regime (1) absolute, no fixed-noise-only hidden onset besides explicit log/inverse factors.

In particular for ε,η fixed or inverse-polynomial in n, and **restricted joint weak-noise** ν_n≥A ln ln n/ln n for any fixed A>0 (for sufficiently large n), (1) gives O(log n) depth with constant depending at most A and target polynomial exponents, even if ν_n→0. Fitting then automatic. No assertion for arbitrary vanishing ν_n, e.g. previously proved entropy-budget counterexample at AD γ≈sqrt(ln n/n) and logarithmic depth. For fixed ν, leading asymptotic coefficient absolute and prefix T=o(log n).

Primary comparison: Mele-contributed *Only the last O(log n) layers matter*, https://hexagonmath.org/pdf/2612.03973v2 (Dec22), Thm1 Eq(1) already all-reference arbitrary-connectivity upper O(ν^-1 ln(n/(εη))) under coverage; Prop E.1 lattice joint regime sufficient C_D[ν^-1 ln(2+nν)+max(1,(nν)^-1 ln(1/(εη)))]. Their Lemma D.2 supplies hypercontractive moment growth used here, and Lemma D.1 bounded positive operator from Choi/Stinespring comparison. Our narrower 1D result uses tagged cone absolute weight decay and LOCAL dimension moment-growth, plus prep-aligned Uhlmann comparison; improves joint dependence when noise tends zero slowly. Not novelty of Θ(logn) base. Go et al arXiv:2612.34989v1 Appendix F reset cone profile explicitly credited in previous notes.

## 1. Quantitative tagged suffix constants

Let u=1−ν, b=||b_vec||, g=1+b², B2=u(2g+3u)/5. For weak ν≤1/20, CP bias inequality 3ν≥4b−b² and b≤ν implies b≤3ν/(4−ν)≤(4/5)ν. Also
    1−B2=[8ν−3ν²−2b²+2ν b²]/5 ≥(3/2)ν
by b²≤16ν²/25, ν≤1/20. And
    g²−1=2b²+b⁴ ≤(13/10)ν².
Thus fixed point s_*²=1+(g²−1)/(1−B2) ≤1+(13/15)ν, and
    u s_*² ≤1−(2/15)ν.
Choose integer margin
    m=ceil(ν^-1 ln(240/ν)).
Recurrence error s_m²−s_*²=B2^m(16−s_*²)≤16 e^-νm≤ν/15. Hence for s=s_m,
    s²≤1+ν,     u s²≤1−ν/15,     s≥g.
In particular tag damping ζ=us≤sqrt u (since u s²<1), so −ln ζ≥ν/2. No-deletion front area block argument from SELF_CONTAINED_UNIVERSAL_PROOF.md Sections5–6 then chooses block L=O(1/ν) with absolute per-time damping exponent c_*>0. Its prefactor exp(O(L)). Conditional background profile gives
    Z_ℓ≤[3·9·4^(8m+2)] s^(2ℓ) E[ζ^tag_area]
        ≤exp[C_1(m+ν^-1)] exp[−(c_*−ν)ℓ].
Choose absolute ν0 sufficiently small ν0≤c_*/2. Denote c_z=c_*/2 absolute. Thus for all weak channels
    Z_ℓ ≤ exp[C_2 ν^-1 ln(2/ν)] exp(−c_z ℓ).               (2)
Constants independent bias orientation. Source exact 2-design support moments suffice. Margin and tag constants quantitative; no harmonic onset needed.

## 2. Bounded positive operator aligned to prepared local baseline

Consider suffix first matching pair reset A and previous disjoint resets D_prev; enlarged forward cone channel F_C on I with M_c=2ℓ+4m wires, outside Λ_A reordered before cone, never touches A, prep interval J width k≤4ℓ+4m. All as prior proof. Let baseline
    σ_I= [Λ_A D_prev(τ_n)]_I.
This depends only outside suffix gates (D_prev deterministic; actually preserves τ_n), independent of inside cone gates and of entire prefix. For fixed suffix, consider two channels F_C and F_C D_A on I. Purify σ_I on some R0; their two output states on I⊗R0 have trace-norm difference d_σ. Previous exact reset inequality (source Go F8) valid arbitrary reference:
    d_σ² ≤ Tr[σ_I Q_C],  Q_C=Σ_P [(id−D_A)†F_C†(P)]²,
and conditional inside expectation Q_C=Z_ℓ I for exact designs. Therefore E_suffix d_σ≤sqrt(Z_ℓ), by conditioning outside and Jensen.

Choose common Stinespring isometries V,W for the two channels (pad environments as needed). Apply to purification σ. Uhlmann theorem gives an environment unitary on one dilation (absorb into W) so overlap of purified output vectors is real nonnegative root fidelity F of those two output states. Define
    M0=(V−W)†(V−W), 0≤M0≤4I_I.
Then
    Tr σ_I M0=2(1−F)≤d_σ
by Fuchs–van de Graaf. For ANY other input ρ on I⊗R (arbitrary reference, possibly chosen from gates), purify further and apply these same aligned V,W; trace distance between pure vectors ≤Euclidean norm, partial trace contracts. Hence square of HALF trace distance between F_C and F_C D_A outputs on ρ ≤Tr[ρ_I M0]. This is pointwise all-input bound, alignment chosen for baseline only, no assumption worst probe equals baseline.

Set on full cut-system observable
    M=D_prev† Λ_A†(M0⊗I_Ic).
Positive ≤4I since adjoints unital CP. Supported on prep interval J: outside-only circuit depth≤ℓ, support of adjoint grows ≤1 per layer; D_prev local product resets no range increase. By trace duality,
    Tr_τn M=Tr[σ_I M0]≤d_σ,
where Tr_τn normalized trace. Thus E_suffix Tr_τn M≤sqrt Z_ℓ. Although M depends on all suffix gates (inside through aligned isometries, outside through σ/prep), it is independent of prefix. No nonlinear covariance assertion about M0 (which would fail for generic exact design laws); only linear covariance of Q_C used to estimate d_σ. For measurability one may select canonical sqrt-Choi dilations then polar-decomposition unitary alignment with deterministic kernel basis; alternatively conditional estimate below holds for each fixed suffix for any chosen optimal alignment, RHS measurable d_σ, no joint selection needed.

For prefix channel Φ_T, the full reset difference G=Φ_suffix(id−D_A) D_prev Φ_T, arbitrary density input ξ_SR. After prep, trace-distance² bound from M0 gives
    ½||G||diamond ≤ ||Φ_T†(M)||op^(1/2).                  (3)
Indeed each input half trace norm²≤Tr[ξ_S Φ_T†M]≤op norm, take supremum over density probes including all references. Thus uniform complete error controlled by positive bounded local suffix-dependent operator, not Q_C's huge norm.

## 3. Localize credited hypercontractive prefix to interval size O(ℓ+T+m)

Mele v2 Lemma D.2 Eq(D5), Section D.3, https://hexagonmath.org/pdf/2612.03973v2 pp17–19, for q=2 and full coverage b_cover=1: s0 consecutive layers grouped with noise on INCOMING wires (forward gate Ad_U ∘ N^⊗n), no final output noise, independent exact designs. Set h=1+ν/(16 ln2), s0=ceil[ln(k_dim ln2)/ln h] for k_dim sites. For any positive M fixed independent of these gates, normalized Schatten 2-norm to expected op inequality
    E ||P†(M)||op² ≤ e ||M||_(2,τ)^2.
Their proof uses two-copy averaged HS contraction against product depolarizing, scalar Jensen at higher powers, and normalized hypercontractivity. We explicitly credit this prior lemma, not claim new.

Our physical prefix has forward layers N^⊗n Ad_Uj. In backward order, first apply terminal noise adjoint to M:
    M1=(N†)^⊗n(M),
then T−1 grouped maps (N†)^⊗n Ad_Uj† for j=T,...,2, then final U1† conjugation preserving op norm. These grouped maps exactly adjoints of INCOMING noise+gate layers from Lemma D.2 (preceding physical noise shifted to next gate). Full perfect matching every layer gives coverage1. M1 positive ≤4I and still supported on J. Its normalized trace satisfies
    Tr_τ M1=Tr[M N^⊗n(τ_n)]≤(1+b)^k Tr_τ M
since M supported k sites, local N(τ)≤(1+b)τ, others trace1. Also ||M1||_(2,τ)²≤4Tr_τ M1.

To apply D2 with local dimension instead of n, choose an even interval of K sites containing J and its backward (T−1)-neighborhood, plus ≥2 buffer sites at each end: K≤k+2T+O(1), K<n under fitting assumption. Unwrap periodic ring locally. Create artificial periodic K-site chain, matching parity inherited from physical interval; if gate crosses artificial endpoints, supply independent exact-design gate to complete matching. Keep all actual gates inside backward causal cone, other gates may fill independently from same prescribed designs or any exact design. Noise all sites fixed. Because starting observable M1 supported on J and unital adjoints preserve identity off support, each backward grouped layer acts nontrivially only within its backward neighborhood; modified gates at artificial boundary never touch support in T−1 steps. Thus artificial ring propagated operator equals actual one (tensored identity on outside interval), SAME op norm. Normalized Schatten norm of M1 relative K equals full normalized norm (identity outside support). All artificial draws independent; averaging op norm unchanged since unused.

Choose
    T=ceil[C_3 ν^-1 ln(2+ℓ+m+ν^-1)]+1
with large absolute C3. Then T−1≥s0(K): write A=2+ℓ+m+ν^-1, K≤O(ℓ+m+T)≤C'A ln A, so ln(K ln2)≤C'' ln A; ln h≥cν absolute on ν≤1, choose C3 sufficiently large (ln C3 growth harmless). If grouped steps exceed s0, apply Lemma D2 to first s0 in backward order and use unital CP op contraction for remaining; all gates independent conditional suffix M. Thus
    E_prefix ||Φ_T†(M)||op² ≤ e ||M1||_(2,τ)²
                          ≤4e (1+b)^k Tr_τ M.
Taking suffix expectation and using Section2,
    E ||Φ_T†M||op² ≤4e (1+b)^k sqrt Z_ℓ.
By (3) and Jensen,
    E[½||G||diamond] ≤[4e (1+b)^k sqrt Z_ℓ]^(1/4).       (4)
No factor growing with cone Hilbert dimension (only terminal-noise trace factor); actual/reference supremum taken pointwise in (3).

## 4. Choose suffix length, telescope cut resets

By k≤4ℓ+4m, b≤ν, and (2), RHS(4) ≤
    const exp[ν(ℓ+m) + (C_2/8)ν^-1 ln(2/ν) − (c_z/8)ℓ].
Choose absolute ν0 smaller if needed ν0≤c_z/16, so exponent ≤−(c_z/16)ℓ+O(ν^-1 ln(2/ν)). This holds uniformly every first-suffix pair reset and previous disjoint resets. Telescope all n/2 pair resets: total channel vs suffix replacer Φ_suffix(τ_n) has expected half diamond ≤n times bound (4). Actual restart half diamond at most twice that (replacer trace difference bounded by same channel difference). Therefore choose
    ℓ=ceil[C_4 ( ln(n/(εη)) + ν^-1 ln(2/ν) )]
large absolute C4, margin m as Section1, prefix T as Section3. Then expected actual-restart half diamond≤εη, Markov gives probability≥1−η error≤ε. Require fitting n>4ℓ+4m+2T+O(1), ensures all enlarged cones and artificial prefix intervals fit. Any further CPTP continuation preserves achieved actual-restart error for each realization, no exponential statement beyond fit.

## 5. Depth estimate and order-of-limits comparison

Set x=ln(n/(εη)). With m=O(ν^-1 ln(2/ν)), ℓ=O(x+ν^-1 ln(2/ν)), T=O(ν^-1 ln(2+ℓ+m+ν^-1)). Since ln(2+ℓ+m+ν^-1)=O(ln(2+ν^-1+x)) (absorb log log(2/ν)), total depth ℓ+T satisfies (1). All constants absolute for ν≤ν0. For ν≥ν0, prior Mele Thm1 rate p/(96 b_cover) with b_cover=1 already absolute, no need new argument.

For ε,η inverse-poly n and ν≥A ln ln n/ln n, x=O(log n) and ν^-1 ln(2+ν^-1+x)=O_A(log n). Fitting holds eventually since ℓ,T,m log n. This is a proved restricted joint weak-noise logarithmic regime, broader than fixed-noise order but still far from arbitrary ν_N→0; no contradiction to entropy-budget lower. At fixed ν, T=O_ν(log log n), asymptotically smaller than ℓ∼absolute log n. Stronger quantitative bound than previous harmonic prefix's enormous onset. Prior Proposition E.1 ν^-1 ln(2+nν) can be better/comparable in other regimes, and covers lattices of any dimension/coverage; our theorem narrower architecture and fitting. Do not claim universal joint dominance or noise-independent optimal coefficient.

All external lemmas explicitly credited; new deductions are tagged absolute reset weight, prep-state aligned Uhlmann bounded operator, and localized hypercontractive prefix. No historical-priority claim or formal verification. AI-assisted research and writing.
