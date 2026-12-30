# Refined explicit dense lower coefficient via confined Pauli-support fronts

2026-12-27. Supplement to dense lower proof. Periodic even 1D alternating full Haar or independent exact two-design pair matchings. Strengthens preceding all-singleton lower coefficient at weak retention loss. Not optimal cutoff claim. Prior disjoint-cone lower: Mele-contributed Hexagon v2 Theorem G.1, https://hexagonmath.org/pdf/2612.03973v2 (December22), two fixed product inputs with lattice coefficient a=u/5; our uniform reference comparator test and confined front factor are narrower enhancements.

## 1. Finite front separation matrix

Let u=||B||F²/3∈(0,1] for fixed nonreplacement qubit noise. In Heisenberg squared support transfer, restrict only to terms with NO identity deletions after first Haar. Axis-uniform occupied sites then retain total nonidentity squared weight u each, followed by exact no-deletion heatbath support rule on each active pair. Thus path mass = ordinary no-deletion support probability times u^(sum occupied input counts per paid layer). Start output Pauli axis a with nonzero row square β0². First backward layer contributes singleton mass≥(2/5)β0² as previous proof (noise nonidentity then Haar singleton fraction6/15); conditional on singleton site axes uniform. Thereafter no-deletion support path applies.

For ordinary no-deletion heatbath started singleton, let D_j be separation of gate centers containing current occupied endpoints before next matching row. Exact Markov chain on even nonnegative D, independent of interior pattern: if front gates distinct, each chooses outer wire probability4/5 independently, next shifted center moves outward1 or inward1 on each side. Thus for x=D/2≥1, transition x→x+1, x, x−1 probabilities16/25,8/25,1/25. At x=0 same gate, both outputs probability3/5 implies next front centers separation2, else remain0 probability2/5. This is exact even if interior support has holes. Endpoint site distance differs from center separation by at most1; when D/2≤K, occupied site count≤2K+2.

For integer K≥1 let P_K be substochastic restriction to x∈{0,...,K}, killing jumps to K+1; row0 stay2/5, up3/5; rows j≥1 down1/25,stay8/25,up16/25 (last up killed). Let λ_K spectral radius. Reversible positive diagonal similarity symmetrizes P_K to tridiagonal real matrix with diag(2/5,8/25,...), edge0↔1 entry sqrt[(3/5)(1/25)]=sqrt(3/125), all other offdiagonals 4/25. Gershgorin lower row bounds≥0 (row1 8/25−4/25−sqrt(3/125)>0 when K≥2, interior zero, boundaries positive), so symmetric matrix PSD. Upper row sums≤16/25 (row0 2/5+sqrt(3/125)<16/25; row1 8/25+4/25+sqrt(3/125)<16/25; bulk16/25, last smaller). Principal submatrix j=1,...,K constant tridiagonal has largest eigenvalue (8/25)+(8/25)cos[π/(K+1)], by sine eigenvectors; Rayleigh principle yields
    (8/25)(1+cos(π/(K+1))) ≤ λ_K ≤16/25,
so λ_K→16/25 as K→∞. Irreducible primitive nonnegative P_K with positive diagonal; Perron eigenvector of symmetrized matrix has component at0 strictly positive. Spectral decomposition with nonnegative eigenvalues therefore gives
    (P_K^L)_(00)≥c_K λ_K^L
for every integer L≥0, constant c_K>0 square of normalized Perron vector first component (diagonal similarity preserves diagonal entry of powers). No asymptotic numeric approximation needed.

## 2. Weighted confined return and operational lower

After first backward layer keep singleton component. Starting singleton x=0, run L=d−2 additional backward layers restricted to no-deletion support paths with gate-center separation x_j≤K all along and x_L=0. This event has ordinary probability (P_K^L)00. Every occupied count before those layers ≤2K+2, so retained squared mass ≥u^((2K+2)L) times probability (u≤1). At x_L=0 current endpoints within one upcoming pair, support size1 or2; final extra noise/Haar retains nonidentity weight≥u², then singleton fraction2/5, regardless previous axes (uniform). Thus total expected final singleton coefficient square mass≥
    (2/5)² β0² u² c_K [λ_K u^(2K+2)]^(d−2)
for d≥2, with fixed K. These are positive restricted contributions; actual moment ≥sum. For small d adjust fixed constants as needed. All paths fit backward radius d interval; at d=O(log n) no wrap.

As prior lower, at most3(2d+1) possible singleton input labels per output cone, choose deterministic maximizer of expected coefficient square. Pack Θ(n/(d+1)) disjoint cones, independent actual transfer coefficients δ_i with |δ_i|≤1, so S=Σ δ_i² has variance≤mean and mean≥const_K,Nnoise n [λ_K u^(2K+2)]^d/(d+1)^2. If exponent condition
    d≤(1−ε) ln n/[−ln(λ_K u^(2K+2))],
then S→∞ in probability. Uniform reference bits stored in selected input Pauli eigenstates, output Pauli measurements, statistic Σ δ_i B_i X_i tests true channel vs ANY replacer with error≤8/S (true independent pairs; comparator conditional output arbitrary but reference bits independent), exactly previous proof. Hence minimum half diamond→1 across all comparators. Also retain earlier singleton rate 2u/5. Define explicit lower retention factor
    R_low(u)=max(2u/5, sup_(K≥1) λ_K u^(2K+2)).
For fixed u<1 sup attained at finite K because λ≤.64 and u^K→0; for u=1 sup .64 but any strict coefficient below corresponding limit achieved by finite K. Thus any depth coefficient c<1/[−ln R_low(u)] guarantees min half diamond→1. This is rigorous improved LOWER, not exact threshold formula.

## 3. Weak-noise limit

As u→1 (ν=1−u↓0), choose K≈ν^−1/3 (integer). Cos inequality 1−cos x≤x²/2 gives λ_K≥16/25−O(K^-2), and u^(2K+2)≥1−(2K+2)ν by Bernoulli. Hence
    R_low(u)≥16/25−O(ν^(2/3)).
Conversely R_low(u)≤16/25 (singleton factor≤.4, λ_K≤.64, u≤1). So derived lower-factor tends exactly16/25, and guaranteed logarithmic lower coefficient tends 1/ln(25/16)≈2.24 as fixed noise becomes arbitrarily weak. Prior all-singleton factor2u/5 yields weak limit 1/ln(5/2)≈1.09; Mele G.1 fixed product lattice bound u/5 yields1/ln5≈.62. Our actual optimal mixing coefficient may exceed derived lower and remains unknown. Upper absolute asymptotic coefficient from separate proof not matched; all order limits fixed noise then n→∞.

No historical-priority or sharp coefficient assertion. AI-assisted research and writing.
