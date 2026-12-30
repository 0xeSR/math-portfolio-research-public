# Exact annealed impurity-moment spectra and subexponential purification-tail laws in complex and real Haar dynamics

Written December 24, 2026. This is a consequence of the independently audited complex/real global rank-two spherical potential and native high-monitoring analytic renewal/freezing theorems. No Lean formalization or external priority assurance. Natural logs.

Sources already independently audited:
- /agent_notes/quantum_dec24_global_haar_exact_renyi_root_spectrum_330.md
- /agent_notes/quantum_dec24_global_orthogonal_exact_renyi_freezing_330.md
- /agent_notes/quantum_dec24_native_high_monitoring_renyi_analytic_renewal_freezing_326.md
- /agent_notes/quantum_dec24_native_orthogonal_high_monitoring_freezing_memory_330.md

For any normalized state σ define impurity ε(σ)=1−λmax(σ). This is zero exactly at a pure state and lies in [0,1]. The present results concern positive powers of this impurity, not a Rényi entropy itself, and distinguish its additive component version from the actual whole-system value.

## 1. Statements

GLOBAL model: fixed finite D≥2, fixed mixed initial state rank≥2, independent fresh global complex Haar U(D) and arbitrary efficient finite instrument K_y (one Kraus per fully retained outcome). Or real Haar O(D) with real symmetric initial density and real K_y. iid external instrument randomization as in previous theorems allowed, independent of Haar/history with its identity retained. Actual Born trajectories throughout. Let b_*=1 for complex and b_*=3/4 for real. Let Γ_b be the previously proved exact positive-order mean entropy temporal root (with its freezing for b≥b_*). In particular for 0<b<b_*, Γ_b=Σ_y E X_y^(1−b)W_y^b for appropriate complex/real Haar columns, and Γ_b=Γ_* for b≥b_* (Γ_* is critical).

Then for EVERY fixed positive moment order b>0,
lim_(t→∞) [E ε(ρ_t)^b]^(1/t)
= Γ_b for 0<b<b_*,
= Γ_* for b≥b_*.
For b below critical there are two-sided positive constant-factor bounds in t. Above critical the exact root, not constant factors, is asserted. The trivial pure initial case has zero impurity forever, and Γ_*=0/1 cases are addressed below. In addition for 0<Γ_*<1 and fixed initial mixed state, there exists finite A>0 so with y_t=A sqrt(t ln(t+1)),
lim_(t→∞) [Pr_actual(ε(ρ_t)≥exp(−y_t))]^(1/t)=Γ_*.
This is an exact rate at an explicitly subexponential impurity cutoff, NOT a claim for every threshold tending to zero or a specified constant impurity threshold.

NATIVE model: ordinary 1D alternating nearest-neighbor pair gates, complex Haar U(d²) or real Haar O(d²), independent projective site monitoring probability p=1−q, q fixed sufficiently small as in respective analytic renewal theorem, all recorded actual outcomes, initial maximally mixed π physical. For each fixed T and finite even L, use its measured-wire gauged component decomposition, and let σ_C be the normalized conditional physical posterior of each active component C (one touching bottom and live top), with pure inactive components contributing zero. Define the ADDITIVE component moment density
J_(T,b)=lim_(L→∞ even) L^(-1) Eπ Σ_{active C} ε(σ_C)^b.
This exists for every fixed b>0,T; not the impurity of the whole physical state divided by L. Let r_a(q) be the previously proved exact native mean entropy temporal roots. Then
lim_(T→∞) J_(T,b)^(1/T)=r_b(q) for b<b_*, and =r_*(q):=r_(b_*)(q) for b≥b_*.
Also there exists A depending only on fixed d,q,field such that with y_T=A sqrt(T ln(T+1)), the thermodynamic-first expected COUNT DENSITY of active components whose impurity≥exp(−y_T) has temporal root exactly r_*. The lower already comes from single-top-root selected barrier assemblies.

Finally for the actual whole finite-ring posterior ε_total=1−λmax(ρ_Q(T_L)), at T_L=floor(c ln L), fixed c>c_*=-1/ln r_*, put β=1+c ln r_*<0. For every fixed b≥b_*,
Eπ ε_total^b=L^(β+o(1)).
For c<c_*, ε_total→1 in probability and all fixed positive moments →1, by already audited min-entropy concentration. No claim at c=c_* or about b below b_* in the late log-time regime. This rare-event global-moment statement uses the component density theorem, finite-ring truncation and genuine independence of spatially separated selected events. It is not an encoded-input lifetime beyond the prior native theorem, and no inference to low monitoring or joint growing d.

## 2. Fixed-basis pair comparison directly with impurity

Let normalized A be a reference density on fixed dimension k≤D or k≤d as appropriate, and choose an arbitrary fixed orthonormal basis (real if field O). Pad with zeros to fixed k. Put ε=1−λmax(A), and for each principal coordinate pair A_ij track the spherical potential for an entropy parameter b:
- complex field: g_b for 0<b<1 from previous global Rényi proof; at b_*=1 use g_crit(u,v)=uv ln(u/v)/(u−v).
- real field: g_(2b−1) for 0<b<3/4 from previous real spherical proof; at b_*=3/4 use g_crit corresponding to z=1/2.
Write F_b(A)=Σ g_b(A_ij) with this parameter convention for subcritical b and F_*(A) for critical potential. In particular rank-deficient 2×2 pairs have zero potential, and for a pure full state all pairs vanish. All potentials are concave, homogeneous, coordinatewise increasing, and ≤Tr(pair)/2. Thus F_b and F_*≤(k−1)/2 on trace-one. They have exact conditional rank-two propagation under fresh Haar and exact slab scalar laws proved previously.

For 0<b<b_*, there are finite positive constants c,C depending on fixed k,b such that
c ε^b≤ F_b(A)≤ C ε^b.
At critical there are instead
c ε^{b_*}≤ F_*(A)≤ C ε^{b_*}(1+ln(1/ε))  (ε>0),
with zero at ε=0. For the comparison lower with b in a small closed interval [b_*−δ_0,b_*] (interpreting critical g at endpoint), one can choose c independent of b.

Proof upper: every pair's smaller eigenvalue v is ≤λ_2(A)≤ε by interlacing, and larger u≤1. For below-critical b, both prior spherical formulas give g_b(u,v)≤C_b u^(1−b)v^b≤C_b ε^b. At real critical g_*(u,v)≤C u^(1/4) v^(3/4)(1+ln(u/v))≤C v^(3/4)(1+ln(1/v)). At complex critical, if u≥2v the ratio u/(u−v)≤2 gives g_*≤2v ln(u/v)≤2v ln(1/v). If u<2v then g_*≤(u+v)/2≤(3/2)v. Thus in either field gcrit≤C v^{b_*}(1+ln(1/v)), bounded above by C' ε^{b_*}(1+ln(1/ε)) for v≤ε (elementary monotonicity near zero, otherwise compact bound). Sum finitely many pairs, handling zero v by continuity.

Proof lower: write ε>0 small ≤1/(2k) and select a diagonal i with A_ii≥1/k. If e is principal eigenvector, (1−ε)|e_i|²≥A_ii−ε≥1/(2k). Therefore sum of determinants D_ij=det A_ij over j≠i equals (A−A²)_ii≥ε/(2k). Each of these pair compressions has u≥1/(2k) and u≤1. The spherical potential lower g_b(u,v)≥m_b u^(1−b)v^b=m_b u^(1−2b)D_ij^b gives F_b≥c ε^b, since b≤1 and Σ D_ij^b≥(Σ D_ij)^b. For b near critical the scalar m_b can be chosen uniformly positive: complex formula (1−r^s)/(s(1−r))≥1 for s=2(1−b)∈(0,1] by concavity of r^s; real I_z(r)≥1 for real z≥0; both critical limits satisfy the same lower. In particular complex critical g_*≥v (harmonic mean lower by smaller eigenvalue) and real critical lower follows from I>=1. The u exponent bound is uniform over b in that compact interval. Away from purity, compactness and continuity in A and b (including critical potential by its integral definition) give a positive minimum of F_b, since Σ determinants=(1−Tr A²)/2≥ε/2 and thus at least one pair has positive determinant, strictly positive g for all b in interval. This proves uniform lower; for arbitrary fixed subcritical b use the same argument with its own constant.

Consequently writing Y=−ln ε on mixed states, for small fixed δ>0 and b0=b_*−δ,
F_b0(A)/F_*(A) ≥ c exp(δY)/(1+Y),
ε^b/F_*(A) ≥ c exp(−(b−b_*)Y)/(1+Y) for b≥b_*,
with first c uniform in δ sufficiently near0. These comparisons depend on fixed reference dimension only. Unlike comparison using a single pair's radial variable, the full F tilt controls the full impurity ε even for high moment order b>1.

## 3. GLOBAL exact moments and quantitative critical tilt

Fix reference eigenbasis of initial purification (real in O case), and keep same pair projections for all trajectories. Rank never grows. Prior exact homogeneous scalar law gives, below critical and at critical,
E F_b(ρ^R_t)=Γ_b^t F_b(ρ^R_0),
E F_*(ρ^R_t)=Γ_*^t F_*(ρ^R_0).
For fixed mixed initial, F_*(ρ0)>0 and F_b(ρ0)>0; conditional physical/reference spectra coincide. Thus below-critical comparison proves the asserted moment roots and constant factors immediately. Critical comparison gives upper moment for every b≥b_* since ε^b≤ε^{b_*}≤C F_*.

Assume 0<Γ_*<1. Tilt the actual history measure through t by density F_*(ρ^R_t)/(Γ_*^t F_*(ρ0)), a normalized probability measure P_t^*. On its support ε>0 (pure state makes every potential zero), and
E_t^* [F_(b_*−δ)/F_*]
=(Γ_(b_*−δ)/Γ_*)^t [F_(b_*−δ)(ρ0)/F_*(ρ0)].
The missing pure-state histories contribute zero to numerator; all probabilities are original Born before this mathematical tilt. By holomorphic spherical coefficient extension and critical evenness, ln(Γ_(b_*−δ)/Γ_*)≤C_0 δ² for δ>0 sufficiently small, with C_0 a fixed positive constant (increase if necessary). Initial ratio bounded uniformly near δ=0 by continuity. Section2 then gives for y≥1/δ,
P_t^*(Y≥y) ≤ C_1(1+y) exp(C_0 δ² t−δ y).
Indeed e^(δY)/(1+Y) is increasing for Y≥y when y≥1/δ−1; apply Markov with the uniform lower ratio c.

Choose y_t=A sqrt(t ln(t+1)) and δ_t=y_t/(2C_0 t) for sufficiently large t. Then δ_t↓0, y_t≥1/δ_t for large t, and exponent equals −A² ln(t+1)/(4C_0). Choosing A sufficiently large that A²/(4C_0)>1 gives P_t^*(Y≥y_t)→0. This proof uses a uniform-in-δ moment ratio and analytic expansion, not only separate fixed-δ asymptotics. Thus Y/t→0 with explicit sublinear cutoff under the critical tilt.

For b≥b_*, use Section2 ratio on Y≤y_t:
E ε_t^b = Γ_*^t F_*(ρ0) E_t^*[ε_t^b/F_*]
≥ c Γ_*^t F_*(ρ0) e^{−(b−b_*) y_t}/(1+y_t) P_t^*(Y≤y_t).
The equality ignores pure histories where ε^b=0. Temporal root liminf≥Γ_*, since y_t=o(t); match upper. Moreover since F_*≤(D−1)/2 on all states,
Pr_actual(ε_t≥e^-y_t)≥ [Γ_*^t F_*(ρ0)/((D−1)/2)] P_t^*(Y≤y_t).
Conversely by Markov and critical moment upper, this probability ≤ e^{b_* y_t} E ε_t^{b_*}≤C e^{b_* y_t} Γ_*^t. Take temporal roots to obtain exact slow-purification-event rate. No inference for a fixed positive impurity cutoff follows from this bound alone.

If Γ_*=0, all nonzero effects rank-one (almost surely for random instruments), so impurity vanishes after first step, all positive moment roots zero. If Γ_*=1, prior theorems show all effects scalar, so conditional eigenvalues and ε constant on every nonzero branch; all roots one. For fixed mixed input the slow-event probability then eventually one since y_t→∞. Pure input excluded in nonzero-rate statements.

## 4. NATIVE additive component moment roots and selected-component probability

For fixed small q in prior native all-order analytic renewal domains, each conditional full posterior is (after exact source-gauge reparametrization) a tensor product of independent component posteriors; normalized impurity itself does not add on tensor products. Define J as specified via sum over active components; component root reward ε(σ_C)^b/o_C ∈[0,1] since o_C≥1. The same stopped-BFS tail and local-shape comparison ensure thermodynamic-first J exists for all b>0,T. Pure/inactive components contribute zero. This is a graph-weighted probability observable with physically meaningful full-stage component marginals (component controls relabeled measure preserving); total entropy and global maximal eigenvalue invariant under that reparametrization.

Upper moment bounds: on a component with at least one barrier, the reference rank after first bottleneck is at most d. Fix basis there, use Section2 upper control ε^b≤C F_b when b<b_*, or ε^b≤ε^{b_*}≤C F_* above critical. Exact scalar slab propagation for the corresponding potential, and expected nonincrease across endpoint/general efficient instruments, give the same normalized component root upper product (all endpoint factors discarded, F≤(d−1)/2). For zero-barrier components trivial root bound≤1. Thus the previously audited renewal convolution upper bounds J_(T,b)≤C(q,b) (r_b)^T below critical, or J≤C(q,b) r_*^T above. No rank cap on arbitrary zero-barrier components.

Lower for b<b_*: restrict to unique-top-root components formed by fixed two-gate prefix, one-gate suffix and arbitrary interior irreducible sequence. Their occurrence weights multiply exactly at barriers, selected events disjoint. In each normalized pure reference branch choose a fixed basis after first prefix gate (rank d and π_d), so F_b=(d−1)/2 initially independent of b. Every subsequent clean endpoint factor and every interior slab contributes its exact scalar. Integrating over selected masks and actual Born histories, the summed full pair potential per root is EXACTLY
M_(T,b):=E[1_selected F_b(A_T)]
= [(d−1)/2] q³ p⁵ λ_b² U_(T−3,b)(q).
The reference basis choice is shared by all b, depending only on the first history if needed. This formula uses the selected full root component final reference A_T of rank≤d, not a single projected pair. By Section2 two-sided comparison ε^b≥c F_b and unique top root, J≥c M_(T,b), proving matching roots below critical. The same exact selected formula holds for F_* and the analytic potential parameter on both sides of critical (but actual higher-order entropy/moment root frozen).

For b≥b_*, use selected joint mask-record subprobability tilted by F_*(A_T)/M_(T,*), normalizing to probability P_T^*. Exact expectation ratio is
E_T^*[F_(b_*−δ)/F_*]=M_(T,b_*−δ)/M_(T,*).
For fixed q and δ near0, the analytic simple-pole coefficient asymptotic proved in the prior renewal is UNIFORM on a small closed real parameter interval around critical. To justify this uniformity explicitly: the normalized generating series is jointly holomorphic near critical real order and w on the disk used for Rouché. The unique simple root w(b,q) varies analytically and continuously. Shrink order neighborhood so a common radius R_0 lies strictly between every such root and the original outer Rouché circle. Subtract the simple pole with residue [w ∂_w𝒜]^-1, jointly analytic and positive bounded above and below on the real compact neighborhood. The remainder is holomorphic on the common disk, uniformly bounded on |w|=R_0 by continuity/compactness and the separation from any pole after subtraction. Cauchy gives an exponentially smaller uniform coefficient remainder. Therefore
M_(T,b_*−δ)/M_(T,*)≤C exp[T ln(r_(b_*−δ)/r_*)]≤C exp(C_0 δ² T)
for small δ≥0 and all sufficiently large T, uniformly in δ. The last inequality uses the already audited analytic evenness and zero derivative of critical potential root (complex or real). Endpoint λ_b² positive continuous and fixed mask powers independent of b, thus included in C.

Apply the exact same quantitative tilt argument as Section3 with Y=−lnε(A_T), using uniform fixed-d pair comparisons. For y_T=A sqrt(T ln(T+1)) and A large, P_T^*(Y≤y_T)→1. Then for b≥b_*,
J_(T,b)≥E[1_selected ε(A_T)^b]
≥ c M_(T,*) e^{−(b−b_*)y_T}/(1+y_T) P_T^*(Y≤y_T),
which yields liminf≥r_*; match upper. This proves the native additive moment root for every b>0, not because impurity is additive (it is not), but because J is explicitly the sum of component moments.

Additionally define expected count density N_T(y)=lim_L L^(-1) EΣ_active 1_{ε(σ_C)≥e^-y}. Its existence follows by bounded component root reward/stopped-BFS as before. The selected unique-top-root events alone give
N_T(y_T)≥Pr(selected and ε(A_T)≥e^-y_T)
≥ [M_(T,*)/((d−1)/2)] P_T^*(Y≤y_T)≥c(q,d) r_*^T
for all sufficiently large T (selected shape events are disjoint). Conversely N_T(y_T)≤e^{b_* y_T} J_(T,b_*)≤C e^{b_* y_T} r_*^T. Exact root r_* at this explicit cutoff follows. This is a count density of unusually mixed components, not probability of a whole large system being unpurified.

## 5. Actual whole-system moment law at logarithmic time

Let ε_total=1−λmax(ρ_Q(T)) for finite ring under π Born input, without dividing by L. On every gauge-factorized component branch the global normalized posterior eigenvalue satisfies
λmax(ρ_Q(T))=∏_C λmax(σ_C)=∏_C (1−ε_C),
where inactive measured/pure components contribute factor1. Hence ε_total≥any ε_C and ε_total≤Σ_C ε_C. For b≥b_* (critical b_*≤1), the upper
ε_total^b≤ε_total^{b_*}≤(Σ ε_C)^{b_*}≤Σ ε_C^{b_*}
holds pathwise by monotone powers and concavity/subadditivity of x^b_* for x≥0. Finite-ring expectation of the right side is at most L J_(T,b_*)+C L (16q)^M for any M<L/4−O(1), by stopped-BFS truncation and local lift, uniformly T. At T=floor(c ln L), c>c_* and β=1+c ln r_*<0, take M=ceil(A_0 ln L) large enough to make tail negligible relative L r_*^T, and use J upper ≤C r_*^T. This gives E ε_total^b≤L^(β+o(1)).

For lower use the selected unique-top-root event from Section4 with impurity at least e^-y_T. For each fixed root its infinite-line probability is ≥c(q,d) r_*^T for large T. Intersect with component contained within M spatial radius of root, losing at most C(16q)^(M−O(1)) by large-component bound (spatial escape implies many edges). Choose A_0 larger if needed so this loss is negligible relative r_*^T. The truncated event is a local mask decision plus local component-gauged Born observable, including its canonical selected shape parsing, and finite ring event has identical probability by lift for L>4M+O. Fix a set of N≥c L/M terminal roots with pairwise cyclic distances >2M+O(1). Their truncated event indicators are jointly independent: disjoint local mask neighborhoods, and conditional on all masks, nonzero local events use distinct component ensembles factorized by measured-wire gauge (exact same independence argument as audited concentration). Outside components unconstrained. For a uniform probability lower p0=c' r_*^T, the chance at least one selected truncated event occurs is at least
1−(1−p0)^N ≥ Np0/2
for large L, since Np0≤C L r_*^T/M→0 in the chosen β<0 regime. No assertion actual event probabilities equal p0; use lower monotonicity. Thus actual ε_total≥e^-y_T with probability≥L^(β−o(1)). For fixed moment b≥b_*,
E ε_total^b≥e^(−b y_T) L^(β−o(1))=L^(β−o(1))
because y_T=A√(T ln(T+1))=o(ln L). Combine upper to prove E ε_total^b=L^(β+o(1)) for every fixed such b. This is a genuine rare-event high-order moment exponent independent of b above critical, after mean entropy has entered the decaying logarithmic regime.

If c<c_*, min entropy S∞ of the whole π-input state has positive polynomial exponent and concentrates by the prior audited logarithmic-time theorem, so λmax=e^(−S∞)→0 in probability, ε_total→1, and bounded convergence gives E ε_total^b→1 for every fixed b>0. At c=c_* no assertion. For b<b_* after c_* the global moment of a sum of many small component impurities need not have the same exponent; we do not claim its exact asymptotic. Nor do we assert the large-impurity event at a fixed constant cutoff has root r_*; the explicit subexponential cutoff is essential to our current rigorous lower.

## 6. Priority and exact scope

This proof uses the previously independently audited complex and real spherical potential exact entropy roots, native barrier renewal and concentration. Primary monitored purification/large-time scaling work credited there includes Bulchandani–Sondhi–Chalker arXiv:2312.09216, Fidkowski–Haah–Hastings arXiv:2008.10611, De Luca–Liu–Nahum–Zhou arXiv:2312.17744 and Gerbino–Kim–Giachetti–De Luca–Turkeshi arXiv:2603.10751. They address typical Lyapunov or actual purity/scaling universality in their respective assumptions; no claim they are superseded. Existing probability tilting/Markov and spherical-function techniques are known; the substantive candidate here is the arbitrary positive impurity-moment exact freezing spectrum and explicit subexponential slow-purification cutoff rate at fixed finite dimension, with exact native additive and late-log-time whole-state consequences. Focused prior searches have not established historical priority; external review needed. No inference to unrestricted q, low-monitoring exponential memory lifetime, fixed-threshold large deviation laws, or positive-rate storage outside the already proved scopes.
