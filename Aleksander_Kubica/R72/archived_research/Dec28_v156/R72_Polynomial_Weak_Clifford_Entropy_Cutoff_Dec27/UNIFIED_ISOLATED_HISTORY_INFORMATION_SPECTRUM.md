# Unified complete information-spectrum theorem for arbitrary isolated sparse fault histories

December 28, 2026. This is a stronger and simpler multi-scale theorem than staged count conditioning. It treats arbitrarily interleaved, site/time heterogeneous stochastic Pauli noise, arbitrary number of effective information scales, arbitrary actual circuit depth, and all three complete replacement distances. A deterministic finite-n two-sided sandwich identifies the exact limit whenever the physical history information spectrum has an adequately resolved threshold. No stage decomposition or count-vector surprisal penalty. Scope: native local Clifford exact-design gates and temporally isolated scalar fault histories.

## 1. Model and exact theorem

Let n qubits, D=2^n, q=4^n. Connected graph with deterministic matching layers, each edge occurring in every b consecutive layers for fixed b. Every active pair gate is independent uniform local Clifford (exact two-design), arbitrary idle sites permitted. At each physical site-time location ℓ, after its layer, apply arbitrary stochastic Pauli noise: a mark from {I,X,Y,Z} with deterministic probabilities r_ℓ(g), independent across locations and of all gates. Rates and mark probabilities can vary arbitrarily in space and time; p_ℓ=1−r_ℓ(I). Physical fault history H specifies all nonidentity locations and marks (other locations I), with scalar probability w(H)=Π_ℓ r_ℓ(mark_H). Ignore zero probability histories. Define self-information I(H)=−ln w(H), random under the actual scalar independent history law. This is exact, not just sum of leading fault logs.

Let L=ceil(C_b n) sufficiently large that any fresh ideal gate stretch of length ≥L maps any fixed nonzero propagated Pauli label to uniform nonidentity labels with entrywise error ε_n≤e^(−3n ln4), by previously proved constant edge-coverage heatbath gap. Reversed stretches obey same graph-gap bound. Define good isolation/count event A_K:

* no nonidentity event in first L physical rows;
* any two events of the SAME history have time difference strictly >2L (so at most one event per row);
* total count ≤ deterministic nonnegative integer K_n.

Let η_n=Pr[A_K^c]. For every m_n>0 and fixed n define physical spectrum lower/upper masses

    h_n=Pr[I(H)≤ln q−m_n],
    u_n=Pr[I(H)<ln q+m_n].

Then pointwise in ideal gate circuit,

    δ_min ≥ h_n −2e^(−m_n/4)−e^(−m_n/2).               (1)

Moreover

    E_gates δ_τ
      ≤ u_n+η_n+(1/2) sqrt[q/(q−1)−1 + q ε_n
                              + exp(−m_n) (C n (2L+1))^K_n].      (2)

All channels unital, hence δ_restart=δτ, and δ_min≤δτ. Here C is an absolute constant covering the four Pauli marks and same-location choice; no dependence on depth or number of locations.

Consequently if η_n→0, m_n→∞, m_n−K_n ln(C n (2L+1))→∞, and Pr[|I(H)−ln q|≤m_n]→0, then all three distances equal Pr[I(H)<ln q]+o_p(1). This statement does not require that this deterministic probability itself converge. In particular, at any scale w_n→∞ with K_n ln n=o(w_n), if η_n→0 and (I(H)−ln q)/w_n⇒Y with Pr[Y=0]=0, choose m_n=o(w_n)≫K_n ln n and m_n→∞; all distances converge in probability to Pr[Y<0]. Macroscopic distributions I/n or boundary-window conditional distributions can be used directly in the sandwich.

Simple sufficient isolation criterion (without count):

    Σ_{ℓ:time≤L} p_ℓ
       + Σ_{unordered ℓ≠ℓ': |time(ℓ)−time(ℓ')|≤2L} p_ℓ p_ℓ' →0.

Union bound and scalar independence prove the criterion. Separately choose K_n with Pr[count>K_n]→0. No uniform positive rate, stage length, number of stages, Poisson law, or entropy concentration assumption. The theorem is useful when expected count is sublinear compared with desired information resolution divided by ln n.

## 2. Pauli representation and exact diamond equality

For each fixed ideal Clifford gate circuit, propagate every chosen Pauli mark back to common input frame. Net error label is sum in G=(Z_2)^(2n), ignoring phases. Denote its conditional distribution ν over G. Actual channel Ad_U P_ν and τ replacement distance equal TV(ν,u_G), where u_G uniform. More generally any subnormalized history mixture of mass s produces Ad_U P_μ, with μ total mass s, and its diamond norm difference from s Rτ equals ||μ−s u_G||_1. Upper by triangle over unitary Pauli channels; lower by applying to a normalized Bell input, whose Pauli-labeled outputs are orthogonal. All maps unital when normalized; actual restart τ.

For two histories E,F, relative label is sum of propagated nonidentity relative marks. At a shared location with identical marks, cancel; at shared location with distinct marks, one relative nonidentity mark (product, mod phase), which belongs to both histories for time-isolation reasoning; at one-sided location use its nonidentity mark. Different locations in same row remain distinct relative events. Scalar physical histories independent of gates, so any isolation/self-information restriction is also independent.

## 3. Spatial-time collision lemma for any pair of isolated histories

Fix E,F satisfying isolation (first-L empty and same-history gaps>2L). Sort distinct relative event locations by time, ties arbitrary deterministic. Partition into clusters at gaps>L. No initial boundary because first-L empty. Every cluster has at most two relative events: if three consecutive events in a cluster, their time span≤2L; assign each relative event one of its original histories (if both, choose either), then two of three share a history and violate its isolation. Also any relative event from common location with differing marks must be singleton: any other event within L shares one of its original histories, again violates isolation. Thus two-event cluster necessarily consists of one E-only and one F-only event (same-time different-site allowed).

If some singleton cluster exists, the relative label is approximately uniform in the following precise one-point sense:

    Pr_gates[relative net label = z | E,F] ≤ 1/(q−1)+ε_n

for every fixed z∈G. Proof as in exact two-scale note. For a cluster C starting time j0, aggregate label is conjugation by ideal prefix U_j0 of an internal Pauli A_C, computed only from marks in cluster and ideal gates strictly after j0 through cluster end. Multiple marks at same time multiply, still no earlier gates. Its identity/nonidentity status independent of all prior gates and intercluster gaps. Singleton A_C always nonidentity. Condition all internal cluster gate stretches, then select latest cluster with nonidentity A_C. All later aggregates identity, regardless their frames and unrevealed gaps. Condition additional gates up through preceding cluster end (or none if first). Selected first time separated by >L from preceding cluster end, or >L from circuit start. Its fixed nonzero internal label back-propagated through fresh independent interval gives uniform nonzero label up to entrywise ε_n; fixed earlier frame is a permutation. All earlier cluster aggregate contributions now fixed, so any target collision probability at most stated. Later zero clusters introduce no condition on fresh interval. This argument uses no independence of propagated labels.

Call history pair BAD if there is NO singleton relative cluster (includes identical histories with no relative event). Then every relative event paired in a two-event cluster one E-only, one F-only within L time, and every shared physical location has identical marks (otherwise singleton). There is a direct deterministic bound on bad neighbors of any fixed isolated E with k events:

    #{F isolated : (E,F) bad} ≤ [C n (2L+1)]^k.         (3)

Indeed every E event either appears identically in F at same location, or is the E-only member of a unique pair with an F-only event at time within L. Choose the latter's location among at most n(2L+1) and its nonidentity mark among ≤3. These choices for each of k E events determine all F events: all F-only events belong to exactly one pair, no extras; overlaps identical. We can overcount invalid duplicate choices or assignments violating isolation, harmless. Count bound holds even for arbitrarily long physical depth, no fault count-weight or temporal stationarity assumption. Crucially there is no T^k factor for a bad neighbor: its events must be near given E events.

## 4. Light-history collision bound and channel upper

Let light retained set

    B={H : I(H)≥ln q+m_n and H satisfies A_K}.

Its mass s=Pr[B] deterministic. Subnormalized propagated label distribution ν_B=Σ_{H∈B} w(H) δ_{label(H)}, mass s. Exactly

    E ||ν_B||_2² = Σ_{E,F∈B} w(E)w(F) Pr_gates[label(E)=label(F)].

For non-BAD pairs use the singleton collision bound ≤u0=1/(q−1)+ε_n. For BAD use ≤1 and w(F)≤e^(−ln q−m_n) by light condition. For each fixed E∈B, bad neighbor count≤[C n(2L+1)]^K_n by (3). Therefore

    E ||ν_B||_2²
       ≤ s² u0 + s q^-1 e^(−m_n) [C n(2L+1)]^K_n.

Subtract exact baseline s²/q: because ν_B mass s, ||ν_B−s u_G||_2²=||ν_B||_2²−s²/q. Cauchy–Schwarz and Jensen give

    E ||ν_B−s u_G||_1
       ≤ sqrt[s²(q u0−1)+s e^(−m_n)(C n(2L+1))^K_n]
       ≤ sqrt[q/(q−1)−1+q ε_n+e^(−m_n)(C n(2L+1))^K_n].

Since complementary subnormalized history channel has mass1−s, its half diamond to (1−s)Rτ at most1−s by triangle. Hence actual expected δτ≤1−s plus half displayed root. Finally 1−s≤Pr[I<ln q+m_n]+η_n. Proves (2), preserving complete reference via exact Pauli diamond equality, not merely Choi distance.

## 5. Heavy-history arbitrary-comparator lower

Heavy set H={E:I(E)≤ln q−m_n}; scalar mass h_n. Each such history probability≥e^(−ln q+m_n), so number heavy histories ≤q e^(−m_n), regardless location universe or rate heterogeneity. For fixed ideal gates, projection P onto span of their normalized Bell outputs has rank≤q e^(−m_n), and actual Choi mass on P≥h_n. Actual output marginal τ exactly.

For any replacement σ, take Q output projection onto eigenvalues >e^(m_n/2)/D. Rank Q≤D e^(−m_n/2), actual J mass Q⊗I≤e^(−m_n/2). Effect P'=(I−Q⊗I)P(I−Q⊗I), rank≤rank P, 0≤P'≤I; gentle projection inequality gives Tr P'J≥Tr PJ−2e^(−m_n/4). On comparator σ⊗τ, because support of P' is orthogonal to Q,

    Tr P'(σ⊗τ) ≤ rank(P') e^(m_n/2)/q ≤ e^(−m_n/2).

Thus Bell input distinguishes every comparator at least h_n−2e^(−m_n/4)−e^(−m_n/2), uniformly σ and gates. Proves (1). No count/isolation assumption needed for this converse.

## 6. Consequences

Under stated m_n, K_n, η_n, anti-concentration conditions, errors in (1),(2) vanish and h_n,u_n differ by o(1). Since distances bounded [0,1] with deterministic lower and expectation upper, Markov on nonnegative excess proves convergence in probability to spectrum tail. For distributional scale w_n, choose m_n=o(w_n) with m_n→∞ and m_n≫K_n ln n (possible by K_n ln n=o(w_n)); distributional convergence and no atom0 imply threshold-window mass→0. No extra limit theorem needed for this abstract result.

This directly subsumes the hybrid Gaussian–compound-Poisson critical profile for mesoscopic a=n^γ, γ>1/3, and finitely many rare exponential stages, even arbitrarily interleaved (provided same independent scalar rates). Total expected count O(n/a)+O(1), choose K_n=C n/a. Maximum local rate e^-a, isolation failure upper by O(n L e^-a·Σ p)=o(1) and first-L term o(1), even allowing n sites each row. Information self-density at mesoscopic stage a K_A+O(Σ p_A), rare α_j n K_j+O(1), negligible O(n/a)=o(sqrt(n a)). Choose margin (n/a) ln n ≪m_n≪sqrt(n a). On nonresonant macroscopic count vectors threshold sign deterministic; on resonance CLT yields Gaussian factor; sandwich gives same compound-Poisson/Gaussian limit without stage conditioning or independent Clifford label convolutions.

More generally any heterogeneous/interleaved ultraweak noise whose physical scalar history information spectrum has a known limit and satisfies isolation/count-resolution conditions obeys this complete forgetting law, regardless expected entropy. In particular infinitely many noise-scale classes or general triangular arrays are allowed; one may apply classical limit theorems to I(H) separately. No proof or claim of isolation-free polynomial-scale spectrum, arbitrary non-Clifford complete diamond, or general non-Pauli CPTP. Primary BHH local moment mixing credited; no historical priority, external audit, or formal verification claim. AI-assisted research.


## Independent root audit, December 28 01:12 UTC — PASS at exact Clifford isolated-history scope
The relative-cluster argument is sound: three consecutive events within gaps L span ≤2L, force same-history clash by pigeonhole; marked disagreement on a common location is necessarily singleton. No first boundary by assumption. Given a singleton, latest nonzero internal aggregate is determined using only the cluster interiors, independent of intercluster gaps; condition prior gates before its fresh gap, earlier aggregate fixed, later zero aggregates vanish. The previously audited BOUNDED_COVERAGE_GRAPH_AND_QUDIT_EXTENSION supplies exponential label mixing on uniform nonzero space. Hence one-point bound applies for zero or arbitrary fixed target with no false independence.

For bad pairs, every E event is exactly retained or paired to one unique F-only event within L rows and at most n sites/3 marks. No unpaired F event, no depth factor, even if same-time distinct-site events. At most (1+3n(2L+1))^k choices. Sum of actual light-history weights across those neighbors ≤ that count times q^-1 e^-m, regardless heterogeneity and total event count probabilities. The subnormalized baseline s²/q is exact; Cauchy–Schwarz across q Pauli labels yields expected diamond upper, using exact unitary Pauli / Bell orthogonality identity. Complement mass 1-s and error term bounded exactly in (2).

Heavy histories each probability≥e^m/q, count and rank≤q e^-m. Actual unital Choi has tau output marginal, arbitrary comparator heavy-eigenvalue removal cost at most 2e^-m/4 and residual comparator mass≤e^-m/2, uniformly even circuit-dependent sigma. Thus deterministic lower and expectation upper imply all distances approach spectrum tail under anti-concentration. The isolation union bound is valid for independent physical locations; same-row different locations included. For mesoscopic a=n^gamma with gamma>1/3, count K=O(n/a) and error K ln n=o(sqrt(na)), so hybrid resonance follows by ordinary binomial CLT conditional on finite Poisson rare count vector, no need separate staged collision proof. Not a proof of arbitrary non-Clifford or isolation-free polynomial-spectrum upper; historical priority unconfirmed.
