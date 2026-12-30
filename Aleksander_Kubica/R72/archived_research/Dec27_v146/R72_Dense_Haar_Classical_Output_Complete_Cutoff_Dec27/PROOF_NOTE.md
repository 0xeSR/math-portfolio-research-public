# R72: dense local full-Haar complete logarithmic forgetting for commuting-output projective noise

2026-12-27. Written proof with exact orbital integrals, pending independent audit. Native dense entanglers every layer; noise fully dephases quantum coherence, but can retain classical population signal arbitrarily close to perfectly. No claim arbitrary weak quantum noise or historical priority.

## Theorem

For even N qubits and any deterministic sequence of perfect matching layers (including dense alternating periodic nearest-neighbor brickwork), each gate independent full U(4) Haar, follow each layer by fixed single-qubit noise
    N_C(X)=Σ_(x,y∈{0,1}) C_(y|x) <x|X|x> |y><y|,
where C any binary classical stochastic matrix. In particular C may preserve populations exactly (pure complete dephasing) or be arbitrarily weak biased population damping, e.g. C(0|0)=1,C(0|1)=γ for γ>0 arbitrarily small, a nonunital EB channel. Put δ=|C_(0|0)−C_(0|1)|∈[0,1]. Let Φ_t be t realized layers and σ_t=Φ_t(I/2^N). Then
    E[½||Φ_t−R_σt||diamond] ≤ min(1,N [(13/15)δ]^(t−1))      (t≥1).
For δ=0 true channel already replacement after first noise layer. For δ>0 and ε,η∈(0,1), t≥1+ln(N/(εη))/[-ln((13/15)δ)] gives probability≥1−η of complete half diamond ≤ε. This is optimized over arbitrary circuit-dependent complete probes, not a fixed input TV estimate. For nonreplacement C on dense nearest-neighbor ring, the previous local lower theorem gives min-replacer half diamond→1 at t≤(1−ε)ln N/[-ln(δ²/15)], yielding Θ(logN) order at fixed C; coefficients not shown sharp.

## 1. A two-bit transport coupling with explicit coordinate mismatches

After first noise layer, system output is diagonal in computational basis, possibly carrying arbitrary classical-quantum correlations with reference. Any subsequent Haar pair gate followed by complete dephasing induces 4×4 classical stochastic matrix P_U(y|x)=|U_(yx)|² on pair bitstrings. The stochastic matrix C then acts independently on each output bit.

Take two columns p,q of P_U, write d_y=p_y−q_y, sum d=0. Label outputs 00,01,10,11 as 0,1,2,3. Define A=d0+d1, B=d0+d2, Cpar=d0+d3 (differences in first and second bit marginal and parity). Use absolute values a=|A|, b=|B|, c=|Cpar|. Let e=(c−a−b)_+/2. There exists coupling (Y,Y') of p,q with mismatch probabilities per coordinate exactly
    d_1=a+e,   d_2=b+e.
Proof by finite Kantorovich duality for weighted Hamming distance w1 1_{Y1≠Y1'}+w2 1_{Y2≠Y2'}, w1,w2>0. Write dual potential in ±1-bit coordinates as const+s x+t y+u xy. Lipschitz constraints on adjacent cube edges are equivalent to |s|+|u|≤w1/2 and |t|+|u|≤w2/2; all pair constraints follow by shortest paths. Since signed expectation differences in x,y,xy are 2A,2B,2Cpar, maximizing over s,t,u gives optimal transport cost
    w1 a+w2 b+min(w1,w2)(c−a−b)_+.
Each coordinate mismatch is at least a or b respectively by marginal TV. Denote excess E=(c−a−b)_+. For equal weights optimal total is a+b+E, so any coupling has excess d1+d2−a−b≥E. Take w1=1,w2=2. Cost minimum a+2b+E implies (d1−a)+2(d2−b)=E with both nonnegative and sum≥E; hence d2=b,d1=a+E for an optimizer. Reverse weights gives d1=a,d2=b+E; mix these couplings equally to obtain desired values. This also works E=0. After independent binary stochastic C, couple equal bits exactly and differing bits by maximal coupling, so mismatch probabilities multiply by δ.

For each local gate U, define nonnegative influence matrix M(U) of size2×2: for each input bit b and output bit a, take maximum over two contexts of the other input bit of the coupled mismatch d_a from above for the pair of columns differing only in b. Include factor δ after C. For arbitrary pair of two-bit input configs x,x', couple output laws so mismatch vector (entrywise)≤M(U) times input mismatch vector. If identical, use identical output. If differ one bit, definition. If differ both, interpolate one bit flip at a time, use gluing lemma for finite couplings (conditional on common middle output, sample endpoints with their given conditional laws); coordinatewise triangle of indicators yields bound. This is deterministic for each U, valid simultaneously as existence for every pair of configs.

We now show exact uniform expected column sum bound
    E_U Σ_a M(U)_(ab) ≤ (13/15)δ.                         (*)
Because Haar entries distribution invariant under relabeling input and output columns/rows, it suffices for each output bit to bound expected max over two disjoint pairs of input columns of |A|+e. We compute
    E max(|A_1|,|A_2|)=2/5,     E e=1/60.
Then max(|A_1|+e_1,|A_2|+e_2) ≤max(|A_1|,|A_2|)+e_1+e_2; expectation ≤2/5+1/30=13/30. Sum two output bits gives (*). Exact computations follow.

## 2. Self-contained Haar principal-minor interlacing law

We use the standard uniform complex Gelfand–Tsetlin law, briefly derive for completeness. For distinct ordered eigenvalues λ_1>...>λ_d, Hermitian H=U diag(λ) U† Haar. Its leading (d−1)-principal compression has eigenvalues μ interlacing λ. Equivalently compress diag λ to random orthogonal complement of a uniform unit vector v∈C^d. Squared moduli w_i=|v_i|² have uniform Dirichlet simplex distribution (normalize iid complex Gaussian exponentials). Characteristic polynomial identity
    det(zI−compression)/det(zI−diag λ) = Σ_i w_i/(z−λ_i)
is the cofactor/resolvent identity in basis with last vector v. For all positive w the rational function has one root μ_j in each interval (λ_(j+1),λ_j), since poles opposite infinities and derivative <0. Conversely any strictly interlacing μ gives residues
    w_i=∏_j(λ_i−μ_j)/∏_(k≠i)(λ_i−λ_k)>0,
and sum1 from large z behavior, so this is one-to-one. Absolute Jacobian ∂(w_1,...,w_(d−1))/∂μ equals Δ(μ)/Δ(λ), where Δ positive Vandermonde for ordered real eigenvalues: derivative matrix entries −w_i/(λ_i−μ_j); Cauchy determinant formula cancels ∏ numerator factors of w_i and leaves exactly Vandermonde ratio. Thus conditional density of μ given λ is (d−1)! Δ(μ)/Δ(λ) on interlacing region. Given μ, the compression's eigenbasis is Haar on its orbit by invariance under block U(d−1), so continue to next leading minor. Multiplying densities telescopes Vandermondes to constant; full array of interlacing principal-minor eigenvalues uniform Lebesgue on GT polytope (top fixed). Diagonal entries of H are consecutive differences of principal-minor traces.

For repeated top eigenvalues, obtain limits from distinct approximants on same Haar U. Entries and principal-minor eigenvalues converge continuously. In the specific cases below, rescale collapsing row coordinates over bounded intervals, then dominated convergence of uniform polytope densities yields explicit uniform law on remaining coordinates (normalization positive limiting volume). No external singular-orbit formula assumed.

## 3. Exact first marginal context maximum 2/5

By Haar column relabeling let the two context pairs of columns be (0,1) and (2,3). Fix output first-bit-zero projector P on span of rows0,1. Define q_i=(U† P U)_(ii), diagonal of rank2 Haar projection. Then A_1=q0−q1, A_2=q2−q3. Swapping columns2,3 preserves law and reverses sign A_2 leaving A_1, so
    E max(|A_1|,|A_2|) = E[(|A_1+A_2|+|A_1−A_2|)/2]
       = E|A_1+A_2|.
As Σ q_i=2, A_1+A_2=2(q0+q2−1). Relabel columns to view q0+q2 as trace of leading 2×2 principal compression of Haar rank2 projection.

GT top eigenvalues (1,1,0,0); approximate by (1+ε,1−ε,ε,−ε). Size3 row has first coordinate on [1−ε,1+ε], last on [−ε,ε], middle z on [ε,1−ε]. Rescale first/last collapsing coordinates to fixed intervals [−1,1]; size2 row interlaces as x∈[z,first], y∈[last,z], size1 w∈[y,x]. Limiting uniform law on (z,x,y,w) with 0≤y≤z≤x≤1 and y≤w≤x by dominated convergence (collapsed coordinates contribute constant factors). Integrating z,w yields ordered density proportional to (x−y)² for 0≤y≤x≤1. Normalization ∫ triangle (x−y)²=1/12, so density 12; equivalently symmetric unordered density 6(x−y)² on square. Since q0+q2=x+y, compute exactly
    E|A_1+A_2|
      =12 ∫_[0,1]^2 |x+y−1|(x−y)² dxdy
      =24 ∫_0^1 (1−s) [∫_0^s (2x−s)² dx] ds
      =24/3 ∫_0^1 (1−s)s³ ds
      =2/5.
Used square symmetry about x+y=1 and substitution s=x+y. Same law for second output bit marginal by row relabeling.

## 4. Exact parity transport excess E e=1/60

For one pair of distinct Haar columns, d_i their squared-modulus difference, equivalently diagonal of U diag(1,0,0,−1) U† by column relabeling. GT top eigenvalues approximated (1,ε,−ε,−1). Size3 row consists x∈[ε,1], middle z0∈[−ε,ε], last −y∈[−1,−ε]. Rescale middle z0/ε, so in limit the other coordinates satisfy 0≤x,y≤1, size2 row (a,−b) with 0≤a≤x,0≤b≤y, size1 w∈[−b,a]. Limiting law uniform on these five real coordinates, volume
    ∫_0^1∫_0^1∫_0^x∫_0^y (a+b) db da dy dx=1/6.
Diagonal differences of consecutive traces give
    (d0,d1,d2,d3)=(w,a−b−w,x−y−a+b,y−x).

Recall e=(|d0+d3|−|d0+d1|−|d0+d2|)_+/2. For sum-zero d, identity |d0+d1|+|d0+d2|=max(|d0−d3|,|d1−d2|) (because A+B=d0−d3, A−B=d1−d2). If d0+d3≥0, the excess divided by2 equals positive part of minimum of d0,d3,−d1,−d2: indeed [(d0+d3)−|d0−d3|]/2=min(d0,d3); likewise using d0+d3=−d1−d2 gives second min. For opposite sign replace d→−d. Thus e>h≥0 iff both parity-class entries d0,d3>h and both other d1,d2<−h, or opposite orientation. Exact GT distribution symmetric under d→−d by swapping selected columns, so it suffices one orientation, double.

Set k=y−x. Positive orientation conditions: k>h, w>h, w>a−b+h and a−b>h−k. Combined with uniform-domain constraints, for fixed x,k,a,b allowable w-length is (min(a,b)−h)_+, and b upper≤a+k−h≤x+k=y; equivalently integrate x≥h,k≥h,x+k≤1, a from h to x, b from h to a+k−h. Strict versus inclusive boundaries no volume change. Integrate w and b:
    ∫_h^a (b−h) db + ∫_a^(a+k−h) (a−h) db
      =(a−h)²/2+(k−h)(a−h).
Then integrate a:
    ∫_h^x [...] da=(x−h)³/6+(k−h)(x−h)²/2.
Set X=x−h, K'=k−h, T=1−2h. Integrate over X,K'≥0,X+K'≤T. Monomial triangle integral ∫ X^p K'^q=p!q!T^(p+q+2)/(p+q+2)!, by elementary beta integral. Both terms contribute T^5/120, hence orientation volume T^5/60 for 0≤h≤1/2, else0. Dividing by total volume1/6 and multiplying2,
    Pr(e>h)=(1−2h)^5/5   (0≤h≤1/2).
Thus E e=∫_0^(1/2) (1−2h)^5/5 dh=1/60 exactly. This completes bound (*) without numerical integration.

## 5. Deterministic coordinate influence composition gives circuit-wise uniform rows

For each classical layer s≥2, let A_s be N×N nonnegative block diagonal (up to site permutation) matrix of local influence entries M(U) on disjoint matching edges. For any pair of initial classical configs x,x', couple sequentially their classical evolutions through realized gates: conditional on current pair configurations, choose local pair couplings from Section1 independently across disjoint gates. Then conditional vector of next-site mismatch probabilities is ≤A_s times current deterministic mismatch indicator vector. Taking expectation and iterating, for fixed entire realized circuit suffix there exists coupling with expected final mismatch vector ≤A_t...A_2 d(x,x') (no need simultaneously realize couplings for all config pairs). Thus total variation of corresponding output distributions ≤probability any mismatch≤sum entries of product matrix, since d(x,x')≤all-ones. This deterministic circuit-wise bound is independent of x,x', hence valid also for optimizers selected after all gates. It avoids the invalid step of exchanging expectation and supremum over initial configurations.

Let K_C=1^T A_t...A_2 1. Matrices random independent across layers. By (*) each input column of E A_s sums≤κ=(13/15)δ. Conditional on past matrices, E[1^T A_s v |past]≤κ 1^T v for any past nonnegative v. Iterating E K_C≤N κ^(t−1). Final rows TV≤min(1,K_C) simultaneously every pair. In particular their distances to any mixture of rows ≤same by convexity.

## 6. Arbitrary quantum reference and actual restart baseline

First gate/noise layer turns any input/reference state into block diagonal classical-quantum state Σ_x |x><x|⊗ρ_x on system and reference, ρ_x PSD, Σ ρ_x=ρ_R. Subsequent classical suffix transition P_C gives output Σ_x diag(P_C(.|x))⊗ρ_x. On actual restart system τ_N first layer produces some classical distribution π_C, so σ_t=diag(Q_C) where Q_C=Σ_x π_C(x) P_C(.|x), a mixture of suffix rows. For every x and realized suffix, TV(P_C(.|x),Q_C)≤min(1,K_C). Therefore for EVERY input/reference state,
    ½||Σ_x [diag(P_C(.|x))−diag(Q_C)]⊗ρ_x||1
       ≤Σ_x TV(P_C(.|x),Q_C) Trρ_x
       ≤min(1,K_C).
The diamond norm of a Hermiticity-preserving channel difference is supremum over density probes with arbitrary finite reference, so this is a full diamond bound for realized circuit, no input-independent restriction. Expectation ≤min(1,Nκ^(t−1)); Markov gives high probability. If δ=0 local classical C replacement, first layer already full replacement. If δ>0 and nonreplacement C, affine Bloch matrix has nonzero row norm δ, so prior dense lower theorem matches logarithmic order.

## 7. Scope and prior

This is dense local unrestricted Haar U(4) with no time dilution and arbitrary binary population transition after complete projective dephasing. Nonunital C can have arbitrarily small population noise but complete loss of quantum coherence each layer. This is not theorem for weak amplitude damping without dephasing or all EB channels with noncommuting output ensembles. No optimal log coefficient, no arbitrary gate architecture with overlapping support within one layer. Primary Go–Jeong–Oh–Lim arXiv:2612.34989v1 Theorem1 is measured-output TV for input independent of circuit, and Corollary2 measured suffix approximation (under its hypotheses), not this uniform full-reference result. Dobrushin influence/path coupling and GT orbital distributions are established tools; the particular exact Haar coordinate influence bound 13/15 and its full-reference application require careful primary novelty comparison. No priority claim. AI-assisted research and writing.
