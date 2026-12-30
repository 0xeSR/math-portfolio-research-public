# Exact count subchannels via unit-circle tilted concentration (short bins)

Supporting candidate for the n²p≈ln n boundary, not a full forgetting theorem. Fixed local d, independent full perfect matching exact two-design gates, homogeneous arbitrary local CPTP N with p=Choi impurity→0 and dominant polar carrier removed. For a bin of m layers, Mloc=nm, expected canonical jump count λ0=Mloc p. Let C_k physical CP submap of exactly k canonical non-dominant jumps, E_k=C_k†I, O_k=C_k(I), and scalar binomial weights w_k=binom(Mloc,k)p^k(1−p)^(Mloc−k). Under
    np→0,   ε→0 with np=o(ε),
    ε²/(Mloc p²) >> n+ln(Mloc/ε)+λ0,
we have with probability1−o(1), simultaneously all k,
    ||E_k−w_k I||op <=O(ε),   ||O_k−w_k I||op <=O(ε).
For p=O(polylog(n)/n²), m=n polylog(n), ε=n^-1/4 satisfies conditions. In particular for a typical bin count k with w_k≥1/polylog(n), normalized count CP subchannel C_k/w_k has effect and I-output near I uniformly in complete norm of effect; input filtering makes it CPTP at relative error o(1). This may enable multi-jump-bin smoothing beyond singleton scarcity, but no such smoothing claimed here.

## 1. Controlled block representation of complex tilted maps

For |z|=1 define local tilted maps (not CP in general)
    L_z(X)=K0 X K0†+z Σ_{i>0} K_i X K_i†,
    L_z^b(X)=K0† X K0+z Σ_{i>0} K_i† X K_i,
where superscript b denotes generating backward map with same complex weights, not adjoint as complex-linear Hilbert adjoint (which conjugates z). Products of L_z forward and L_z^b backward generate O(z)=Σ z^k O_k and E(z)=Σ z^k E_k. λ(z)=1−p+p z, |λ(z)|<=1, local normalized trace of L_z(I) and L_z^b(I) equals λ. Both maps near Id O_d(p) induced op (dominant K0 positive near I, jump CP norm O(p)), including pair tensor products with total count phases. For backwards map exact contraction op: Stinespring isometry V from TP Kraus, L_z^b(X)=V†(X⊗D_z)V with D_z unitary diagonal z^category, norm<=||X||. Forward map near Id, not necessarily contraction, handle via stopping.

For pair Kraus K_α (two local sites; category count number 0,1,2), complex tilted backward pair map is off-diagonal block of a CP unital map on control qubit ⊗ pair space, by controlled Kraus diag(K_α,z^count K_α); block adjoint upper-right action Σ z^count K_α† X K_α, both diagonal actions actual pair N†. For forward map use controlled Kraus diag(K_α,bar(z)^count K_α), forward action upper-right Σ z^count K_α X K_α†, both diagonal maps actual pair N. These block maps individually may not both unital and TP (backward unital, forward TP), but after conjugation twirl by any pair Haar U applied identically to both control blocks, their CONDITIONAL MEAN is CP unital AND TP: diagonal actual pair maps twirl to bistochastic depolarizing maps because each has normalized trace of I output equal1 (TP original, or adjoint unital), covariance kills scalar-traceless cross; block offdiag doesn't contribute unitality/trace tests. Exact two-design enough for map twirl. Off-diagonal mean map sends I to λ(z)^2 I because twirl scalar normalized trace of pair tilted map on I. Global conjugation by previously known ideal prefix/suffix preserves these block properties.

## 2. Complex centered matrix drift

Work in interaction frame forward for O(z), backward for E(z).

Forward: order disjoint pair gates within each layer sequentially with corresponding pair noises immediately after (commute across disjoint pairs). Ideal cumulative V_j=U_j...U_1. Physical tilted forward observable Y_j from input I, interaction M_j=V_j† Y_j V_j. At fresh pair gate U_j,
    M_j = Ad_(V_prev†) [Ad_(U_j†) L_z^pair Ad_(U_j)] Ad_(V_prev)(M_prev).
Past V_prev, M_prev independent fresh gate, conditional mean lifted block CP bistochastic and scalar I→λ² I. Initial M0=I.

Backward: same incoming-noise grouping from UNIFORM_OPERATIONAL_KRAUS_COUNT_TAIL: terminal L_z^b tensor n(I), within O(np) of λ^n I by local effects expansion/tensor telescope (np→0); then fresh U_j† followed prior noise, conjugated pair maps in known later suffix frame Ad_V Ad_Uj (L_z^b tensor n) Ad_Uj† Ad_V†, sequential independent pair draws per full layer, mean same block bistochastic. Final leftover ideal U_1† norm-preserving; scalar center accounts all Mloc positions. Exact independence/order as prior note.

At each pair step write centered A=M−λ^s I, s processed local location count. Next A'=bar L_z(A)+D with D=(L_z−bar L_z)(M) conditional mean0. Stop when ||A||op>ε; before crossing ||M||<=|λ|^s+ε<=1+ε, so ||D||<=C p (uniform |z|=1). Backward contraction makes stop unnecessary for increment bound but use same proof. Hermitian dilation H(A)=[[0,A],[A†,0]], norm ||A||, linear over real. Conditional expected drift dilation H(bar L_z(A)) equals mean block bistochastic CP map applied to H(A), by controlled offdiag construction. Centered dilation increment H(D) Hermitian mean zero bounded C p. Golden–Thompson and scalar eigenvector trace-exponential Jensen for bistochastic drift, exactly as uniform real tilted effect theorem, give
    Pr[max ||A||>ε] <=2D exp[−(ε−O(np))²/(C Mloc p²)]
(up to factor2 for doubled dimension; use max eigenvalue or norm symmetric dilation; stopped drift identity after crossing). Initial forward zero, backward O(np). No normalization by potentially tiny complex λ^M, so bound ABSOLUTE error. Uniform constants |z|=1. At final physical effect/output, outer ideal unitary leaves center scalar invariant, hence
    ||E(z)−λ(z)^Mloc I||, ||O(z)−λ(z)^Mloc I|| <=ε
except same tiny failure.

## 3. Uniform phase grid and Fourier coefficients

E(z)=Σ z^k E_k with E_k positive, Σ E_k=I. For z=e^{iθ}, operator derivative norm <=Mloc: map from bounded functions on count labels to Σ f(k) E_k is unital CP (commutative algebra), norm contraction, apply f(k)=ik e^{ikθ}. Likewise O_k positive with Σ O_k=Φ(I)<=exp(C λ0) I deterministic from local N(I)<=1+C p, so derivative norm <=Mloc exp(C λ0), by positive map from commutative algebra op norm equals image-of-I norm. Scalar λ(z)^Mloc derivative<=Mloc p<=Mloc since |λ|<=1. Thus grid θ spacing O(ε/[Mloc exp(C λ0)]) gives uniform interpolation error O(ε), grid count log≤O(ln(Mloc/ε)+λ0+1). Union over grid and two maps succeeds under stated concentration exponent ≫n+grid log. Consequently sup_{|z|=1} op difference from scalar polynomial ≤O(ε).

Fourier coefficient extraction for operator-valued finite polynomial:
    E_k−w_k I=(1/2π)∫ e^{-ikθ}[E(e^{iθ})−λ(e^{iθ})^Mloc I]dθ,
same O_k. Op norm ≤uniform sup error, simultaneously all k, no extra union over counts. For any k with w_k≫ε, effect E_k/w_k=I+O(ε/w_k), output cap similarly. Define exact normalized CPTP branch C_k∘sandwich(E_k^-1/2), within O(ε/w_k) diamond of C_k/w_k by CP norm and op-near-identity filter, output cap1+O(ε/w_k). This does not yet control normalized count subchannel action on general witness: Choi max norm/operational mixing still requires separate analysis. In particular no assertion these branches commute or have independent jump positions given arbitrary inputs. No full entropy threshold at R≈ln n claimed. AI-assisted research.
