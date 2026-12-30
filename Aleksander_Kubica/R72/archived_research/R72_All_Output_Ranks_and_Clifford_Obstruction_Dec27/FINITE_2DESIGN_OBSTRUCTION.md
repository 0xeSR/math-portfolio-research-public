# Exact 2-design versus Haar cutoff separation: rare aligned paths
Private R72 continuation, 27 December 2026. No historical priority claim. This is an exact finite-dimensional example proving the Haar theorem cannot automatically extend to arbitrary exact unitary 2-designs.

## Statement
For s∈(0,1), let N_s measure in the computational basis and output |0><0| if result is 0 or diag(1−s,s) if result is 1. Bloch affine action is B=diag(0,0,s), c=(0,0,1−s), and unitarity u=||B||_F²/3=s²/3. At each layer apply independent uniform single-qubit Clifford (an exact unitary 2-design), then N_s. Write Phi_t for the resulting random local channel, J_t normalized Choi, K_t=I/2⊗Phi_t(I/2), and μ_t=E[1−F(J_t,K_t)], root fidelity.

Then

    μ_t = Θ_s((s/6)^t) if s<1/2;
    μ_t = Θ_s(t (1/12)^t) if s=1/2;
    μ_t = Θ_s((s²/3)^t) if s>1/2.

For n independent sites the product criterion previously proved in R72 gives a bounded probability window around log n/(−log(s/6)) in the first regime and log n/(−log(s²/3)) in the third. At s=1/2 the bounded-window center is [log n+log log n]/log 12. Thus a finite exact 2-design can forget strictly more slowly than Haar even though both have identical expected Hilbert–Schmidt second-moment decay u^t. A critical loglog correction is also possible.

## Proof
After the first layer the realized channel measures a binary projective observable C=U_1†Z U_1 and emits a diagonal output. Its output population of |1> on the two C eigenstates is 0 and s, with baseline q_1=s/2 and half-gap s/2. At each later layer the incoming state is diagonal. Uniform Clifford takes the z direction uniformly into {±x,±y,±z}, independent each time. If the new direction is ±x or ±y, the measurement probabilities are exactly uniform on every diagonal input, even after extension by an arbitrary passive reference: the conditional outputs are identical, hence the entire prefix is a replacer and remains one thereafter. Otherwise the sign is independently uniform conditional on survival, and the population maps are

    +: p ↦ s p,
    −: p ↦ s(1−p).

Let E_t be the event all layers 2,...,t survive; Pr[E_t]=(1/3)^(t−1). Conditional on E_t each sign is independent fair. The two original measurement inputs have output populations q_t±δ_t, where |δ_t|=s^t/2 and q_t follows the two maps above, starting q_1=s/2. Positivity gives 0≤q_t−|δ_t|≤q_t+|δ_t|≤1; all q_t≤s and hence 1−q_t≥1−s.

The normalized Choi is block diagonal in the transposed C basis; each block has factor 1/2 and binary diagonal conditional output, while K is the same block weight times baseline binary distribution. Therefore

    F(J_t,K_t) = (1/2) Σ_{ε=±1} [√(q_t(q_t+εδ_t)) + √((1−q_t)(1−q_t−εδ_t))].

For any x≥0, x+a≥0 with |a|≤x, (√(x+a)−√x)^2=a²/(√(x+a)+√x)^2 is between a²/[(1+√2)^2 x] and a²/x. For x=q_t,1−q_t these conditions hold. Using 1−F equal to the weighted squared Hellinger expression/2, one obtains

    1−F(J_t,K_t) ≍ δ_t²(1/q_t+1/(1−q_t)) ≍_s s^(2t)/q_t.

Let ℓ count consecutive plus signs since the last minus, 0≤ℓ≤t−1. If a minus exists, its new baseline population is s(1−q_previous)∈[s(1−s),s], and ℓ subsequent plus signs multiply it by s^ℓ. If there has been no minus since the first layer, q_t=s^t/2. Thus q_t≍_s s^(ℓ+1) uniformly over all surviving trajectories. Conditional on survival, Pr[ℓ=j]=2^(−j−1) for 0≤j<t−1, and Pr[ℓ=t−1]=2^(−t+1). Since the deficit is zero off E_t,

    μ_t ≍_s (s²/3)^t [ Σ_{j=0}^{t−2} (1/(2s))^j /2 + (1/(2s))^(t−1) ].

The geometric sum gives all three cases. At criticality t_n=[log n+log log n]/log12, n t_n (1/12)^t_n→1/log12, and moving by bounded constants adjusts this product by fixed exponential factors. The n-site independent product criterion gives the stated bounded-window cutoffs for arbitrary input entanglement and reference.

## Interaction scope
This is a product-circuit example, and it does not claim a sharp interacting random-circuit bound. It establishes a concrete obstruction to any general design-independent rate expressed only by unitarity, even for uniform Clifford gates and entanglement-breaking noise. The mechanism is singular baseline populations along exponentially rare histories. No new public disclosure, novelty or rating claim.

## Exact Clifford 2-design verification under our convention
Conjugation (or inverse conjugation) by the 24 projective single-qubit Cliffords acts by the orientation-preserving signed permutation matrices O on the real traceless Pauli basis. Its uniform first moments vanish: for a fixed permutation, a sign flip of two axes preserves orientation, and can flip any chosen coordinate. Its second moments are E[O_{ia}O_{jb}]=δ_{ij}δ_{ab}/3: the expression vanishes for differing rows (left signed flips) or differing columns (right signed flips), and each squared entry has average 1/3 by the uniform axis permutation. Haar conjugation has the same first and second moments by rotation invariance and orthogonality. The basis {I,X,Y,Z} spans M_2, and the two-copy adjoint action on its tensor basis has coefficients consisting exactly of products of zero, one or two entries of O (identity fixed). Thus the exact average map X↦E[(U⊗U) X (U†⊗U†)] equals Haar on all M_2⊗M_2. This is the exact unitary 2-design definition under the process convention used here. The projective choice of Clifford phases has no effect on that map. Independence of gates then gives both the conditional survival law and the second moment u^t without approximation.
