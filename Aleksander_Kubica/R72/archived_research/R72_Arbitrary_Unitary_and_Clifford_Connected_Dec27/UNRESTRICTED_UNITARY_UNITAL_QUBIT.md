# Deterministic reference-complete logarithmic forgetting under arbitrary global unitaries and strictly contractive unital qubit noise
Private R72 continuation, 27 December 2026. The gate class in this note is unrestricted (not just Clifford or bounded locality), but the noise is identical independent per-site unital qubit noise with Bloch contraction strictly less than one. Scope-specific proof; entropic contraction and unital mixing are established areas, no historical novelty claim and no sharp leading coefficient asserted outside the Clifford theorem.

## Statement
Let N:M_2→M_2 be an arbitrary unital CPTP map with real traceless Bloch matrix B and r=||B||_op<1. For each layer choose any unitary U_j on all n system qubits, followed by N^⊗n. The unitaries can be non-Clifford, strongly entangling, globally supported, and arbitrarily time dependent, but are fixed as part of the channel (no input-dependent external control). Let Φ_t be the resulting quantum channel, τ=I/2^n. Then

  e_t := ½||Φ_t−R_τ||_diamond ≤ min(1, √(n ln 2) (1−c)^(t/2)),
  c = (3/2) p_3 + (5/2) p_4 ≥ (3/4)(1−r),

where p_1≥p_2≥p_3≥p_4 are the Pauli weights of a signed-SVD diagonal form of N, sorted without regard to label. This is full reference-complete, uniform over all gates and makes no gate-locality assumption. Unitality gives τ=Φ_t(τ), so the maximum restart-output metric is between e_t and min(1,2e_t). For all fixed r<1 this is logarithmic in n; uniformly for weak noise r→1 the sufficient time scales O((ln n+ln(1/ε))/(1−r)). A matching order lower follows by identity gates for Pauli-diagonal noise, or appropriate compensating local frame rotations for any unital N. This is not an exact cutoff coefficient in the arbitrary-unitary class.

## 1. The local conditional relative entropy gap
For a qubit A and any finite reference R define

  D_A(ρ)=D(ρ_AR || τ_A⊗ρ_R)=ln 2−S(A|R)_ρ.

It is nonnegative, does not change under any unitary on A, and for unital channels acting on A does not increase by data processing. For a local dephasing D_P=(id+Ad_P)/2 in Pauli basis P, the Pythagorean identity gives

  D(ρ || (D_P⊗id)ρ)=D_A(ρ)−D_A((D_P⊗id)ρ).

This follows directly from the fact log of the dephased state is block diagonal in that basis, hence its expectation is unchanged by dephasing, and ρ is supported in the dephased support because (D_P⊗id)ρ≥ρ/2. It is valid for singular input states under these support conventions. Let P,Q distinct among X,Y,Z. Their dephasing maps compose to the qubit replacer since their projections annihilate the two other nonidentity Pauli directions. Applying (D_Q⊗id) to the two states in the preceding relative entropy and using data processing yields

  D_A((D_Q⊗id)ρ) ≤ D(ρ||(D_P⊗id)ρ)
                   = D_A(ρ)−D_A((D_P⊗id)ρ).

Thus each pair of dephased relative entropies has sum at most D_A(ρ). Adding the three pair inequalities yields (1/3)∑_{P=X,Y,Z}D_A((D_P⊗id)ρ)≤D_A(ρ)/2. This is the complete, reference-inclusive statement; no assumptions on ρ_R or system-reference entanglement.

The uniform mixture T of any three distinct Pauli conjugations is, up to a fixed output Pauli, the universal NOT channel T_0=(Ad_X+Ad_Y+Ad_Z)/3: multiplying all its labels by the omitted Pauli sends that omitted label to identity. T_0 has Bloch action −I/3, and is also the average of the three axis dephasing maps, each with its remaining Pauli axis sign flipped by a perpendicular Pauli unitary. Indeed each such signed dephasing has one surviving eigenvalue −1 and two zero; averaging gives diagonal −1/3. By convexity of relative entropy with fixed comparator τ_A⊗ρ_R and invariance under output unitaries,

  D_A((T⊗id)ρ)≤(1/3)∑_P D_A((D_P⊗id)ρ)≤D_A(ρ)/2.

Every unital qubit map admits a signed real singular value decomposition of its Bloch matrix using two proper rotations (possibly one negative diagonal sign); those proper rotations are implemented by qubit unitaries. Thus N has form Ad_V∘N_diag∘Ad_W, where N_diag is CPTP and Pauli diagonal. A diagonal unital CPTP qubit channel is a Pauli mixture with four nonnegative weights because its Choi is Bell-diagonal with those eigenvalues. Pre- and post-unitaries do not affect D_A; hence it suffices to derive the gap of N_diag. Sort the weights as in the theorem. Allocate probability 4p_4 to the uniform all-four-Pauli mixture (the fully depolarizing replacer), probability 3(p_3−p_4) to the uniform mixture on the three most likely labels, and residual p_1−p_3,p_2−p_3 to their individual Pauli conjugations. These weights are nonnegative and sum to one. The replacer has zero D_A, triple gap is at least one half, and individual unitaries preserve D_A. Convexity gives

  D_A((N⊗id)ρ)≤[1−4p_4−(3/2)(p_3−p_4)]D_A(ρ)=(1−c)D_A(ρ).

The eigenvalues of a Pauli channel on nonidentity Paulis are the signed differences between the total probabilities of the two sets of each partition of four labels into two pairs (the three partitions correspond to the three nontrivial character functions). Hence their maximum absolute value is 2(p_1+p_2)−1=1−2(p_3+p_4). It equals the original unital channel's largest Bloch singular value r by signed SVD. Therefore c≥(3/2)(p_3+p_4)=(3/4)(1−r). Both r and gap are well-defined even if one or more Pauli probabilities vanish; r<1 forces p_3>0 so c>0. c≤1 because the above convex residual weights sum to at most one.

## 2. Tensorization for full system and external reference
For n system qubits A_1,...,A_n, arbitrary finite R, define global information relative to tracial system state

  D_global(ρ)=D(ρ||τ_A⊗ρ_R)=n ln 2−S(A|R)_ρ.

Apply the product noise maps sequentially to the n sites (equivalent to simultaneous product). At the stage when A_i is about to be processed, call the current state ρ^(i−1), and regard all other sites plus R as the reference S. Applying N on A_i leaves the marginal on S unchanged. The change in D_global is the decrease in D_{A_i conditioned on S}, by the conditional entropy chain rule. By the established local complete gap, it is at least

  c[ln2−S(A_i|A_{≠i}R)_{ρ^(i−1)}].

Strong subadditivity yields S(A_i|A_{≠i}R)≤S(A_i|A_{>i}R), and the marginal of all not-yet-processed sites and R is exactly their original marginal since prior maps are TP on traced-out earlier sites; hence the displayed decrease is at least c[ln2−S(A_i|A_{>i}R)_ρ]. Sum over i and use the reversed chain rule to obtain D_global((N^⊗n⊗id)ρ)≤(1−c)D_global(ρ). This tensorization also works with different unital N_i on sites by replacing c by the minimum local gap, since every conditional deficit is nonnegative.

## 3. Arbitrary unitary interleavings and complete diamond estimate
Every global unitary on the system leaves D_global unchanged pointwise since τ_A is tracial and R's marginal is unaffected. Thus after t layers D_global≤(1−c)^t D_global(ρ). By Araki–Lieb, S(A|R)≥−S(A)≥−n ln2; hence initial D_global≤2n ln2 independently of reference dimension and entanglement. Quantum Pinsker (natural logs) gives ½||output_AR−τ_A⊗ρ_R||_1≤sqrt(D_global/2)≤sqrt(n ln2 (1−c)^t). This holds simultaneously over all joint input states and references, hence yields half diamond by the usual state optimization for a difference of channels. Arbitrary unitaries are allowed before every noise layer; no random gate ensemble, geometry, or bounded interaction assumption. If c=1 the local map is replacement and the claimed bound is interpreted as zero after the first layer.

For Pauli-diagonal noise, the earlier Clifford-connected proof gives the lower ≥1−exp(−n r^(2t)/16) for a connected CNOT ring with max Pauli axis fixed. For a general unital N=Ad_V∘N_diag∘Ad_W, choosing successive local compensating unitaries between noise layers realizes the diagonal map repeatedly up to an initial/final local unitary: pre-noise W and previous output V cancel by setting U_j=Ad W† followed by intended diagonal-frame gate and V† (as operator product W† G_j V†). First choose U_1=W† G_1. Overall output is V times the diagonal-frame evolution, and tracial replacer is invariant under V. Hence the same lower can be realized with suitably rotated connected non-Clifford physical gates if desired. The upper and lower show worst-case Θ(log n/(1−r)) for fixed accuracy and weak r→1, not equality of the constants. Exact Clifford coefficient from the sibling note makes a stronger special-class claim.

## Scope and prior art caution
This proof is a conditional-entropy contraction argument using standard relative entropy data processing, Pythagorean identity for dephasing, and chain rule/SSA. Logarithmic unital mixing with unitary interleavings is known in quantum information and likely overlaps earlier entropy-production results; this note does not establish historical novelty. Its explicit complete gap in terms of sorted Pauli weights and the direct tensorization cover arbitrary unital qubit maps with strict Bloch contraction, with no gate assumptions. It does not apply to nonunital noise (including amplitude damping at low strength), to unital r=1 noise without additional gate assumptions, to arbitrary local dimensions, or to input-adaptive gates with retained controller memories. It does not close the unrestricted R72 nonunital goal. No public disclosure or formal Lean replay.

### Primary-source priority hold (checked 27 Dec 2026)
Yan–Du–Chen–Ma, *Limitations of noisy quantum devices in computing and entangling power*, npj Quantum Information (2025), https://doi.org/10.1038/s41534-025-01136-4, first preprint https://arxiv.org/abs/2306.02836, already treats strictly contractive unital qubit noise in arbitrary circuits and explicitly uses complete entropy contraction and tensorization. The accessible primary text equations (19)–(22) define the complete entropy coefficient, bound it by 1−1/(2k_cb), and tensorize it. Their fixed-n logarithmic-depth conclusion overlaps the present phenomenon; the elementary explicit Pauli-weight constant is the narrower comparison result, not an original general mixing theorem. Gao–Junge–LaRacuente–Li, *Complete positivity order and relative entropy decay*, Forum of Mathematics Sigma (2025), https://doi.org/10.1017/fms.2024.117, Theorem 2.5, equations (2.8)–(2.10), proves the underlying general CSDPI via CB return time. Gao–Rouzé, *Complete Entropic Inequalities for Quantum Markov Chains*, https://doi.org/10.1007/s00205-022-01785-1, Theorem 1.2 gives complete GNS-symmetric channel SDPI and tensorization; no novelty claim for tensorization here. No assertion that these references exhaust prior exact constants; do not attribute general unital logarithmic forgetting to our project. Sharp complete leading coefficient beyond Clifford remains open in our work.
