# Extension of all three native-local complete profiles to every unital qubit channel

The theorem in FULL_HAAR_ENTROPY_POISSON_GAUSSIAN.md is not restricted to noise diagonal in a fixed Pauli basis. Let N_n be ANY unital qubit CPTP channel, homogeneous across sites and layers at fixed n, and let p_n=1−λ_max(J(N_n)), normalized Choi state. Assume 0<p_n→0 and the corresponding regime conditions on a_n=ln(1/p_n) and t. Then all three min-comparator/actual-restart complete-diamond profiles apply with this p_n and the entropy S(J(N_n)).

Proof uses the standard unital qubit canonical form, given explicitly here. In Bloch representation N_n maps x->B_n x for real 3×3 B_n. Real SVD yields B_n=R_V diag(d_1,d_2,d_3) R_W with R_V,R_W proper rotations, allowing signed singular values d_i (absorb determinant signs into diagonal). The rotations are realized by single-qubit unitary conjugations Ad_V,Ad_W via SU(2)->SO(3). The diagonal unital CPTP middle map is Pauli conjugation mixture P: its normalized Choi state is diagonal in the Bell basis, with eigenvalues
    p_I=(1+d_1+d_2+d_3)/4,
    p_X=(1+d_1−d_2−d_3)/4,
    p_Y=(1−d_1+d_2−d_3)/4,
    p_Z=(1−d_1−d_2+d_3)/4.
This follows by matching trace-preserving action on I,X,Y,Z, and complete positivity is exactly nonnegative eigenvalues (sum1). Input/output unitary conjugations preserve Choi spectrum. If the largest of these probabilities is at label a≠I, compose P with fixed Ad_{σ_a} and absorb that conjugation into V; the shifted middle Pauli mixture has largest probability 1−p_n at identity, total nonidentity p_n. Thus
    N_n=Ad_V ∘ P' ∘ Ad_W,
with P' in the main theorem and S(J)=H(Pauli law).

For full-pair layer U_j, let V_N=V^{⊗n}, W_N=W^{⊗n}. The physical noisy circuit
    (Ad_{V_N} P'^{⊗n} Ad_{W_N U_t}) ... (Ad_{V_N} P'^{⊗n} Ad_{W_N U_1})
equals
    Ad_{V_N} [P'^{⊗n} Ad_{U'_t}] ... [P'^{⊗n} Ad_{U'_1}],
with U'_1=W_N U_1 and U'_j=W_N U_j V_N for j>=2. Each U'_j remains a product of independent gates on exactly its original pair matching, since V_N,W_N factor locally. Left/right multiplication of each gate by deterministic unitaries preserves Haar law and the exact two-design property (Haar invariance of all moments up to order2). Gate independence across sites/layers preserved. Therefore conditional circuit distribution matches the theorem's allowed laws, up to final deterministic conjugation. That conjugation leaves τ invariant and is a bijection on all comparator states, so preserves both d_τ and d_min exactly.

This is a direct reduction via standard unital-qubit canonical form, not a new canonical-form result and not an extension to nonunital channels. The exact ultraweak entropy threshold uses von Neumann normalized-Choi entropy S(J(N_n))=p_n(ln1/p_n+O(1)). For all n-dependent unital channels satisfying the stated scaling, no orientation or Pauli error-axis assumption remains.

AI-assisted mathematical research.
