# Sharp worst-case reference-complete forgetting cutoff for arbitrarily connected Clifford circuits with Pauli noise
Private R72 continuation, 27 December 2026. Mathematical statement below is deterministic, uniform over all Clifford gate sequences, includes connected systems of arbitrary size, and is sharp even for a connected alternating-matching architecture. It is not a universal all-unitary/noise result. Historical priority not established.

## Theorem
Let n qubits undergo t layers of arbitrary n-qubit Clifford unitaries U_j (including arbitrarily connected entangling gates, deterministic or realized random gates), each followed by identical independent single-qubit Pauli channels N on every site. Write N(P)=λ_P P for P∈{X,Y,Z}, N(I)=I, and r=max(|λ_X|,|λ_Y|,|λ_Z|). Assume 0<r<1. Let Φ_t denote the whole noisy channel; τ=I/2^n. Then the uniform complete half-diamond error satisfies

    e(Φ_t):=½||Φ_t−R_τ||_diamond
       ≤ min(1,½ sqrt[(1+|λ_X|^(2t)+|λ_Y|^(2t)+|λ_Z|^(2t))^n−1])
       ≤ min(1,½ sqrt[exp(3nr^(2t))−1]).

Moreover min_{ω} ½||Φ_t−R_ω||_diamond=e(Φ_t); τ is an optimal replacer. The general restart metric f=max_{σ}½||Φ_t−R_{Φ_t(σ)}||_diamond satisfies e≤f≤min(1,2e). These upper bounds hold for EVERY architecture, all gate strengths allowed by the Clifford group, arbitrary entangled input and passive reference, and all t≥1. For even n≥4, there exists a connected ring architecture whose alternating perfect matching layers are entirely CNOT gates (uniformly rotated by local Clifford axes if needed), such that every realization of this deterministic sequence obeys

    e(Φ_t) ≥ 1−exp(−n r^(2t)/16).

Thus for fixed N with 0<r<1, the exact sharp worst-case leading cutoff is t_n=log n/(−2log r), bounded window for fixed accuracy. More explicitly the displayed estimates also hold nonasymptotically for weak noise depending on n; window scales as O(1/|log r|) and no fixed noise-strength lower bound is needed. The matching lower holds for this particular connected architecture; some other Clifford architectures can forget faster. The r=0 case is one-step depolarization; no cutoff claim at r=1.

## 1. Reduction to classical Pauli-error distribution
The Pauli operators modulo phases form G≅F_2^(2n), with nondegenerate symplectic character pairing χ_x(y)=±1 determined by their commutation. Every Clifford conjugates Paulis to Paulis up to phase, hence induces an invertible linear permutation on G fixing 0. Let C_t=U_t⋯U_1. Moving cumulative Clifford unitaries to the outside writes Φ_t=Ad_{C_t}∘M where M is a classical mixture of Pauli conjugations with some probability distribution p on G. Indeed each microscopic Pauli-error occurrence can be conjugated backwards through the cumulative preceding Clifford gates; it stays a Pauli. The total conjugated error label is the sum of those independent errors, since phases cancel in conjugation. Equivalently M is a convolution of per-layer permuted product Pauli distributions. The complete depolarizing channel R_τ is the equal mixture over all G and is unchanged by Ad_{C_t}. Therefore e(Φ_t)=½||M−R_τ||_diamond = TV(p,unif_G) exactly. Upper inequality by triangle in the Pauli mixtures; lower by the normalized maximally entangled state of dimension 2^n since the 4^n Pauli Choi vectors are orthonormal, so output trace distance is exactly the same classical TV. This is standard Pauli-channel discrimination and does not require a noise model on references.

M is covariant under every Pauli conjugation. For arbitrary output comparator ω (after undoing C_t), conjugate both channel and replacer by each Pauli on output and its inverse on input. Each norm is unchanged, M is unchanged, and the resulting replacer comparators average to τ; convexity of diamond norm proves optimality of τ. Also Φ_t is unital, so τ is an available actual restart comparator. For arbitrary σ, compare R_{Φ_t(σ)} and R_τ by their output trace distance, bounded by the channel difference on σ, giving e≤f≤2e.

## 2. Exact architecture-independent upper
Let L(x)=∏_{i=1}^n λ_{x_i}, writing λ_I=1. For M, its Fourier coefficients in the symplectic character basis are its Pauli eigenvalues. Each is

    p_hat(x)=∏_{j=1}^t L(T_j x),

for invertible Pauli permutations T_j induced by cumulative Clifford gates. This follows directly by the convolution representation or by applying conjugated Pauli channels to a Pauli operator. The uniform measure has nonzero Fourier coefficient only at x=0. Parseval on G with the usual unnormalized probability Fourier transform gives χ²(p||unif)=∑_{x≠0}|p_hat(x)|². The Cauchy–Schwarz inequality for finite sums gives TV≤½sqrt(χ²).

For each nonzero x put a_j(x)=|L(T_j x)|². Finite generalized Hölder with exponents all t gives

    ∑_{x≠0}∏_{j=1}^t a_j(x)
      ≤ ∏_{j=1}^t (∑_{x≠0} a_j(x)^t)^(1/t)
      = ∑_{x≠0} |L(x)|^(2t)
      = (1+|λ_X|^(2t)+|λ_Y|^(2t)+|λ_Z|^(2t))^n−1.

Each equality uses only permutation of nonzero labels and tensor-product factorization. Negative Pauli eigenvalues cause no issue because absolute squares enter. The final bound ≤exp(3n r^(2t))−1 follows from 1+z≤e^z. For t=1, Hölder is trivial; any final Clifford was already removed in the diamond argument. No spatial locality or randomness was used. A similar valid nonstationary inequality with different local layers N_{j,i} replaces each sum in the Hölder product by ∏_i(1+∑_P |λ_{j,i,P}|^{2t})−1; this does not by itself identify a common cutoff scale for arbitrary heterogeneity.

## 3. Sharp lower on a connected alternating matching architecture
First choose P_*=argmax|λ_P|. Rotate standard CNOT gates by one fixed local Clifford basis change on every site taking Z to P_*; this preserves Clifford character and entanglement. It is enough to argue in the Z frame. On an even ring, bipartition vertices into even controls A and odd targets B. Alternating layers use the two perfect matchings of the nearest-neighbor ring, always oriented A→B. Each layer consists entirely of entangling CNOTs; their union is connected. Every Z_i for i∈A commutes with every such CNOT on either matching. Thus for any subset S⊂A the Pauli string Z_S=∏_{i∈S}Z_i is fixed by all cumulative gate label permutations T_j. Its Fourier coefficient in p is exactly λ_{P_*}^{t|S|}. Let Y∼p and define ±1 bits B_i=χ_{Z_i}(Y) for i∈A (taking the rotated frame when applicable). Their joint moments are E∏_{i∈S} B_i=λ_{P_*}^{t|S|}; these are all Walsh moments of the product of independent biased bits with mean λ_{P_*}^t, hence characterize that product law exactly. Under uniform Pauli error distribution all these bits are independent fair, since the Z_i are linearly independent and the symplectic form nondegenerate. The classical observation can also be obtained physically by performing the Bell-basis channel probe and reading those characters.

For a biased bit of mean b∈[−1,1], root fidelity to a fair bit is A(b)=(sqrt(1+b)+sqrt(1−b))/2. Then A(b)^2=(1+sqrt(1−b²))/2≤1−b²/4, so A(b)≤exp(−b²/8). For n/2 independent such outputs, total variation is at least 1−the root fidelity, hence ≥1−exp(−n r^(2t)/16). Total variation of p vs uniform before observing bits is at least this by data processing. This proves the lower for a ring requiring genuine entangling operations at every layer, not merely a product identity circuit.

Combining the upper and lower, if nr^(2t)→0 all possible circuits forget in complete diamond distance and general restart metric; if nr^(2t)→∞ this connected architecture has e,f→1. At any fixed accuracy below1, shifting t from t_n by a positive or negative constant times 1/|log r| gives the corresponding bounds. For a fixed r this is a bounded window; if r depends on n, use the same finite-n inequalities rather than presuming fixed width. No exact profile shape is asserted.

## Scope and prior-credit caution
Pauli Fourier convolution and orthogonal Choi discrimination are established mathematics; the exact architecture-independent Hölder inequality and matching connected lower are the proposed scoped proof. The archive's pre-existing R72 Clifford result proves a logarithmic lower for independent random Clifford gates with potentially nonunital affine noise via rare localized trajectories; this note instead handles every deterministic Clifford architecture with homogeneous Pauli noise and matches the sharp weak-noise worst-case coefficient with a connected deterministic example. Mele Hexagon2612.03973v2 gives an earlier logarithmic upper for arbitrary-connectivity noisy random circuits, a different gate ensemble and broader class of channels. The archive's number-conserving amplitude damping theorem also treats unrestricted connected but different gate/noise scope. No claim of overall novelty, no independent literature priority verification, and no extension to general unitary gates or nonunital noise here.
