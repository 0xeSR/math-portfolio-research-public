# Exact row-Hölder obstructions for repeated physical CPTP maps (including heterogeneous product noise)
Private R72 continuation, 27 Dec 2026. This note records exact counterexamples to generic row-Hölder extrapolations from the Choi proof, not counterexamples to the desired homogeneous unital qubit sharp diamond cutoff. They also do not disprove asymptotic cutoff with max retention in the heterogeneous case. No historical priority claim.

## Definitions
Let D=8, computational basis labels x∈{0,...,7} little-endian three bits, z_j(x)=(-1)^{bit_j(x)}, j=1,2,3, and Z_j corresponding diagonal Pauli. For a unital TP channel Φ define Q_tr=∑_{j≥1}Φ†(E_j)^2 using any orthonormal Hermitian basis with E_0=I/√D; Q_all=Q_tr+I/D. The desired row-bound extrapolation for a selfadjoint noise N repeated t times with arbitrary physical unitary interleavings is Q_tr≤D^{-1}Tr[(B_N|traceless)^{2t}] I. We show this generic statement false even for classical, strictly contractive, unital CPTP maps repeated with exactly the same spectrum.

## 1. Exact nonproduct CPTP counterexample
Define N to measure computational input x, then prepare classical y according to

   T(y|x)=[1+ (3/7)z_1(x) z_1(y) + (2/7)z_2(x)z_2(y) + (2/7)z_3(x)z_3(y)]/8.

Entries nonnegative because coefficients are nonnegative summing to1, and both row and column sums equal1 by orthogonality of nonconstant characters to identity. Thus N is a unital TP measure-prepare CPTP map. Symmetry T(y|x)=T(x|y) and complete dephasing make N Hilbert–Schmidt selfadjoint, with Liouville eigenvalues 1,a_1=3/7,a_2=a_3=2/7, all others zero (characters of degree≥2 and offdiagonal matrix units). All eigenvalues nonnegative, and contraction on traceless part strict. This is an 8-dimensional correlated classical noise, not independent product of single-qubit noises.

Let U be the computational permutation swapping labels 1 (001) and 6 (110) and fixing the six others. It is a genuine physical involutory unitary. Then Φ=N∘Ad_U∘N is selfadjoint. Its only nonzero traceless output-basis contributions to Q_tr arise from E_j=Z_j/√8. Write f_j=U†Z_jU, a diagonal sign function. The Fourier overlap coefficients on linear characters satisfy

   O_{ij}=(1/8)∑_x z_i(x) f_j(x)=δ_ij−(1/2)v_i v_j,
   v=(z_1(1),z_2(1),z_3(1))=(−1,+1,+1).

To verify exactly, the swap replaces z_j(1) by z_j(6)=−v_j and z_j(6) by z_j(1)=v_j. At the two changed labels, z_i(1)=v_i,z_i(6)=−v_i; each change in the product z_i f_j relative to z_i z_j is −2v_i v_j. Summing both and dividing by8 gives −v_i v_j/2; unchanged six terms are original. The original Fourier sum is δ_ij. This accounts for every one of eight labels and all nine linear overlaps. Explicitly O=(1/2)[[1,1,1],[1,1,−1],[1,−1,1]]. At x=0 all z_i(0)=1, hence

   c_j=N(f_j)(0)=∑_i a_i O_ij=a_j−v_j(a·v)/2,
   a·v=1/7, so c=(1/2,3/14,3/14).

Since N(E_j)=a_j E_j, selfadjoint Φ gives Φ†(E_j)(0)=a_j c_j/√8. Therefore

   8⟨0|Q_tr(Φ)|0⟩=∑_j a_j² c_j²
       =9/196+72/9604=513/9604.

The extrapolated spectral bound would give

   ∑_j a_j^4=(81+16+16)/2401=113/2401=452/9604.

Difference 61/9604>0. Thus Q_all likewise violates its corresponding bound (identity 1/8 term added to both sides). This is an exact t=2 counterexample to same-spectrum, same-map, selfadjoint, physically interleaved unital CP row-Hölder. Ordinary Frobenius Schatten Hölder remains correct; only partial trace/operator row analogue fails.

## 2. Exact independent product but heterogeneous counterexample
For a_i=(3ε,2ε,2ε), 0<ε<1/√12, choose local qubit channels N_i that measure Z and classically transmit a bit with independent flip probability (1−a_i)/2. This is a CPTP, unital, selfadjoint local map with Pauli eigenvalues (λ_X,λ_Y,λ_Z)=(0,0,a_i). All local a_i are in (0,1) under the stated ε condition. Put N=⊗_{i=1}^3 N_i. Unlike part 1, this is independent product noise; unlike the original target, the local channels are heterogeneous. Every diagonal character Z_S has eigenvalue a_S=∏_{i∈S}a_i, a_empty=1, and all offdiagonal Pauli basis elements are killed. Use the same swap U. For |S| even the two swapped labels have identical z_S value, so U†Z_SU=Z_S. For S,T of odd sizes, exactly as above the Fourier overlap is δ_ST−v_S v_T/2 where v_S=z_S(1)=∏_{i∈S}v_i. Odd characters have no overlap with changed even characters because the two changed-label contributions cancel, and even characters are invariant. Thus at x=0,

   c_S=N(U† Z_S U)(0)=a_S for even S,
   c_S=a_S−v_S C/2 for odd S,
   C=Σ_{T odd} v_T a_T=−a_1+a_2+a_3−a_1a_2a_3=ε−12ε³>0.

The difference between 8⟨0|Q_tr|0⟩ and the spectral benchmark ∑_{S≠empty}a_S^4 is

   Δ=Σ_{S odd}a_S²[(a_S−v_S C/2)^2−a_S²]
     =−C Σ_{S odd}v_S a_S³ + C²/4 Σ_{S odd} a_S².

But Σ v_S a_S³=−27ε³+8ε³+8ε³−(12ε³)^3=−11ε³−1728ε^9<0. Thus Δ>0. No approximation needed; ε=1/10 is a rational explicit example. The exact row-Hölder spectral product benchmark is false even for independent qubit noises once singe-site channels may differ. The result does not refute an upper in terms of max retention r rather than the exact product spectral moment, nor does it refute the desired homogeneous identical N^⊗n row bound.

## 3. Scope
Both examples use t=2 and a deterministic reversible classical non-linear physical gate. They violate only the auxiliary positive weighted Hilbert–Schmidt row bound proposed to prove complete diamond sharp coefficient, not necessarily any operational diamond bound; weighted χ² is sufficient but not necessary. No extrapolation to homogeneous Pauli noise. They identify independent homogeneous product structure as a potentially essential condition for the proposed exact operator row inequality. No novelty or rating claim, no Lean replay.
