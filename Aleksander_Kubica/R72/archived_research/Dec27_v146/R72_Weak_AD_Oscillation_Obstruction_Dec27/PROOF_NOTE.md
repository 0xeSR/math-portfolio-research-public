# R72: one-step complete coordinate-oscillation contraction cannot cover arbitrarily weak AD

2026-12-27. Auxiliary obstruction, not counterexample to dense logarithmic forgetting.

On two qubits (arbitrary external reference allowed), let D_i computational dephasing conditional expectation on observables and E_i complete depolarizing conditional expectation. For Hermitian O define a_i=½||O00−O11||op, b_i=||O−D_iO||op, c_i=||O−E_iO||op. As in robust oscillation proof, c_i≤a_i+b_i. For any weight λ>0 set F_λ=Σ_i(a_i+λ b_i).

Let P be any single-site traceless Pauli of op norm1. Under noiseless Haar pair conjugation O_U=U† P U, normalized trace zero and op norm1. Conditional expectation telescoping yields
    c_1(O_U)+c_2(O_U)≥||O_U−E_1E_2 O_U||op=1
for every U. There exists a unitary U_* mapping P to Z⊗Z by conjugation (both Hermitian have eigenvalues ±1 multiplicity2; CNOT gives case P=Z target). At this U_*, E_i(Z⊗Z)=0 for both i, so sum c=2. Function continuous in U, so some open Haar-positive neighborhood has sum c>3/2. Haar measure full support on compact U(4) (every nonempty open set positive by finite covering translates), hence expectation≥1+η for absolute η>0. Distribution of U† P U same for any single-site Pauli by Haar invariance, so η common.

Now one backward dense layer T_γ=(AD_γ†⊗AD_γ†)∘Ad_(U†). AD_γ approaches identity in diamond as γ↓0; explicit Kraus K0−I op norm1−sqrt(1−γ), K1 op norm sqrtγ, so
    ||AD_γ−id||diamond ≤ 2||K0−I||op+||K1||op² ≤ 2(1−sqrt(1−γ))+γ→0.
Here expand K0 X K0†−X and use ||K0||≤1, ancilla tensor op bounds. Dual cb op norm same. Product adjoint difference from identity thus at most twice this using tensor triangle and channel norms1. For every U, ||T_γ(P)−O_U||op≤δ(γ)→0 uniformly. Each c_i is Lipschitz with constant≤2 (id−E_i norm≤2). Thus E Σ c_i(T_γP)≥1+η−4δ(γ)>1 for all sufficiently weak γ>0.

For any λ>0, F_λ(O)≥min(1,λ) Σ c_i(O). Choose P=Z on one site if λ≥1 (F_λ(P)=1) and P=X if λ<1 (F_λ(P)=λ). Then Haar distribution unchanged, and for sufficiently weak fixed γ independent of λ,
    E_U F_λ(T_γ(P)) > min(1,λ)=F_λ(P).
Therefore no choice of positive weight λ, even γ-dependent, gives expected one-step contraction F_λ for ALL observables at weak AD. In particular no deterministic nonnegative one-step influence matrix with expected weighted column contraction for those same a,b coordinates can prove the target by straightforward optimization, because it would imply contradicted expectation inequality for P.

No statement against multi-step grouping, different nonlocal seminorm, random tensor methods, or actual full diamond forgetting. Obstruction arises from unitary spreading in additive local oscillation even before quantum noise; previous small-coherence contraction relied on a qualitatively different classical transport structure. AI-assisted research and writing.
