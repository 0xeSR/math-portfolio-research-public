# R72: exact full-reference two-global-layer cutoff for biased mixed subsystem resets

2026-12-27. Written proof pending independent audit. A physical nonunital extension of the previous pure-gauge reset model, with an information-spectrum fluctuation law rather than a flat-environment MP law.

## Theorem

Fix m≥2, k≥2, and a state σ on C^m which is not maximally mixed on the full m-space. A physical site has logical subsystem C^k and gauge C^m. Let N(X)=Tr_gauge X⊗σ, a local reset channel, and for n sites let U_n be Haar unitary on (C^k⊗C^m)^{⊗n}. Study
    C_n=N^{⊗n} ∘ Ad_{U_n} ∘ N^{⊗n}.
Writing H=S(σ), V=variance of the information −ln λ when a nonzero eigenvalue λ of σ is sampled with probability λ, the minimum-replacer half diamond distance Δ_n satisfies
    Δ_n→0  if ln m + H > 2 ln k,
    Δ_n→1  if ln m + H < 2 ln k,
    Δ_n→1/2 if ln m + H = 2 ln k and V>0,
in probability over U_n.

More generally logical size A_n→∞ need not be k^n: if  (2 ln A_n−n ln m−nH)/sqrt(nV)→z, V>0, the limit is standard Gaussian CDF at z, including infinite z. The same limits hold against the deterministic replacer τ_{A_n}⊗σ^{⊗n} on physical output. If σ uniform on proper support rank r<m (including pure r=1), V=0; in that case with λ_n=(mr)^n/A_n²→λ∈(0,∞), the previous single-layer flat-rank theorem gives exact limit ½∫|x−1|dMP_{1/λ}(x); strict 0/1 limits correspond to λ_n→∞/0. The statement excludes σ=I_m/m.

## Proof

A=A_n, M=m^n. Identify the physical tensor power with logical A times gauge M via fixed permutation of factors. Put η=σ^{⊗n}, D_phys=A M. The logical channel is
    Ψ_U(X)=Tr_g[ U (X⊗η) U† ].
Then C_n=E_η Ψ_U T, where T=Tr_g and E_η(X)=X⊗η are CPTP and T E_η=id_A. For any logical σ' comparator, contraction gives
    ||C_n−R_{E_η(σ')}||diamond ≤ ||Ψ_U−R_{σ'}||diamond.
For any physical comparator ω, precompose with E_η and postcompose with T to get
    ||Ψ_U−R_{T(ω)}||diamond ≤ ||C_n−R_ω||diamond.
Taking infima yields equality of minimum-replacer distances, while the two displayed bounds imply equality specifically for the tracial logical versus τ_A⊗η physical comparator. This uses no assumption about admissible initial physical entanglement.

Since σ≠I_m/m, entropy H<ln m. Fix ε∈(0,ln m−H). For its n-letter eigenvalue law p_i consider T_n={i: −ln p_i≤n(H+ε)}; zero eigenvalues omitted. By LLN, mass P_n→1 and support cardinality G_n≤exp(n(H+ε)). Let η' be η projected onto this eigenbasis support and renormalized, with weights p_i'=p_i/P_n on T_n. Then ||η−η'||1=2(1−P_n)→0 and G_n/M→0 exponentially. For any unitary and reference, replacing η by η' in Ψ_U perturbs diamond by at most this trace norm, using tensor-product trace norm multiplicativity and contractions. The physical comparison reduction was exact already, so analyze logical Ψ'_U.

The restriction of Haar U to A⊗C^{G_n} is a uniform (A M)×(A G_n) isometry. Couple it exactly in law to V=Z(Z†Z)^(−1/2), Z=(A M)^(−1/2) standard complex Gaussian rectangular matrix. With dimension ratio G_n/M→0, the Gram concentration proved by the elementary weighted covariance net argument gives ||Z†Z−I||op→0 in probability. Consequently ||V−Z||op→0 and ||Z||op→1. For all reference systems and density inputs trace norm inequality
    ||V ρ V†−Z ρ Z†||1 ≤ ||V−Z||op (||V||op+||Z||op)
holds also if ρ includes tensor factor η'. Thus Ψ'_U is o_P(1) diamond-close to the unnormalized Gaussian logical CP map obtained with Z (HP diamond supremum over density inputs). Coupling preserves law, so all in-probability conclusions transfer to Haar.

Reshape Z into its M environment-output and G_n gauge-input blocks (each A×A). All entries, across all pairs (e,i), are independent Gaussians scaled by 1/sqrt(A M). If G_{e,i} denotes the unscaled standard matrix, Gaussian logical map is exactly
    L(X)=(1/A) Σ_{e=1}^M Σ_{i∈T_n} (p_i'/M) G_{e,i} X G_{e,i}†.
Hence its effective deterministic weights are p_i'/M repeated M times, total one, max≤1/M→0. Weighted Gaussian theorem applies with input/output both A and condition (A/B)max weight→0 automatic. It proves full min and tracial half diamond limits, which pass to Ψ_U by these channel perturbations. In detail, the law of −ln(p_i'/M) under the effective weight distribution equals law of n ln m−ln p_i+ln P_n conditional on T_n. Conditioning changes probabilities by at most 1−P_n; shift ln P_n→0. The iid CLT or LLN for −ln p_i (sum of independent copies of −ln eigenvalue) therefore gives exactly the specified Gaussian or strict entropy profile by weighted heavy/middle/light theorem, even for asymptotic offsets 2 ln A_n of order sqrt n. For V=0 all p_i on their support equal r^(−n), no truncation needed (all indices in T_n). Effective Gaussian ensemble is flat with M r^n Kraus matrices, independent; previous flat environment MP theorem applies under normalization (physical A-to-A equal dimensions, Kraus count→∞), plus current Haar perturbation. This proves all claims.

## Scope and dependencies

The theorem is for two layers of parallel reset and one unconstrained global Haar gate (macro-depth, not depth of local elementary gates). The original physical channel N is nonunital for σ≠I_m/m; it is not entanglement breaking for k≥2, since identity on the logical subsystem is retained. The random circuit can have strongly nonunital local repeated thermal-gauge reset, but no general CPTP noise theorem follows. Relatively large k versus gauge dims is allowed; the minimum over arbitrary output states is essential and is explicitly controlled. We do not assume arbitrary Haar purification of a mixed environment is Gaussian on the whole input space; the strict entropy deficit H<ln m gives a uniformly approximating low-rank typical support on which the Stiefel coupling is valid. Fully maximally mixed gauge is excluded, not approximated by this argument.

Depends on previously written weighted-Gaussian entropy-spectrum theorem and prior flat single-layer MP critical profile; no new external probability result beyond LLN/CLT and Gaussian net bounds. Related primary literature includes random quantum channels, one-shot decoupling and random mixed-environment channels; historical novelty not yet established. AI-assisted research and writing.
