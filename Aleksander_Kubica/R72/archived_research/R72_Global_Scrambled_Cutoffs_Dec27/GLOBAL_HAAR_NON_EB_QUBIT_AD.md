# Truly non-EB qubit example: exact depth-two global Haar forgetting for strong amplitude damping
Private R72 continuation, 27 December 2026. This applies to a physical nonunital qubit channel that is NOT entanglement breaking. Gate depth counts a full global Haar scrambling layer; no local-depth or weak arbitrary-noise claim.

## Statement
Let AD_s be zero-temperature qubit amplitude damping with survival probability s∈(0,1), Kraus K_0=diag(1,√s), K_1=√(1−s)|0><1|. Write h(x)=−x ln x−(1−x)ln(1−x). If

    0<s<1/2,   h((1−s)/2)−h(s/2)>h(s),

then n-qubit channel Φ_n=AD_s^⊗n ∘ Ad_U ∘ AD_s^⊗n ∘ Ad_V, for arbitrary global preunitary V and independent global Haar U, satisfies with high probability

    ½||Φ_n−R_{σ_s^⊗n}||diamond →0,
    σ_s=diag(1−s/2,s/2).

The convergence is exponentially fast except an exceptionally small Haar probability by the rank-sensitive theorem in `GLOBAL_HAAR_KRAUS_RANK_SHARP_ENTROPY.md`. It also holds for max realized restart-output metric with factor2. One-layer min-replacer half diamond tends to1 for every V by the earlier repetition-block converse. Thus exact macro-depth2 threshold for this fixed strong AD range, no EB first layer. The entropy inequality holds, for instance, at s=1/8 (exact elementary check below), hence in a nonempty open range of strictly positive survivals.

## 1. Uniform approximate support compression after first damping
Define total excitation operator N_pop=Σ_i |1><1|_i. For z∈[0,1], the adjoint of AD_s sends single-site diag(1,z) to diag(1,1−s+s z); tensor product gives exact generating operator

    (AD_s^⊗n)†(z^N_pop) = (1−s+s z)^N_pop.

Equivalently its measurement of output excitation number on any computational basis input of weight w is Binomial(w,s). The adjoint of any output excitation-number projection is diagonal; this follows directly from local Kraus action on diagonal observables. Therefore for the projection P_{>pn} of output excitation weight >pn, each diagonal eigenvalue of its adjoint is Pr[Binomial(w,s)>pn] for some w≤n. By monotone coupling of extra Bernoulli trials this is at most Pr[Binomial(n,s)>pn] ≤ exp[−2n(p−s)^2] for fixed p>s (Hoeffding; integer rounding only strengthens strict threshold). Thus the effect inequality

    (AD_s^⊗n)†(P_{>pn}) ≤ ε_n I,  ε_n=e^(−2n(p−s)^2)

is uniform over all inputs, including arbitrary reference because evaluation depends only on system marginal. No initial diagonal assumption. Let P_n=I−P_{>pn}. For p<1/2 its rank is ≤ exp[n h(p)]: binomial coefficient sum up to pn, each corresponding independent Bernoulli(p) sequence has probability p^w(1−p)^(n−w)≥exp[−n h(p)] since w≤pn and p<1/2, and total probability≤1.

For arbitrary input state and preunitary, after first damping let ω_AR be actual joint state. It has tail Tr[(I−P_n)ω_A]≤ε_n, so by gentle measurement

    ||ω_AR−(P_n⊗I_R)ω_AR(P_n⊗I_R)||_1 ≤2√ε_n.

This compresses the entire joint output approximately into one fixed system subspace of dimension exp[n h(p)], not just the image of a selected reference probe. Crucial that no factor exponential in reference dimension appears.

## 2. Apply entropy-slack uniform-subspace theorem
The earlier rank-sensitive Haar proof was formulated for finite Kraus support ranges of rank≤k^n, but its core sections1–4 establish uniform complete decoupling on any given fixed system subspace V_n of dimension K_n≤exp(n R) whenever

    R<ln d,   R<S(J_M)−S(M(I/d)).

Indeed those sections use the subspace family only via dimension K_n and number of fixed ranges (one here); the final Kraus branch step is unnecessary. Replace K=k^n everywhere by upper exp(n R), choose α<½(ln d−R), choose entropy δ with slack >R+2δ; every estimate is identical. In particular all pure/mixed joint states supported within V_n converge uniformly to replacer under second Haar followed by M^⊗n, arbitrary external reference and offdiagonal Schmidt blocks. This is exactly the prior proof's conclusion, not a fresh independence assumption on ω.

For M=AD_s the normalized Choi has nonzero eigenvalues (1+s)/2 and (1−s)/2: Kraus vectors are Hilbert–Schmidt orthogonal, normalized squared norms equal those values. Hence S(J_M)=h((1−s)/2) and S(σ_s)=h(s/2). By the strict hypothesis and continuity choose p>s with p<1/2 and h(p)<S(J_M)−S(σ_s). Then rank of compressed support is ≤exp[n h(p)], satisfying uniform-subspace criterion. The corresponding second channel Ψ_n=AD_s^⊗n Ad_U has half trace error ≤δ_n→0 on every joint state supported within P_n, with high probability (δ_n exponential). For the projected subnormalized state ω'=P_nωP_n, same bound scales by its trace≤1; comparator uses Tr_A ω' even though subnormalized. For the difference ω−ω', centered map Ψ_n−R_{σ_s^⊗n} has complete trace norm contraction factor ≤2 (difference of two CPTP maps), so unhalved output error contribution≤4√ε_n. Triangle gives overall half trace error≤δ_n+2√ε_n uniformly over all probes. Since ω_R unchanged by first stage, comparator is σ_s^⊗n⊗original ρ_R. Full diamond follows, actual restart factor2 via triangle as before. No dimension overhead or assumption of classical reference.

## 3. Exact non-EB nature and explicit survival example
For s>0, normalized Choi partial transpose has a 2×2 principal block on |01>,|10> with offdiagonal √s/2 and one diagonal zero (other (1−s)/2). Determinant −s/4<0, so Choi not separable, hence AD_s not EB. It is nonunital for s<1, and nonreplacer for s>0. One-layer lower therefore holds by the explicit repetition decoder in prior EB note (that lower used no EB assumption).

At s=1/8, need h(7/16)>h(1/16)+h(1/8). Bound h(x)≤x ln(e/x) for 0<x<1, since −(1−x)ln(1−x)≤x. Thus h(1/8)+h(1/16)≤(3+10 ln2)/16. On [1/2−a,1/2], h''(x)=−1/[x(1−x)]≥−4/(1−4a²), and h'(1/2)=0; Taylor integral yields h(1/2−a)≥ln2−2a²/(1−4a²). At a=1/16, h(7/16)≥ln2−1/126. Difference from upper sum is at least (6 ln2−3)/16−1/126>0 because ln2>2/3 by integrating convex reciprocal or standard strict ln x≥2(x−1)/(x+1) for x>1. This is exact. Continuity gives an interval around s=1/8 and the entropy difference tends ln2 as s↓0 while h(s)→0, so all sufficiently small positive s are included. No claim of a precisely optimal strong-damping boundary.

## Scope / prior
Uniform binomial loss effect for amplitude damping was already used in R72 number-conserving dynamics; here there is no number-conservation assumption on the intervening Haar U, using only first-layer loss to compress output support. Standard gentle measurement, typicality, decoupling ingredients are credited in sibling notes. The actual new scoped deduction is uniform low-excitation support + entropy-slack subspace decoupling yielding exact two **global** scrambling layers for a genuinely non-EB qubit noise. Previous Mele random-circuit logarithmic bounds concern local design gates, different depth. Historical priority not established. No claim for all survival s, arbitrary weak deterministic gates, local circuits, or general non-EB channels. No Lean verification/public disclosure.
