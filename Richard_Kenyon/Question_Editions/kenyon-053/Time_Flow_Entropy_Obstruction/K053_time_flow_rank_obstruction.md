# K053 — zero area entropy for every lattice action induced by two times of one flow

## Source and exact claim

Kenyon, *An introduction to the dimer model*, arXiv:math/0310326v1, §6.3, PDF p.26, relates the dimer entropy of a periodic isoradial graph to the hyperbolic ideal polyhedron volume per period cell and asks whether a tiling can be constructed canonically, in an entropy-preserving fashion, using geodesic flow inside the polyhedron ([source](https://arxiv.org/pdf/math/0310326v1#page=26)). The existing K053 manuscript rules out invariant finite measure for complete, unreflected geodesic trajectories and supplies a rooted entropy-rate forward-ray sampler.

The following obstruction does **not** rely on the lack of an invariant measure, or on any particular geometry. It rules out a natural precise dynamical factor interpretation even after allowing billiard reflection, doubling, or a different probability-preserving geodesic flow: **two lattice translations cannot be represented by two fixed times of a one-parameter flow if the tiling law has positive entropy per cell.** It applies to nonlocal as well as local measurable factors, and to irrational as well as rational time ratios.

## Theorem

Let (Ω,μ) be a standard probability space and (T_t)_(t∈R) a jointly measurable measure-preserving flow. For any fixed real numbers a,b, consider the measure-preserving Z²-action

    S_(m,n) = T_(ma+nb).

Its Kolmogorov–Sinai entropy, normalized per Z² cell, is zero. Consequently no positive-area-entropy periodic tiling process can be a measurable factor of this action.

In particular, if `π:Ω→Tilings` pushes μ to a stationary dimer measure λ of positive entropy per period cell, and the two primitive translations σ₁,σ₂ satisfy π(T_a x)=σ₁ π(x) and π(T_b x)=σ₂ π(x) almost surely, then this is impossible. For the positive-entropy nondegenerate isoradial setting in Kenyon §6.3, the stated entropy-volume identity gives h_λ=V(P)/π>0.

## Proof

Let P be any finite measurable partition of Ω, represented by a q-valued label P(x); the case q=1 is trivial. Joint measurability and invariance imply the strong continuity of the Koopman unitary representation U_t on L²(μ). Here is a short self-contained argument. For f∈L² and φ∈L¹(R) of compact support, the weak/Bochner convolution vector f_φ=∫φ(t)U_t f dt exists (standardness gives separable L² and joint measurability gives strongly measurable integrand). U_s f_φ is continuous in s in L² by continuity of L¹-translation of φ. The span of these vectors is dense: if g is orthogonal to all f_φ then for every f its inner product with U_t f vanishes for almost every t. Taking a countable dense set of f gives a common full-measure set of t on which g is orthogonal to the range of the unitary U_t, so g=0. Uniform unitary norms extend strong continuity from the dense span to all of L².

Apply this to each partition indicator. The probability that P(T_t x)≠P(x) tends to zero as t→0. For ε>0, choose δ>0 so small that whenever |t|≤δ,

    H(P∘T_t | P) < ε.

Indeed if e=P(P∘T_t≠P), condition first on this mismatch indicator and then on P, yielding the bound h₂(e)+e log(q−1) (binary entropy h₂); it tends to zero.

For 0≤m,n<N write s_(m,n)=ma+nb and choose an integer k_(m,n) with |s_(m,n)−δ k_(m,n)|≤δ/2. All rounded indices obey |k_(m,n)|≤N(|a|+|b|)/δ +1, so there are at most C_δ N+C_δ distinct rounded indices. Let A_(m,n)=P∘T_(s_(m,n)), B_(m,n)=P∘T_(δ k_(m,n)). Invariance and the time approximation give H(A_(m,n)|B_(m,n))<ε. By the entropy chain rule and monotonicity of conditional entropy,

    H( (A_(m,n)) ) ≤ H( (B_(m,n)) ) + ∑_(m,n) H(A_(m,n)|B_(m,n))
                    ≤ (C_δ N+C_δ) H(P) + N² ε.

Divide by N², let N→∞ for fixed δ, and then ε↓0. This proves zero entropy per cell for every finite P, hence zero KS entropy.

For any measurable equivariant factor into a tiling process, pull back an arbitrary finite tiling partition. The action-join distributions are unchanged because π pushes μ to λ and intertwines the lattice generators; the almost-sure generator equalities extend to the countable Z² action after discarding a null set. Thus every finite tiling partition also has entropy zero, contradiction if the tiling process has positive area entropy.

No assumption of finite entropy for any single time map is needed; the join bound only uses H(P)<∞. The proof therefore also handles probability-preserving flows with infinite one-dimensional KS entropy.

## Interpretation limits

This is an obstruction specifically to **translation-equivariant factor maps for fixed time increments**. It does not disprove arbitrary orbit equivalences with state-dependent unbounded time cocycles, nor a non-stationary forward-ray bit sampler, nor a construction that does not identify the planar lattice translations with geodesic time shifts. A one-dimensional flow can furnish an entropy-rate sampler under a chosen rooted enumeration, as already proved in K053; that construction has a different entropy meaning. The original informal question leaves these interpretations open, so this strengthens the partial source response without claiming to rule out every possible notion of canonical construction.

Independent written mathematical proof; no new formal Lean proof. AI-assisted work.
