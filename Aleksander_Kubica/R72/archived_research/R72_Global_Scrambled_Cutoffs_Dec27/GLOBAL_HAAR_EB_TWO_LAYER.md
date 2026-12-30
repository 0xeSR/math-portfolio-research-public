# Two global Haar macro-layers suffice for complete forgetting under nonunital entanglement-breaking noise
Private R72 continuation, 27 December 2026. This concerns global n-qudit interaction and complete diamond norm for the *realized* channel; the Haar gate need not have shallow physical local implementation. Historical priority not established; no claim for non-EB first layer in this note's principal theorem.

## Principal theorem
Fix a nonreplacer entanglement-breaking CPTP channel N:M_d→M_d (d≥2), and let σ=N(I/d). If either σ≠I/d or Tr J_N²<1/d (normalized Choi), consider on n qudits

   Φ_{2,n}=N^⊗n ∘ Ad_U ∘ N^⊗n ∘ Ad_V,

where V is any global unitary and U independent Haar on C^{D}, D=d^n. Then with probability tending to1, uniformly over V and arbitrary passive quantum references,

   ½||Φ_{2,n}−R_{σ^⊗n}||diamond →0.

More explicitly the bound is exp(−c n)+D^(−1/4) for some fixed c>0 and all sufficiently large n except probability ≤2L^n exp(−c'√D), where L is a finite pure-preparation count for N and c' absolute. The same result holds for max actual restart metric f≤2 times this bound, because every restart output is itself close to σ^⊗n. Conversely, for one layer N^⊗n∘Ad_V, even the minimum over all output comparator states of half diamond tends to1, for every V. Thus for every nontracial-output nonreplacer EB noise (including arbitrarily weak nonunitality), the exact global macro-layer forgetting threshold is2. This does not apply to local elementary gate depth or to general non-EB amplitude damping.

## 1. Haar second moment and output typical projection
Let J_N=(id⊗N)(|Ω_d><Ω_d|), normalized. Since N is EB, J_N is separable with input marginal I/d. For any separable density J=∑ p_i α_i⊗β_i, β_i≤I implies J≤J_A⊗I. Hence J_N≤I/d⊗I and Tr J_N²≤Tr J_N(I/d⊗I)=1/d. Equivalently superoperator Frobenius norm ||N||_F²=d²Tr J_N²≤d. Tensoring gives ||N^⊗n||_F²=||N||_F^(2n)≤D.

For a Haar random unit vector ψ∈C^D, E ψψ†=I/D. The centered Haar covariance on traceless Hermitian basis is identity scaled by 1/[D(D+1)], via E(ψψ†)^⊗2=(I+Swap)/[D(D+1)] (invariance and symmetric projector). Thus for Ω=N^⊗n(ψψ†),

   E||Ω−σ^⊗n||_2²=||B_{N^⊗n}||_F²/[D(D+1)]≤1/(D+1),

where B denotes traceless input action; equality need not hold since identity component excluded. If Tr J_N²<1/d, the stronger bound is (d²Tr J_N²)^n/[D(D+1)], hence E½||Ω−σ^⊗n||_1≤½√{(d²Tr J_N²)^n/(D+1)} decays exponentially using rank≤D.

For σ nontracial, entropy S(σ)<ln d. Choose fixed δ>0 with S(σ)+δ<ln d. On eigenvectors of σ^⊗n with nonzero eigenvalue λ, take typical projection P_n retaining |−lnλ−nS(σ)|≤nδ. Then rank P_n≤e^{n(S(σ)+δ)} because each retained eigenvalue≥e^{-n(S+δ)} and total mass≤1. Tail β_n=Tr[(I−P_n)σ^⊗n] decays exponentially by Hoeffding on the bounded finite-support random variable −ln eigenvalue of σ; if σ has zero eigenvalues they receive zero probability and contribute no tail; if spectrum uniform on its support then β_n=0 exactly. Since EΩ=σ^⊗n, E Tr[(I−P_n)Ω]=β_n. Gentle measurement for projector gives ||Ω−P_nΩP_n||_1≤2√Tr[(I−P_n)Ω]; same for σ^⊗n. Triangle, rank-HS inequality on P_n and Jensen yield

   E (½||Ω−σ^⊗n||_1) ≤2√β_n + ½√{e^{n(S(σ)+δ)}/(D+1)}.

Both terms decay exponentially. This uses output typical rank rather than incorrectly treating near-singular ambient state as uniformly faithful. If σ pure, N necessarily a pure replacer by positivity and support, excluded by hypothesis (upper still trivial).

## 2. Uniformity over all finite preparations via sphere concentration
By the measure-and-prepare characterization of EB channels, write N(X)=∑_{a=1}^L Tr(M_a X)|φ_a><φ_a| with finite POVM {M_a}; local mixed preparations can be refined into finitely many spectral pure states by splitting POVM weights. Existence of a finite representation follows from finite-dimensional separability of Choi (Carathéodory). Thus N^⊗n has at most L^n fixed pure product preparation vectors φ_{a_1}⊗...⊗φ_{a_n} independent of any input and gates. Every such vector under Haar U is individually uniform on the unit complex sphere; no independence among these vectors is asserted or needed.

Let h(ψ)=½||N^⊗n(ψψ†)−σ^⊗n||_1 on unit sphere in real dimension 2D. It is 1-Lipschitz for Euclidean norm: reverse triangle and trace-distance data processing bound |h(ψ)−h(ϕ)| by the pure-state trace distance sqrt(1−|<ψ,ϕ>|²)≤||ψ−ϕ||_2 (the latter follows from 1−|z|²≤2−2 Re z). Lévy's lemma in mean-centered form gives Pr[h>E h+η]≤2 exp(−c' D η²) for absolute c'>0 (any equivalent median version shifts the mean by O(D^-1/2), absorbed into η). Set η=D^-1/4. A union bound over at most L^n fixed preparations yields probability ≤2L^n exp(−c'√D) that any realized vector Uφ_a has h above the common mean bound+η. The latter goes to zero since √D exponential in n dominates log L^n. Crucially this establishes max over all preparation vectors BEFORE choosing the arbitrary circuit input or reference; the result is quenched, not annealed input-specific decoupling.

## 3. Full-reference mixture reduction
For every joint input ρ_AR with arbitrary reference R, first Ad_V then N^⊗n produces

   ω_AR=∑_a |φ_a><φ_a|⊗R_a,

where R_a=Tr_A[(√M_a⊗I)(Ad_V⊗id)(ρ)(√M_a⊗I)]≥0 for the tensor-product POVM and ∑_a R_a=ρ_R. (The index a denotes an n-tuple.) After U then N^⊗n, subtract σ^⊗n⊗ρ_R to get ∑_a (N^⊗n(Uφ_aφ_a†U†)−σ^⊗n)⊗R_a. Its half trace norm is at most max_a h(Uφ_a), by triangle, multiplicative trace norm for tensor factors and ∑ Tr R_a=1. Hence half diamond same bound, using arbitrary-state/reference optimization of channel difference. This uniform result holds simultaneously for every V, even if chosen after U (because the first EB stage always uses the same prep family and positive blocks). Any actual restart output lies that close to σ^⊗n, hence triangle bounds max restart metric by twice the displayed half diamond.

## 4. One-layer deterministic lower against ANY replacer
For nonreplacer N there exist two input states ρ_0,ρ_1 with different outputs; choose a binary POVM on one output such that its Bernoulli probabilities differ p_0<p_1 (e.g. Helstrom effect). Divide n sites into m=floor(sqrt n) disjoint blocks of size k=floor(sqrt n), ignoring leftovers. For message x∈{0,1}^m encode ρ_{x_j}^⊗k in block j, any fixed states on leftovers; if a global preunitary V is present choose its inverse applied to this product state as actual input. Measure the binary POVM sitewise and decode each block by comparing sample mean to midpoint (p_0+p_1)/2. Hoeffding error per block ≤exp[−k(p_1−p_0)^2/2] (larger constant harmless), so probability of recovering entire x is at least 1−m exp(−c k), tending to1 uniformly over x. Decoder is a single fixed POVM with 2^m possible messages. For any comparator density ω on outputs, one message x has probability ≤2^(−m) under that decoder on ω. Using that message input, trace-distance test event x shows output vs ω distance≥1−m exp(−c k)−2^(−m). Thus min-replacer half diamond tends to1 uniformly over every V and every comparator ω, already without reference. This matches depth2 upper.

## 5. Broader second-noise entropy criterion (not required EB second layer)
In fact the valid one-Haar pure-vector average bound extends to any local CPTP second-channel M with output baseline σ_M=M(I/d) and strict entropy slack

    S(J_M) > S(σ_M),

where J_M normalized Choi. No EB assumption on M. This permits two distinct stages N (first EB) and M (second potentially non-EB), second Haar in between. The proof uses simultaneous spectral truncation of the CP map and output typical projection rather than relying on an unsmoothed Choi purity. Here are all details.

Choose δ>0 with S(J_M)−S(σ_M)>2δ. Let J_typ be J_M^⊗n restricted to its eigenvectors with eigenvalues in exp[−n(S(J_M)±δ)]; since projection commutes, 0≤J_typ≤J_M^⊗n and missing trace β_J exponentially small (finite local support). It defines a CP map T_n with T_n≤_cp M^⊗n, hence T_n is trace-nonincreasing and E Tr[(M^⊗n−T_n)(ψψ†)]=β_J on Haar pure ψ. Similarly comparator T_n(I/D)≤σ_M^⊗n and trace difference β_J. Frobenius norm squared of T_n is D²Tr J_typ²≤D² exp[−n(S(J_M)−δ)] since retained eigenvalues each ≤that bound and total trace≤1. Haar covariance gives E||T_n(ψψ†)−T_n(I/D)||²_2≤exp[−n(S(J_M)−δ)]. Let P be output typical projection of σ_M^⊗n of rank≤exp[n(S(σ_M)+δ)] and tail β_out exponentially small; tails of T_n(I/D) and average T_n(ψψ†) are ≤β_out by CP domination. Gentle measurement extends to positive subnormalized outputs by normalizing and multiplying (trace≤1 gives same bound). Thus triangle and rank-HS yield

    E½||M^⊗n(ψψ†)−σ_M^⊗n||_1
       ≤β_J+2√β_out + ½ exp[−n(S(J_M)−S(σ_M)−2δ)/2].

Then identical Lipschitz/union and preparation argument proves two-stage quenched complete forgetting whenever first M_1 is any fixed EB channel and second M_2 has this entropy slack. All nonunital EB M_2 have the slack: J_M≤I/d⊗I implies eigenvalues≤1/d and S(J_M)≥ln d>S(σ_M). Unital EB channels with Tr J_M²<1/d also have S(J_M)>ln d by Rényi monotonicity (or eigenvalue bound strict). This broader statement does not say the second layer must be EB, and does not assume the first two channels equal. The one-layer lower for the same-channel principal theorem is unchanged.

## Primary prior-credit hold
Horodecki–Shor–Ruskai arXiv:quant-ph/0302031 gives the EB measure-and-prepare characterization. Popescu–Short–Winter arXiv:quant-ph/0511225 uses Lévy concentration for canonical quantum typicality; Goldstein et al. arXiv:cond-mat/0511091 is also canonical typicality. Dupuis–Berta–Wullschleger–Renner arXiv:1012.6044 gives one-shot decoupling for arbitrary CP maps via smooth entropies; the entropy-slack fixed-input bound is a standard decoupling situation, not a claimed novel decoupling theorem. The candidate distinction is the use of finite EB prep range, strong sphere concentration and exact one-layer converse to give the quenched *channel diamond* two-macro-layer threshold uniformly over inputs, passive references and arbitrary preunitary V. Mele Hexagon2612.03973v2 treats typical logarithmic local noisy random-circuit forgetting, different gate-depth notion; Fefferman et al. PRX Quantum5:030317 treats nonunital random circuit sampling, not this theorem. Historical priority of the exact global EB threshold not established; no local-depth, arbitrary non-EB first stage or 9.9 claim. No formal Lean verification or public disclosure.
