# Two global Haar stages forget whenever second-channel conditional Choi entropy exceeds first-channel entanglement cost
Private R72 continuation, 27 December 2026. This is the clean operational generalization of the preceding branch-compression results, using the established parallel entanglement-cost theorem rather than claiming its minimax/compression machinery as novel. The new scoped deduction is the prior rank-sensitive Haar subspace decoupling applied to an approximate low-Schmidt-number simulation of the first channel. No historical priority established, no general local-depth result.

## Theorem
Let A,M:M_d→M_d be arbitrary fixed CPTP local channels. Use natural logarithms throughout. Let E_C^parallel(A) be the usual asymptotic parallel entanglement cost of channel simulation with free LOCC (in nats per local input, defined using log Schmidt rank of maximally entangled resource, simulation accurate in diamond for A^⊗n). Put σ=M(I/d) and J_M normalized Choi. If

    S(J_M)−S(σ) > E_C^parallel(A),

then with probability tending to1 over an independent global Haar U on n qudits,

    ½|| M^⊗n ∘ Ad_U ∘ A^⊗n ∘ Ad_V − R_{σ^⊗n} ||diamond →0

uniformly over all initial global unitaries V, all system inputs, all arbitrary passive quantum references (including circuit-adaptive probes in the norm). The bound is an exponentially small Haar-support error plus the chosen entanglement-cost simulation's diamond error, tending to zero; no exponential simulation-error rate asserted absent explicit construction. This covers nonunital and non-EB channels. If A=M nonreplacer and inequality holds, exact global macro-depth2 follows from earlier one-layer repetition-code lower against any comparator. Since E_C^parallel(A)≤E_F(A), the same conclusion holds under the stronger single-letter condition S(J_M)−Sσ>E_F(A), where E_F(A)=max_{pure ψ_{AR}} E_F((A⊗id)ψ). All these quantities are standard channel entanglement measures, not new definitions.

## 1. Simulation implies approximate bounded Schmidt-number channel
Pick fixed R with E_C^parallel(A)<R<S(J_M)−Sσ. Araki–Lieb on the Choi state gives S(J_M)−Sσ≤ln d, so R<ln d. By definition/achievability of parallel entanglement cost, there is a sequence of LOCC simulations with maximally entangled resource of Schmidt rank K_n≤exp(n R) (rounding integers / slack harmless) implementing CPTP maps A'_n such that ||A'_n−A^⊗n||diamond→0. This is the standard entanglement-cost setup of Berta–Brandão–Christandl–Wehner arXiv:1108.5357, not an assumed adaptive sequential simulation cost. The simulations are chosen independently of Haar U.

The normalized Choi state of A'_n has Schmidt number≤K_n across retained input reference and output system. To verify, Alice prepares the input-system/reference Bell vector locally (both halves initially on her side) and shared maximally entangled resource of Schmidt rank K_n with Bob. Across Alice+reference vs Bob, total initial pure state Schmidt rank is K_n. Each LOCC branch applies local product Kraus operators, which cannot increase Schmidt rank of a pure state since matrix rank of its coefficient matrix under left/right multiplication cannot increase. Classical mixing and local tracing ancillas preserve the upper bound on Schmidt number (trace over local ancillas can be written as local Kraus ensemble). Thus final retained reference-output density operator has a decomposition into pure states of Schmidt rank≤K_n. An arbitrarily many-round limiting LOCC implementation causes no issue: this bounded Schmidt-number set is closed, being the convex hull of compact bounded-rank pure states in a finite-dimensional space. This argument does not assume simulation transcripts known to the later Haar gate.

Write D=d^n. By Carathéodory in real Hermitian trace-one dimension D^4−1, this Choi admits a finite decomposition into at most D^4+1 such pure states. Matrix vectorization maps each normalized Choi pure state to Kraus operator rescaled by its weight and √D, and its Schmidt rank is exactly matrix rank. Hence A'_n has a finite Kraus representation with each rank≤K_n and term count≤D^4+1 (exponential in n). Output ranges of these Kraus matrices are fixed system subspaces, independent of U.

Conversely, an exact CPTP channel with a rank≤K Kraus decomposition can be simulated using maximally entangled rank K and free classical communication: Alice locally applies the Kraus instrument to the input (preserving arbitrary reference), each branch output supported in a known K-dimensional subspace; Alice compresses that subspace isometrically, teleports a K-level system with the resource, sends branch label, Bob decompresses. This verifies the operational link between one-shot Schmidt-number restriction and entanglement resource dimension (not required for the forward proof). No claim this observation is new.

## 2. Quenched Haar complete forgetting of the simulated channel
Apply the uniform-subspace proof in `GLOBAL_HAAR_KRAUS_RANK_SHARP_ENTROPY.md` to the finite family of ranges of A'_n's Kraus operators. That proof does not require these ranges to arise from a tensor product or from a first channel with fixed local Kraus rank; only their count grows exponentially and their dimensions are ≤exp(n R). Its section1–4 argument uses Dη²≫K_n n, possible because R<ln d, and mean rectangular cross error exponent S(J_M)−Sσ−R−2δ>0 for a small fixed δ. Thus it yields, with probability tending to1 superexponentially, an exponential bound on the half diamond to σ^⊗n replacer for M^⊗n Ad_U A'_n Ad_V, uniformly over V and arbitrary reference. The final positive Kraus branch sum is valid for this n-dependent simulated map because it is CPTP and each Kraus range belongs to fixed subspace family.

By diamond contraction under compositions with CPTP and unitary channels,

   ½|| M^⊗n Ad_U A^⊗n Ad_V − M^⊗n Ad_U A'_n Ad_V ||diamond
      ≤ ½||A^⊗n−A'_n||diamond →0.

Triangle proves theorem. For max actual restart-output metric, each actual restart output is itself close to σ^⊗n by the same bound, so factor2. For one-layer min-replacer lower if A=M nonreplacer, earlier explicit independent repetition blocks (without any quantum assist) still apply.

## 3. Non-EB qubit application: AD survival s=1/4 exact witness
For zero-temperature qubit AD_s, normalized Choi eigenvalues (1±s)/2, tracial-input output diag(1−s/2,s/2), so second-channel entropy slack is

    C(s)=h((1−s)/2)−h(s/2)

with binary entropy h in nats. By the standard one-sided qubit concurrence factorization law (Konrad et al arXiv:0708.0180) and Wootters E_F formula, max input E_F(AD_s) equals Choi E_F, namely

    E_F(AD_s)=h((1−√(1−s))/2).

Indeed Choi concurrence is √s, since its X-state coherence between |00> and |11> is √s/2 while one of the crossed populations is zero; the usual Wootters formula gives √s. For any pure two-qubit input, concurrence after AD is product of this value with input concurrence≤1 (any larger purifying reference reduces to qubit Schmidt support), yielding maximal E_F at maximally entangled input. E_C^parallel≤E_F is already part of the Berta et al. regularized entanglement-cost formula; a very recent qubit exact entanglement-cost preprint arXiv:2612.03467 claims equality with Choi E_F as well, not needed here.

At s=1/4 we verify C(s)>E_F(AD_s) with exact elementary bounds. Put x=(2−√3)/4<1/14 because √3>12/7. Since h(x)≤x ln(e/x) and x ln(e/x) increasing on (0,1), E_F≤(1+ln14)/14. Meanwhile

    C(1/4)=h(3/8)−h(1/8)=(7ln7−3ln3−5ln5)/8.

The latter exceeds (1+ln14)/14 iff 45ln7−21ln3−35ln5−4ln2>4. It is enough that

    7^45·4^4 > 3^21·5^35·2^4·11^4,

since e<11/4 (e-series through 1/4! plus remainder bounded by geometric 1/120·6/5<11/4 minus partial sum). The exact two integers are

    27393767532441096539227212898544072910592
    > 7131604070082446560263633728027343750000.

Thus the strict entropy-cost criterion holds at survival25%, and AD_s is non-EB for every s>0 as proved via Choi partial transpose in sibling AD note. This extends the explicit same-channel two-macro-layer forgetting witness from survival20% (jump support) to25% under established channel entanglement cost. No claim that criterion is necessary or optimal, or covers weak damping/high survival. The global Haar macrostep is not local elementary gate depth.

## Prior-credit hold / scope
Berta, Brandão, Christandl, Wehner, *Entanglement Cost of Quantum Channels*, arXiv:1108.5357, IEEE TIT 59(10):6779–6795 (2013), explicitly develops the regularized channel entanglement-of-formation cost, Kraus minimax interchange, postselection and LOCC simulation of parallel non-iid inputs. Do not attribute those results or minimax to this project. Wilde arXiv:1807.11939 distinguishes adaptive sequential cost from parallel; we only need the latter here. Recent arXiv:2612.03467 discusses exact entanglement cost for qubit channels including amplitude damping; that is prior for the qubit rate formula. Konrad et al arXiv:0708.0180 covers concurrence factorization, Wootters' two-qubit entanglement formula standard. Dupuis et al arXiv:1012.6044 decoupling and prior Haar concentration references credited in earlier notes. The candidate mathematical contribution is specifically the sufficient channel-entanglement-cost/second-channel-Choi-entropy inequality for **quenched complete diamond forgetting after two globally scrambled stages**, via the rank-sensitive uniform support theorem, not the entanglement cost or generic decoupling theorems. No independent historical priority claim, no Lean replay/publication, no 9.9 alert. No statement of arbitrary locally implemented circuit or general weak nonunital noise.
