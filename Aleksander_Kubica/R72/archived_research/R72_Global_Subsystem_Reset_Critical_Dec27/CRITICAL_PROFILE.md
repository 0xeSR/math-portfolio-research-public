# Exact critical complete-diamond profile for independent Haar-Stinespring channel compositions

Private R72 follow-up, 27 December 2026. Extends sibling matching proof to exact critical profile of subsystem-reset nonunital family. Needs independent review of combinatorial cancellation; random-matrix/tensor-network and single-channel precedents strongly relevant. No historical priority claim.

## Theorem
K=k^n, M=m^n for fixed k,m≥2, q≥1 fixed, and M^q=K². Let L_1,...,L_q independent Haar-Stinespring channels C^K→C^K with environment dimension M, L=L_q...L_1. Then in probability

  ½||L−R_{I/K}||diamond → c_* = 3√3/(4π),
  min_ω ½||L−R_ω||diamond → c_*.

For subsystem-reset physical model N(X)=Tr_aux X ⊗ pure_aux, t=q+1 global Haar macro-layers (first preunitary arbitrary), critical complete diamond to tracial-logical/pure-aux replacer and min-replacer error converge to c_*≈0.4135. Combined with strict sides this is full trichotomy for this family. Not local elementary depth or generic nonunital noise.

## 1. Gaussian replacement in diamond
Use independent Gaussian Kraus maps T_j(X)=Σ_i G_{j,i} X G_{j,i}† as sibling note, entries centered complex Gaussian variance 1/(KM). Haar channel L_j=T_j∘Ad_{S_j^-1/2}, S_j=Σ G†G. On high-probability Gram events ||S_j−I||∞≤C/√M, hence A_j=S_j^-1/2 obeys ||A_j−I||∞=O(M^-1/2), norm≤1+O(M^-1/2). CP map T_j diamond norm equals ||T_j†(I)||∞=||S_j||∞≤1+O(M^-1/2). Expanding A_j X A_j−X=(A_j−I) X A_j + X(A_j−I) gives complete trace-norm bound ||Ad_Aj−id||diamond≤||A_j−I||∞(||A_j||∞+1). Thus ||L_j−T_j||diamond=O(M^-1/2). Fixed-q composition telescope using CPTP L norm1 and T norm≤1+o yields

    ||L−T_q...T_1||diamond=O_q(M^-1/2)→0 in probability.

No operator-norm closeness of rescaled Choi assumed. Gaussian maps need not TP.

## 2. Exact sequential Wick moment formula
Z=(T_q...T_1⊗id)(|Ω_K><Ω_K|), Ω normalized Bell on system B and reference R. For replica number l≥1 and permutations π∈S_l, P_π acts by P_π|v_1,...,v_l>=|v_{π^-1(1)},...,v_{π^-1(l)}>. |π|=l−number of cycles (transposition distance to id), d(π,σ)=|π^-1σ|. For a single Gaussian map T, expected replica map is

  mathcal T_l(X)=E T^{⊗l}(X)=K^-l Σ_{π∈S_l} M^{−|π|} P_π Tr(P_π^-1 X).

Pair each unbarred Gaussian entry in replica a with barred entry in replica π'(a). This forces corresponding Kraus labels equal, leaving M^{c(π')} choices (one per cycle), and input/output indices matched by permutation. Coefficient (KM)^−l. Under permutation convention output matrix P_{π'^-1}, input contraction Tr(P_{π'}X); relabel π=π'^-1. Sum all Gaussian pairings. In particular

  mathcal T_l(P_σ)=Σ_π M^{−|π|}K^{−d(π,σ)}P_π,

since Tr(P_π^-1 P_σ)=K^{c(π^-1σ)}. Replica map Hilbert–Schmidt self-adjoint (positive scalar times matrix-space rank-one forms |P_π><P_π|); also trace self-dual by square Gaussian G↔G† invariance.

For arbitrary boundary permutations γ_B,γ_R ∈S_l, independence across q layers, move expected replica maps onto system moment observable, then Bell identity <Ω^⊗l|X⊗Y|Ω^⊗l>=K^-l Tr(X^T Y), P_π^T=P_π^-1:

  E Tr[ Z^{⊗l}(P_{γ_B}⊗P_{γ_R}) ]
    = Σ_{π_1,...,π_q∈S_l} M^{−Σ_{j=1}^q |π_j|}
                         K^{−Σ_{j=1}^{q+1} d(π_j,π_{j−1})},

with π_0=γ_B, π_{q+1}=γ_R. This captures dependent Kraus products exactly.

At M^q=K² multiply by K^{|γ_B|+|γ_R|}; each diagram contributes K^(-E) with

  E = Σ_{j=1}^{q+1} d(π_j,π_{j−1}) + (2/q)Σ_{j=1}^q |π_j| −|γ_B|−|γ_R|.

E≥0: let m_0=min_j|π_j| attained at π_*. Path length≥d(γ_B,π_*)+d(π_*,γ_R)≥|γ_B|+|γ_R|−2m_0; (2/q)Σ|π_j|≥2m_0. Equality requires all intermediate lengths=m_0. Then endpoint distances lower by |γ_B|−m_0, |γ_R|−m_0 plus internal path distances. E=0 forces internal path zero, so all π_j equal π geodesic from id to both boundaries. Conversely such π gives equality.

## 3. Marchenko–Pastur critical ordinary spectrum
W=K² Z, empirical spectral probability μ_K on K² eigenvalues. For fixed p≥1, normalized moment K^-2 Tr W^p uses l=p and γ_B=γ_R=p-cycle γ; prefactor K^{2p−2}=K^{|γ_B|+|γ_R|}. Dominant E=0 diagrams constant π on shortest transposition geodesic id→γ. Classical noncrossing-partition correspondence counts C_p=(p+1)^−1 binom(2p,p) Catalan permutations (standard random-matrix fact). Others vanish, finite p,q. Thus E normalized p-moment→C_p.

Second moment uses l=2p and both boundaries γ' as disjoint two p-cycles, prefactor K^{4p−4}=K^{2|γ'|}. Geodesic π to γ' must preserve two target cycles separately: minimal path identity→γ' never splits cycles, cannot merge elements ending in different cycles. Independent geodesic counts C_p² give variance→0. Hence all moments converge in probability to Catalan, moments of Marchenko–Pastur(1) probability μ_MP with density (1/(2π)) sqrt((4−x)/x) on (0,4), no atom. Determinate by compact support. Every subsequence admits subsubsequence a.s. convergence of all moments (diagonal selection); tightness via first moment, method-of-moments weak convergence, bounded second moment gives uniform integrability of |x−1|. Therefore

    ||Z−I/K²||_1 = ∫|x−1| dμ_K(x) → ∫|x−1| dμ_MP(x)=2 c_* in probability.

Compute half integral since mean1: ∫_0^1(1−x)dμ_MP. Substitute x=4 sin²θ, θ∈[0,π/6], dμ=(4/π)cos²θ dθ. Integrand (2/π)(cos2θ+cos4θ)dθ, integral (2/π)[sin2θ/2+sin4θ/4]_0^π/6=3√3/(4π). This is Bell-probe lower only; full diamond now follows from operator partial-trace concentration.

## 4. Operator-norm convergence of normalized partial trace powers
For fixed integer p≥1, T_p=(1/K)Tr_B W^p, Hermitian PSD on R, μ_p(K)=E (1/K)Tr T_p. Input unitary invariance of Gaussian composition (right multiply all first-layer Kraus by common unitary) makes distribution of T_p invariant by reference conjugation, so ET_p=μ_p(K)I. Opposite partial trace similar by output-side invariance. We prove ||T_p−C_p I||∞→0 in probability by isolated-block cancellation, without growing moment degree.

### 4.1 Mixed-boundary moments
For integer r≥1, label l=pr replicas as r consecutive p-blocks. Then

  (1/K) Tr_R(T_p^r)=K^{2pr−r−1} Tr[Z^{⊗pr}(P_{γ_B}⊗P_{γ_R})],

where γ_B=product of p-cycles inside each block, γ_R=full concatenated pr-cycle. Index contraction: multiplication W^p closes B indices within block by Tr_B; reference indices stay open across block boundaries, then trace of product joins into single full cycle. Prefactor K^{2pr} from W, K^-r from r partial traces, K^-1 normalized trace, equals K^{|γ_B|+|γ_R|}. For swapped partial trace, swap boundaries.

γ_B lies on geodesic id→γ_R (join r cycles in r−1 transpositions=length difference). Therefore dominant E=0 diagrams constant π geodesic to γ_B, automatically geodesic to γ_R, count C_p^r. In particular μ_p→C_p. For operator norm need faster *centered* moment bounds.

### 4.2 Exact isolated-block cancellation
An original p-label block is isolated in a diagram if every intermediate permutation π_j preserves its elements as set (never mixes this block with any other). Expand centered normalized trace moment (r even):

   E(1/K)Tr(T_p−μ_p I)^r
     = Σ_{S⊂[r]} (−1)^{r−|S|} μ_p^{r−|S|} E(1/K)Tr(T_p^{|S|}).

Identify each term's active blocks S with inherited positions; its γ_R concatenates those blocks in same order, skipping absent labels. For each absent block multiply its independent μ_p single-block Wick sum. Embed into full r-block diagrams where all absent blocks isolated. Their weights factor exactly, not just leading asymptotic: M length exponents and K path internal/start distances add on disjoint preserved sets. For final boundary, removing isolated block b from concatenated γ_R leaves rest concatenated cycle γ_rest and block p-cycle γ_b. Original γ_R obtained from their disjoint product by one joining transposition on a point of block b and point of rest. Since π_q preserves b, conjugation of transposition by π_q still joins cycles from b and rest in π_q^-1(γ_rest γ_b); multiplication increases length by exactly1. Hence final distance splits additively plus1, canceled by +1 in normalized boundary exponent |γ_R|. Iterate all absent blocks; if active set empty, join r isolated blocks by r−1 transpositions, normalized trace identity=1, same factorization. |γ_B| plainly additive across separate blocks.

Conversely diagram can be represented for a given absent set iff each absent block is isolated; restrictions unique. Coefficient of full path equals Σ_{B⊂I_iso}(−1)^|B|, zero unless I_iso empty, then one. Thus centered moment is exactly sum of weights K^(-E) over paths with no isolated block, all nonnegative. Swapped partial trace same proof with joining at start rather than end.

### 4.3 Deficit per nonisolated block
Let D_int=Σ_{j=2}^q d(π_j,π_{j−1}) (0 for q=1). π_* minimum length m_0. Let γ_blk be boundary consisting of r separate p-cycles (either end). Define e_blk(π_*)=|π_*|+d(π_*,γ_blk)−|γ_blk|≥0. Path lower via π_* gives E≥e_blk(π_*) (plus other boundary geodesic defect). Also for q≥2, E≥(2/q) D_int: set u_j=|π_j|−m_0≥0. Endpoint distance lower by length differences yields

  E≥D_int−u_1−u_q+(2/q)Σ_j u_j
    ≥D_int−(1−2/q)(u_1+u_q)
    ≥(2/q)D_int,

since u_1+u_q≤D_int by traversing min on path, length 1-Lipschitz in transposition distance. q=1 internal term zero.

Claim e_blk(π)≥number b of original blocks mixed by π. For permutation ξ, form graph on original blocks connecting blocks meeting same cycle of ξ (each cycle contributes clique); isolated vertices exactly blocks preserved. Let c(ξ) component count. Identity and γ_blk have c=r. Transposition multiplication either merges two cycles or splits one. Merge cannot increase c and decreases it by at most1 (join two cliques); split cannot decrease c and increases by at most1 (one clique replaced by two). At π with b mixed blocks, nontrivial components size≥2, so r−c(π)≥b/2. Shortest path id→π consists solely of merges (length increases by1 each step). Any subsequent shortest π→γ_blk path needs at least r−c(π) splits to restore c=r. Combined path length minus |γ_blk| equals twice its #splits, thus e_blk(π)≥2(r−c(π))≥b.

Start at π_* and traverse shortest routes along intermediate permutations left and right; combined number transpositions D_int. Each transposition can add at most two newly mixed blocks, because a block isolated beforehand cannot mix unless transposition involves its label (left or right multiplication). Thus total blocks mixed by any π_j ≤b(π_*)+2D_int. In noncancelled diagram all r mixed somewhere, giving r≤e_blk+2D_int≤(q+1)E. Hence each remaining E≥r/(q+1). Number paths≤((pr)!)^q finite. For fixed even r>q+1,

    E Tr(T_p−μ_p I)^r ≤ K ((pr)!)^q K^{−r/(q+1)} →0.

For Hermitian centered matrix, ||T_p−μ_p I||∞^r≤Tr(T_p−μ_p I)^r as r even; Markov proves norm→0 in probability. With μ_p→C_p, desired operator convergence. p=0 identity trivial. Same proof for opposite partial trace.

## 5. Continuous and spectral function partial traces
For f(x)=|x−1| on x≥0, show ||(1/K)Tr_B f(W)−(∫f dμ_MP) I||∞→0. Fix L>4, e.g.8. For ε>0 choose polynomial h approximating f within ε on [0,L]. For x>L, |f−h|≤C x^a for fixed degree a≥1. For any integer P>a, spectral order gives

  −[ε I+C L^{a−P} W^P] ≤ f(W)−h(W) ≤ ε I+C L^{a−P} W^P.

Normalize partial trace (positive unital), apply concentration of T_P with ||T_P||∞→C_P≤4^P. For fixed h,L choose P large enough C L^{a−P}4^P arbitrarily small. Polynomial partial trace converges in norm to ∫ h dμ_MP I by linearity, |integrals h−f|≤ε since MP support [0,4]. Combining proves desired operator convergence in probability. Same argument works for any continuous bounded or polynomial-growth function, either partial trace.

Let E=1_{(1,∞)}(W) spectral projection. Sandwich indicator from above/below by bounded continuous piecewise linear functions, differing only within width δ around1. Normalized partial traces on either side converge to respective scalar integrals. Since μ_MP no atom at1, δ→0 squeezes normalized partial trace of E in operator norm to μ_MP((1,∞)) I. Also Tr(E Z)=K^-2 Tr(W 1_{W>1})→∫_{x>1} x dμ_MP(x) by ESD weak convergence/no atom at1 and second-moment uniform integrability.

## 6. Full diamond and min-replacer critical equality
Let Gaussian composition T=T_q...T_1, depolarizer R_τ, Δ=T−R_τ. Unnormalized Choi J(Δ)=K(Z−I/K²)=(W−I)/K Hermitian. General HP diamond bound

    ||Δ||diamond ≤ ||Tr_B |J(Δ)||∞ = (1/K)||Tr_B |W−I|||∞

follows by splitting Hermitian Choi into positive/negative pieces corresponding CP maps Δ_+,Δ_−; for any joint state the trace norm of their difference output is bounded by trace of output under CP sum, ≤||sum†(I)||∞, equal operator norm of output partial trace of |Choi| (transpose irrelevant). Standard state optimization for HP map diamond, or Hermitian dilation, gives bound; no TP assumption. Section5 upper tends2c_*, Bell lower ||Z−I/K²||_1→2c_* section3. Thus Gaussian diamond to tracial tends2c_*.

For min-replacer, use Bell probe and E. For every comparator ω, acceptance on ω_B⊗I_R/K is (1/K)Tr[ω Tr_R E]=μ_MP((1,∞))+o(1) uniformly by opposite-leg operator convergence. Actual Gaussian Z acceptance→∫_{x>1}x dμ_MP, so difference→c_*. To convert to actual Haar TP output, section1 gives Choi trace difference o(1), hence same acceptance up to o uniformly ω. Actual and comparator are normalized states, effect difference lower bounds half trace. Thus min-replacer half diamond ≥c_*−o in probability, upper by tracial comparator. Actual Haar full distance to tracial transfers by diamond closeness. Theorem proved.

Physical subsystem-reset channel allows any logical/reference probe with auxiliary fixed (inverse preunitary). Upper by first reset and append; lower versus any physical comparator after tracing auxiliary (arbitrary resulting logical comparator) by logical Bell test. Thus physical min-replacer/target tracial-logical pure-aux comparators have critical limit c_*.

## Prior-credit hold
Gaussian Wick pairing, permutation geodesic/noncrossing Catalan counts, MP laws standard. Random tensor-network prior e.g. Random Tensor Networks with Non-trivial Links, DOI 10.1007/s00023-023-01358-2, proves MP laws via geodesics for graph regimes; comparison with this chain network needed. Nechita et al. Almost all quantum channels are equidistant, arXiv:1612.00401, uses random Choi and partial traces to study single-channel diamond, direct precedent q=1 and MP integral. Vattathode Prem et al arXiv:2612.22373 gives prior q=2 strict upper; check critical profile prior. Sibling note documents random expander overlap. Candidate distinctive step: exact sequential Gaussian formula and isolated-block-centered cancellation yielding operator-norm partial trace for arbitrary fixed q including M<K, then diamond/min-replacer critical profile. Needs independent audit and deeper historical literature comparison. No historical priority, local-depth, broader nonunital, unrestricted R72 or rating claim. No Lean verification. AI assisted in research and writing.
