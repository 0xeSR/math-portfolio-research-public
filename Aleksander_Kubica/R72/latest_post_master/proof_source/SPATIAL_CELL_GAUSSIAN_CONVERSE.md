# Spatially isolated Gram cells: canonical Gaussian converse through beta=3/2

Independent post-master R72 candidate, 28 Dec 2026. Same stationary independent exact unitary 2-design periodic one-dimensional full brickwork and arbitrary homogeneous local CPTP N_n on fixed local d as the prior root-audited canonical Gram Gaussian forgetting profiles. It extends ONLY the sharp critical converse, not achievability, to fixed beta>=3/2 and a logarithmic neighborhood. The audited matching upper remains n²p=o((log n)²). This new argument is not a new full cutoff or historical priority claim.

## 1. Exact statement and inherited inputs

Let p=1-lambda_max(J_N) be normalized Choi impurity, a=ln(1/p)=Theta(ln n), M=nt, q=d^(2n), D=d^n, mu=Mp, w=sqrt(n a). The local dominant Kraus unitary carrier can be absorbed into the next gates, preserving exact design moments. The normalized jump weights r_b (sum1) and projected orthonormal traceless synthetic modes Bhat_b are defined as in the prior canonical Gram note, without a minimum relative weight. Define kappa_n by the prior thermodynamic/time-limit weighted onefault ideal Gram defect plus H(r_n). Suppose

    n^(3/2) p = o(a^(9/2)),
    M[H(J_N)-p kappa_n]=ln q+z w+o(w), z fixed.

Then in probability over the circuit realization, uniformly all comparison states sigma,

    liminf 1/2 ||Phi_t - R_sigma||_diamond >= PhiNormal(-z/sqrt(2 ln d)).

This is a lower bound in probability, i.e. probability of violating the right hand side minus any fixed epsilon tends to zero. No matching upper below the previously established range.

Use the following already rooted written proofs, not unproved extra assumptions:

- R72_Finite_Arbitrary_Interleaving_Dec28/R72_GENERAL_CPTP_QUENCHED_COUNT_GAUSSIAN_LOWER_DEC28.md sections 1–2: physical raw-count annealed exact Bin(M,p), quenched CDF variance O(Mp²); global matched actual/synthetic Stinespring normalized HS discrepancy O(Mp²) in expectation, invariant under arbitrary SAME gate-dependent Kraus-index unitary, and event-mass transfer O(sqrt(Mp²)). Polar carrier absorption and final harmless output unitary as there. These proofs require independent full matching first/second design and Mp²=o1; they do not require sparse temporal blocks.
- Master_Deadline_Dec28/post_deadline_results/R72_Gaussian_Critical_Profile/R72_GENERAL_CPTP_GRAM_FULL_SMALL_LOG_COEFFICIENT_DEC28.md sections 1–2: uniform weighted ideal Gram rate, m^-1 ETr G ln G=kappa_n-H(r)+O(1/L+L/n) for all even L=o(n), and ETr G ln²G=O(m); exponential expected absolute overlap in time gap g plus (q-1)^-1/2, zero outside spatial cone. Binary block dephasing entropy increase ≤2||cross||_1 for normalized Gram.
- Prior output baseline: actual Phi_t(tau) close tau in probability by uniform HS twirl and Mp²=o1; see same quenched-count note final section.

Here H(J_N)=h(p)+p H(r) exactly from its Choi spectral probabilities. kappa_n-H(r) bounded uniformly d, hence tuning implies mu~2n ln d/a. In particular Mp²=mu p=o1.

## 2. Slab and cell scales, and spatial pinching rate

Let f=f_n→∞ slowly with n^(3/2)p f² /a^(9/2)→0 and f≤a, and L even nearest sqrt(n) f/a^(3/2). Thus L→∞, L=o(n), mu/L=o(w), mu L/n=o(w). Partition all t rows into deterministic consecutive slabs of length ell between L and 2L (integer, even except at most one odd if t odd). This is possible since t≫L. For an odd slab use the even-length Gram rate with one row added or removed: one row entropy defect uniformly bounded and cross expected entry sum O(n), so same O(1/L+L/n) estimate; parity phase switched by spatial translation. Alternatively an odd final slab of one row may be retained with its raw unrotated group weights and O(np) expected count, O(npa)=o(w) information. No residual noisy slab is replaced by the identity.

In each slab partition the spatial ring into consecutive intervals of length between L and 2L (even endpoints may be chosen; n even). Each spacetime cell C comprises one such interval W_C and all ell rows of its slab. m_C=ell |W_C| is Theta(L²). There are O(n/L) cells in a slab. Define G_C as the principal submatrix of full slab weighted ideal onefault Gram, indexed by the slots in C and all synthetic modes weighted sqrt(r_b). Tr G_C=m_C.

We need the aggregate spatial cell Gram defect to differ from the full slab by only O(1/L), not O(ell/L). For multipinching to every cell, sequentially peel off one coordinate block at a time; apply the prior binary inequality to the remaining direct-sum suffix normalized by its own trace and multiply back by trace fraction. Thus normalized entropy gain ≤(2/m_total) sum over distinct cell pairs of ||G_CC'||_1 (triangle for rectangular concatenation, then count each pair once). Bound nuclear norm by sum absolute entries. For time gap g≥1, a nonzero entry across spatial intervals requires anchors within g of a spatial boundary and target within g of anchor. For each temporal row pair, at most C (n/L) g² spatial ordered pairs (count across any boundary; overcount harmless). There are ≤2 ell row pairs for each g, bounded mode factor from sum sqrt(r_b r_c). Expected abs entry ≤C e^-c g+(q-1)^-1/2 by inherited time transfer. Same-time different sites are orthogonal. Sum all g≤ell gives expected cross nuclear sum

    ≤ C (n/L) ell [sum_g g² e^-c g+ell³/sqrt(q-1)]
    = O(n ell/L).

Hence pinching to cells and temporal Gram rate give

    (1/(n ell)) sum_C ETr G_C ln G_C
       = kappa_n-H(r)+O(1/L+L/n).                         (1)

Each cell log² moment obeys ETr G_C ln²G_C=O(m_C), uniformly: x ln²x≤C(1+x²), finite mode count times m_C, and its squared HS Gram sum is bounded by the inherited absolute/squared overlap estimate per anchor. Also ETr G_C |ln G_C|=O(m_C) by weighted Cauchy. No minimum r_b or eigenvalue floor.

## 3. Controlled Kraus rotation of isolated singleton cells

For each full slab retain exact synthetic raw Kraus labels: at every location noevent I with amplitude sqrt(1-p), or jump Bhat_b with amplitude sqrt(p r_b). Actual matched family is rotated identically below. Ignore types and partition scalar binary raw location patterns into vectors of cell counts. In each such count pattern call a cell GOOD iff it has exactly one fault and every other cell at cyclic cell-index distance at most 8 is empty. Nonempty cells not good are BAD. Good membership is a function ONLY of cell counts, not exact positions or gates.

For each good cell rotate its entire onefault sector (location and type) by a unitary diagonalizing G_C. For all bad cells retain raw labels. Do this simultaneously, controlled on the complete cell count vector in the slab. This is an exact unitary on the full Kraus label Hilbert space (direct sum over orthogonal count sectors of a tensor product of local unitaries), applied identically to actual and synthetic families. Choose measurable spectral bases with fixed tie convention. Every rotated block Kraus operator is still right-multiplied by the slab first ideal row, because no raw fault precedes this row. G_C and its rotation are independent of first row; raw labels in all other cells are unaffected. No physical noise or ideal gate is deleted.

For a good cell with eigenvalue gamma_i of G_C, its scalar label weight is

    p(1-p)^(m_C-1) gamma_i.

Noevent and bad cells retain grouped scalar location weights p^k(1-p)^(m_C-k), ignoring types in bad cells. Across all cell count patterns and labels these grouped scalar weights sum1 for every gate draw: within onefault cell sum gamma_i=m_C; bad raw location counts unaltered. The corresponding global grouped product weights across slabs sum1. Zero gamma modes vanish synthetically; their actual total branch mass is o1 in gate probability by the inherited matched discrepancy. For nonzero modes set

    I = K a -(M-K)ln(1-p) - Z,
    Z = sum_good ln gamma_i,

where K is total raw count, exactly preserved by controlled rotations.

## 4. Exact synthetic scalar law after averaging gates

This is the main additional independence argument. Within one slab write all fault operators in the common FINAL ideal frame: the relative operator of a raw history is the time-ordered product of its local jump operators conjugated by the ideal gates subsequent to their respective slots, times a common final ideal unitary on the right. All such conjugated operators attached to a cell are supported in its spatial interval padded by ell≤2L on either side. Their dependence on ideal gates is also contained in that padded spacetime region (possibly one extra boundary edge, safely covered by the 8-cell guard). This is true even when other faults are present, since factoring all ideal gates to the right uses only ideal conjugations, not other jumps. The union of supports of every possible onefault slot in a good cell is disjoint from the union of supports of every actual fault in any other occupied cell. The associated ideal-gate dependence sets are also disjoint, by at least 8 intervening width-L cells versus two padded radii ≤2L each. Distinct good cells have disjoint supports and disjoint gate sets. These conclusions are deterministic for each good count pattern; no circuit-probability argument.

Consequently all good relative operators commute with all other occupied-cell relative operators and factor onto disjoint tensor factors. This equality continues by linearity after rotation in each good cell. For fixed bad raw labels (including their types), fixed good modal labels and gates, the synthetic normalized HS mass of the full slab history is exactly its raw scalar probability factor times

    (product_good gamma_i) times m_bad(g),

where m_bad(g) is normalized HS squared of the product of normalized ideal-conjugated raw jump operators for all bad labels, with no good faults. This last operator can be evaluated in the full D-space, acting trivially on all disjoint good supports. Its gate dependence is disjoint from every good G_C and rotation. For each fixed bad raw history E_g m_bad(g)=1: working forward from I/D, the pre-fault full independent matching row is an exact first design, so averaging that row maps the input to its scalar trace times I/D; each fixed set of normalized local jumps has normalized total HS mass1. Induction over rows preserves expected mass. Equivalently evaluate its final ideal frame, which preserves HS mass pointwise. Although the bad operator can involve many faults, no norm bound or independence across bad sites is required.

For any fixed count pattern, the full gate-averaged synthetic scalar law of good cells is therefore exactly: select each original binary raw location pattern with independent Bernoulli probability p, then keep only its cell counts for determining good cells; for a good cell discard its unique raw location (and type), and draw a modal label with probabilities gamma_i/m_C given that cell's local gates. For bad cells keep raw location group. Here the modal probability distribution is averaged over the IID prescribed local ideal gates, independent across good cells, and independent of the Bernoulli count pattern. More precisely this virtual construction may sample the full ideal gate array with its original product law to compute EVERY cell's G_C, even non-good cells; retain only good modes. On any fixed count pattern, dependence of good G_C sets is disjoint, the bad factor averages exactly1 independently of all these sets. The resulting joint law of the count vector and good modal logs is exactly the annealed synthetic law; no statement about conditional law given all physical gates or bad patterns with actual input.

Across slabs, their corresponding annealed joint count/correction laws are independent EXACTLY. Proof: multiply each synthetic rotated Kraus-branch effect in a slab by bounded scalar function of its counts and good gamma modes. The resulting weighted map has effect U_first† X U_first, X independent first row. Average first matching row makes this a scalar normalized trace times I. Iterating backward over independent slabs factors the averaged multivariate characteristic function; use zero-mode gamma=0 synthetic weight zero. Overall synthetic branch measure (over gates) is normalized since unweighted averaged slab mass1. This argument applies to the controlled rotation because both count pattern and eigenbasis depend only on raw sector and slab gates AFTER first row. It does not assume synthetic channel is TP for each circuit.

## 5. Scalar correction concentration with local dependence

Under the exact virtual annealed scalar law just proved, let Y_C=1_good ln gamma_C with a potential mode chosen from gamma_C/m_C via an independent auxiliary uniform for every cell, independent of Bernoulli counts and ideal gates. E |ln gamma_C| and E ln² gamma_C are bounded uniformly by Section2. Good probability is exact

    P(good C)=m_C p(1-p)^(m_C-1+sum_neighbors m_C')
              =m_C p [1+O(p L²)],

where fixed 16 neighbors and pL²=o1. Thus sum of mean correction within all slabs is, from (1),

    E Z = mu [kappa_n-H(r)]+O(mu/L+mu L/n+mu p L²)
        = mu [kappa_n-H(r)]+o(w).

Indeed mu/L=w O(1/f), mu L/n=o(w), and mu p L²/w=O(n^(3/2)p f²/a^(9/2))→0. For potential Y_C, all elements of randomness used are Bernoulli counts within cell-index distance8, ideal gates in cell's ell-padded interval, and independent uniform. Two such variables in a slab whose cyclic cell-index distance exceeds a fixed absolute number (e.g. 20) are independent under the virtual law. This local finite dependence does not imply all actual conditioned modes independent; virtual law was proved only for annealed scalar function. Bound each second moment by C m_C p; for adjacent cells use covariance Cauchy-Schwarz and 2sqrt(xy)≤x+y. Bounded dependency degree gives Var(sum_C Y_C)≤C n ell p per slab and independent slabs give Var Z≤C mu. Thus for every fixed eta>0 the annealed synthetic bad mass of |Z-mu(kappa_n-H(r))|>eta w is o1. Actual matched event-mass transfer from Section1 implies the same actual annealed bad mass o1; Markov gives actual conditional bad mass o_p(1). The exact quenched raw count CLT applies to actual K because whole rotations preserve all slab raw count sectors. CDF sandwich combines these two facts (no conditional independence needed):

    (I-ln q)/w => N(z,2 ln d) in physical gate probability.

Here actual total probability on zero-weight synthetic labels is o_p(1), already excluded. Every grouped label has same I regardless bad types; raw K distribution exactly gives variance mu(1-p) [ln((1-p)/p)]²/w²→2ln d. This proves actual grouped information Gaussian at the corrected critical center.

## 6. Heavy rank, bad-type multiplicity, minimax complete lower

Let B be number of actual raw faults in non-good occupied cells (predetermined by cell count vector, conserved by rotations). Under the exact actual annealed independent Bernoulli law, a fixed slot's conditional chance, given its fault, that its cell is not good is ≤C p L² by union over all other slots in own and 16 neighboring cells. Thus E B≤C mu p L²=o(w). Choose deterministic b_B=o(w) with E B=o(b_B), b_B→∞. Markov twice gives actual conditional mass B>b_B=o_p(1).

Choose slack b→∞ with b=o(w), b≫b_B ln(d²−1) (or simply b≫b_B). Select grouped labels with I≤ln q−b and B≤b_B and positive scalar weights. Their actual conditional probability tends ΦNormal(-z/sqrt(2ln d)) by Section5. Each group's scalar weight≥e^b/q, all sum1 pointwise, so at most q e^-b grouped labels. Each corresponds to one Kraus vector per good mode and at most (d²−1)^B bad type tuples. Their physical normalized Choi span has rank ≤q exp[-b+b_B ln(d²−1)]=q e^-h with h→∞. Actual mass there at least the selected physical probability. All t rows included; no residual operation cost.

Use actual output tau closeness from Section1. For any comparison sigma, eigentrim above e^(h/2)/D has rank≤D e^-h/2, and physical Choi output marginal mass on it at most e^-h/2+||Phi_t(tau)-tau||1=o_p uniformly sigma. Compress the heavy-span projection onto complementary output eigenspace using its range projector (rank no larger), gentle projection loses o_p mass; comparator sigma⊗tau has remaining eigenvalue cap e^(h/2)/q, making projected comparator mass ≤e^-h/2. This proves half trace-norm lower for normalized Bell probe uniformly sigma, thus complete half diamond lower, including restart and tau. In this argument the heavy span and trimming test may depend on all realized gates and comparison sigma, as allowed for a diamond lower. No fixed-probe upper implication is made.

## 7. Limits and comparisons

This advances the exact canonical Gram critical **converse** from n²p=o(a²) to n^(3/2)p=o(a^(9/2)), i.e. fixed beta≥3/2 plus log factors. The method is spatially separated Kraus-index rotation in isolated cells, rather than requiring at most one fault per full-width time slab. It does not prove achievability: at these rates pair-history covariance between overlapping occupied slab cells can create substantial nontrivial operator correlations. No beta<3/2 fixed claim. The principal next challenge is proving a sparse spatial cluster-history covariance estimate compatible with physical CP light subchannels; the earlier full-width H/E renewal does not apply without modification.

Primary comparison checked in this pass: Mele et al. https://hexagonmath.org/pdf/2612.03973v2 prove fixed-noise O(log n) complete forgetting via relative entropy, not corrected weak-noise Gaussian critical profile; Go et al. https://arxiv.org/abs/2612.34989 concern random circuit sampling under general local noise, not this sharp reference-complete weak-noise converse. Dalzell–Hunter-Jones–Brandão, Random Quantum Circuits Transform Local Noise into Global White Noise (Commun. Math. Phys., 2024), noisy output measurement/fidelity white-noise law, does not provide the present all-replacer critical converse. Historical priority unconfirmed; no final novelty claim.

This is a written candidate pending fresh independent root audit. No new Lean formalization, no master archive edit, no publication.
