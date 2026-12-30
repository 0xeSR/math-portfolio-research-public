**Sai Suhas Rangineeni** — Research supplement (December 24, 2026)

**Verification and scope:** Sections 1–5 independently mathematically audited PASS. Exact arbitrary-horizon spatial-seam coarse-reference entropy lower, conditional information and multi-seam dual-total-correlation reduction, auxiliary Weyl key noise criterion. The necessary winding synergy bound is still unproved; no mean plateau, passive exponential lifetime, or complete Lean formalization claim.

# Exact spatial-seam conditional-information and reference-induced winding synergy reduction

Ordinary finite-d iid Haar brickwork, even periodic ring L, full efficient Born record from π, thermodynamic-first h∞>0. This reduction holds arbitrary finite T, including exponential, with no spectral or late-time local approximation assumption. It does NOT prove required seam bound or plateau.

## 1. Infinite future reference interval lower entropy

On infinite line start product Bell pairs between each physical input site and its own untouched reference. For even contiguous reference interval I of ℓ sites, let ρ_{R_I}^{(t)} be its normalized conditional state given entire infinite-line fine record through fixed t layers. Define as matrix martingale over finite cylinder subsets, or via exact persistent-separator factorization at fixed t. Need E S(ρ_{R_I}^{(t)})≥ℓ h_t, with h_t=lim_{L'→∞}H_{L',t}/L' ordinary periodic thermodynamic mean.

Proof without relying on approximate time reversal: on finite even ring L' multiple of ℓ, full conditional pure Choi branch's global reference entropy equals physical entropy H in mean. Partition R into ℓ-site intervals aligned with a fixed first-matching parity, use entropy subadditivity and translation by two-site invariance of law:
H_{L',t}≤(L'/ℓ) E S((ρ_R^{(t)})_I).
For fixed t, local reference marginal distribution converges to infinite-line conditional marginal. Exact justification from audited persistent-separator law: candidate bonds inactive first matching, both endpoints monitored after every t layer, independent probability p^{2t}>0. With probability tending one there are such cuts on both sides of a given fixed I within a growing finite radius M. First layer has no gate crossing cut, initial reference assignment local product EPR. Subsequent crossing gates act on known pure endpoints, both measured after crossing, so branch scalar times product; full normalized Choi state factors between cuts (including original references), and segment normalized state depends only on internal finite labels and recorded crossing reset outcomes, not exterior controls. Fresh crossing Haar average gives uniform independent local outcomes as in renewal proof. Thus on bounding-cut event local normalized reference marginal constructed from same finite spatial record data in torus and infinite line; finite cylinder law identical once no wrap (averaging omitted vertices replacement). Bounding event complement probability→0 uniformly large L'. Entropy of reference marginal bounded by ℓ log₂d, so expectation convergence. Consequently E Sρ_{R_I}^{(t)}≥ℓ h_t≥ℓ h∞. Alignment parity harmless by one-site translation and even block tiling.

The increasing future-record conditional local reference matrix is a bounded martingale (later efficient physical instrument average TP, reference unchanged). Matrix martingale convergence a.s./L1 for fixed finite I gives ρ_{R_I}^{(∞)} conditional on entire future record, and expectation entropy ≥ℓ h∞ by bounded continuity. For ANY finite/coarser collection of future record labels, conditional reference state is its conditional mean, so entropy concavity gives expected entropy ≥ℓ h∞. This is exact for fixed ℓ, any record horizon; no exchanging growing ℓ with martingale limit. One may choose different finite ℓ=L in each ring comparison, as inequality established for all finite ℓ.

## 2. Exact finite-ring seam omission comparison at arbitrary T

Fix a spatial cyclic bond between sites L and1; let seam record Y_s consist of every full vertex label for gates crossing this bond in actual alternating matching (controls, both monitor masks/outcomes) through any finite T. Keep every other vertex label B. Averaging omitted full seam vertices equals exact pair trace-and-replace by product π on their two endpoints, independent arbitrary entangled reference/spectator, since fresh Haar and averaged monitoring unital. 

Embed ring sites 1,...,L as contiguous interval on infinite line, with initial reference R_I. Retain only full future labels of gates supported wholly inside interval through T. Average all outside and both boundary-crossing gates. On layers where ring seam active, line has two boundary-crossing gates (left site1 with outside0, right siteL with outsideL+1), each averaged replacement; after tracing outside, they independently trace/reset sites1,L. Ring omitted crossing gate resets both jointly to product π, same channel including all reference correlations. On other layers internal matching gates identical, no boundary crossings. Initial interior reference Bell product same. Thus exact joint cq law of kept labels and all L ring references conditioned seam omitted equals infinite-line reference interval with only these finite inside-strip labels (any T, no causal cone restriction). By §1,
S(R_ring|B)≥L h∞.
Fine actual entropy H_{L,T}=S(R_ring|B,Y_s) (conditional pure Choi branch). Therefore exact lower
H_{L,T} ≥ L h∞ − I(R_ring:Y_s|B).
A uniform o(L) bound on this CONDITIONAL entire-seam information through T≤exp(αL) would prove full-rate mean plateau by previous audited plateau criterion (take any sublinear t→∞, H_{L,t}/L→h∞). Conversely any deficit L h∞−H_{L,T}>0 forces at least that much conditional seam information at every spatial seam. The bound uses all reference uncertainty, not physical conditional output entropy after omission (which may include unobserved environment). No actual control alteration or active decoding in conclusion.

## 3. Multiple seams and reference-induced dual total correlation

Choose M distinct spatial seams (e.g. separated k sites, M≈L/k; each crossing vertex belongs to unique bond), record groups Y_1,...,Y_M disjoint, bulk Z all remaining labels. For every j, conditioning Z and all Y_i except Y_j is exactly one-seam omission from §2; hence, writing δ_def=L h∞−H_{L,T},
δ_def ≤ I(R:Y_j | Z,Y_{−j}).
This holds even if δ_def negative, and if positive all M conditional informations must be extensive.

Define conditional dual total correlation by sum of conditional mutual informations (no differential entropy subtraction):
DTC(Y|Q)=Σ_{j=1}^{M−1} I(Y_j:Y_{>j}|Q,Y_{<j}),
where Q may include quantum R and classical Z. Exact chain rule gives
Σ_j I(R:Y_j|Z,Y_{−j}) = I(R:Y_{1:M}|Z)
 + DTC(Y|R Z)−DTC(Y|Z).
Proof expand I(Y_j:R,Y_{>j}|Z,Y_{<j}) in two orders, then sum chronological I(R:Y_j|Z,Y_{<j})=I(R:Y_all|Z). Finite T,L and CP likelihood upper bounds ensure all classical relative entropy terms finite; adding finite quantum R changes conditional MI by at most 2 log dimR, so direct-integral cq chain rule valid. Alternatively define DTC difference as sum of these finite reference MI differences directly, avoiding any individual continuous classical entropy. Since I(R:Y_all|Z)≤log dimR=L log₂d (classical record conditional Holevo),
h∞−H_{L,T}/L ≤ (log₂d)/M + [DTC(Y|R Z)−DTC(Y|Z)]/(M L).
Thus sufficient mean plateau condition: M=M_L→∞ seams and reference-induced dual total correlation difference o(M L), uniformly T≤exp(αL) (upper positive part suffices). If M~L/k fixed k, need subquadratic reference-induced winding synergy, not small absolute classical DTC (which can grow with T). This is an exact multi-seam mixing target. Generic classical XOR secret sharing can make each missing label unlock same entire reference and DTC difference Θ(M L); unconditional finite-dependence does not rule it out. Actual Haar-specific noise/scrambling control of this difference is missing.

## 4. Optional auxiliary independent Weyl keys, same exact seam lower

Each fresh Haar pair U can be represented U=U'W with U' independent Haar and W independent uniform product generalized Weyl on the two sites. Augment full record with U',W instead of U. Since U=U'W Haar and W independent of U, and physical branch/mask/outcome probabilities depend only on U, this augmentation adds no information about reference beyond original complete record; H_{L,T} unchanged. Conditional on all original U/masks/outcomes, auxiliary W independent. 

Now on each crossing vertex of chosen seam, omit only W, keep U', mask and measured outcomes. Uniform Weyl twirl before U' sends arbitrary input to product π; outcome map conditioned mask and uniform computational outcome, relative uniform-outcome reference, becomes exact trace-and-prepare of postmonitor product state (π on unmonitored sites, recorded pure basis vector on measured), trace1. U' irrelevant to resulting state, outcome uniform independent incoming state, mask retains prior. This again cuts seam, with boundary reset outcomes recorded. On infinite line omit W on two separate boundary-crossing gates, retain U',mask/outcome of interior endpoint, ignore outside labels including exterior outcome. Their effective conditional maps on interior endpoints exactly same product resets, independent labels. Ring's combined U' label on crossing pair (vs two independent line U' labels) is independent of state/other retained records once key averaged; can discard/append independent label harmless to entropy. Thus same finite-strip conditional reference comparison yields S(R|all except seam keys)≥L h∞. Multi-seam DTC criterion applies to just key groups W_j, all other controls/masks/outcomes Z retained. Key dimension per vertex finite d^4, though whole seam length T huge. Supports/events exact.

For arbitrary subset of omitted key groups, each omitted seam produces exact spatial cut at all times; if two or more missing, normalized coarse reference and retained key record conditioned remaining fixed bulk labels factor over disconnected spatial segments (retained seam keys only couple adjacent segments they join), since initial local EPR and cut resets product/known. This yields a conditional spatial finite-dependence structure for seam key groups under bulk labels after appropriate marginalization. Full cycle winding synergy may still be nonlocal; cannot infer conditional independence given all other keys.

## 5. Key-noise stability sufficient criterion, Fourier numerator issue

Fix bulk Z in augmented formulation (actual conditional record density); seam key groups W_1,...,W_M have independent uniform product *reference* ν_W before likelihood weighting, not independent under actual conditional law. Write M_Z(W)=q(W|Z) ρ_{R|Z,W} positive matrix density relative ν_W, mean ρ_Z. Let key-noise T_θ independently keep each whole key group with probability θ, otherwise replace by independent uniform key labels. This is a genuine classical channel on actual observed keys; resulting cq density is T_θ M_Z with respect same ν_W. If reveal replacement indicator set, replaced values independent and no info, hence nonempty replaced set equivalent to omitting at least one seam. By §4, averaging Z and kept keys, conditional reference entropy in that case≥L h∞. Hiding indicators only increases conditional entropy. Therefore
S(R|Z,W_noisy) ≥ (1−θ^M)L h∞.
If some θ=θ_L→1 with (1−θ)M→∞ makes actual vs noisy joint cq state trace distance o(1), then reference finite-dimension entropy continuity gives H_{L,T}≥Lh∞−o(L). More generally need only conditional reference-information loss under this key noise o(L); full joint trace distance is stronger and likely false due local classical likelihood sensitivity.

Fourier/ANOVA under reference ν_W: decompose M_Z=Σ_{A⊂[M]} M_{Z,A}, orthogonal in L² over independent key groups, projection E_j averages key j. T_θ multiplies component by θ^{|A|}. With prior sandwiched HS,
E_Z ∫||M_Z−T_θ M_Z||₁ dν_W
 ≤ sqrt(Σ_A (1−θ^{|A|})² E_Z ∫||ρ_Z^(-1/4) M_{Z,A} ρ_Z^(-1/4)||₂² dν_W)
by Schatten 4,2,4 (Trρ_Z=1) and orthogonality; support inclusion. This is exact but classical density q may itself have huge high-degree norm over many long seams, so cannot assume small. Need subtract scalar likelihood baseline or use q-weighted conditional posterior resampling (Glauber-style averaging) and control only reference-induced synergy. Weyl conjugation diagonal on local Pauli operators gives Fourier character labels at each gate in tensor contraction, so high-degree across seam groups corresponds to nontrivial Pauli modes on many crossing columns. A genuine quantum winding-numerator bound could exploit this; actual Haar integration before normalizing yields positive swap transfer but conditioned likelihood denominators and high-order reference correlations unresolved. Separate quenched thick-region pressure theorem controls denominator cost locally. No current proof of needed noise/reference stability.

Independent mathematical audit passed. This is an exact reduction of full-rate late plateau to conditional seam information, multi-seam reference-induced synergy, or suitable key-noise stability; not proof that actual h∞ supplies any of these uniform estimates.


## AI disclosure
This research and manuscript were developed with AI assistance. Independent mathematical review does not constitute external peer review or complete machine formalization.

