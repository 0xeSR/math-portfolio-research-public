**Sai Suhas Rangineeni** — Research supplement (December 24, 2026)

**Verification and scope:** Sections 1–3 independently mathematically audited PASS. Exact all-or-nothing conditional reference information characterization, actual-key heat-bath criterion and winding entropy coefficient. No actual bound on late-time synergy, exponential passive plateau, or complete Lean formalization claimed.

# Asymptotically all-or-nothing winding information and actual-key heat-bath criterion

Ordinary finite-d iid Haar even ring, efficient full records from π, h∞>0. Refines exact seam omission lower (previous audited theorem). No actual winding-synergy upper or passive plateau proof.

## 1. Uniform matching upper for every nonempty missing seam subset

Represent each Haar gate as U=U'W with independent Haar U' and independent uniform product pair Weyl W; physical branch depends on U, augmenting record has no reference info beyond U/outcomes. Choose M=M_L distinct spatial seam bonds, separated into even intervals if desired. Let W_j denote *all* auxiliary keys at crossing gates of seam j through horizon T. Z all other full labels (including U', masks/outcomes on seams, and keys away from chosen seams). Denote f_T(A)=S(R|Z,W_A) for retained subset A⊂[M], expectation over actual cq law. Deterministic A, not adaptive deletion conditioned on record.

Fix sublinear t0=t0(L)→∞ with t0=oL and M→∞ such that M t0=oL (e.g. t0=L^{1/3} rounded, M=L^{1/3} rounded, choose any distinct aligned seams). At horizon t0, omitting s=M−|A| seam key groups costs at most their total classical entropy ≤4(log₂d) s t0: each pair Weyl key has d^4 possibilities and at most t0 crossing gates per seam. Thus f_{t0}(A)≤H_{L,t0}+4(log₂d)s t0. This uses direct conditional Holevo ≤key Shannon entropy, no likelihood approximation. For T≥t0 the kept labels include those up to t0; conditional reference entropy cannot increase by adding classical observations (TP later quantum instrument leaves nonselective reference unchanged), so
f_T(A)≤H_{L,t0}+4(log₂d)M t0=L h∞+oL,
uniform deterministic A and all finite T≥t0, including exponential.

For A proper, at least one whole seam key omitted. Averaging that local Weyl key at every crossing yields exact pair trace-reset product π before retained U'/monitors, so postmonitor states known product pure/π and outcomes uniform independent incoming. Missing seams cut ring into finite contiguous intervals; conditional normalized reference state factors across intervals, since initial local Bell pairs and resets product, other retained gates internal. Each interval's joint instrument equals corresponding infinite-line strip with crossing keys averaged and outside labels ignored. Earlier exact infinite-reference finite-interval lower (valid arbitrary finite/coarser future labels, auxiliary keys are a coarsening of augmented actual line record) gives expected entropy≥length·h∞. Sum intervals, including one-cut whole ring strip, gives f_T(A)≥Lh∞. Boundary U' labels irrelevant independent, recorded reset outcomes retained. Hence
Lh∞≤f_T(A)≤Lh∞+oL   for EVERY A⊊[M], uniformly T≥t0.
Full A has f_T([M])=H_{L,T}. In particular f_T(∅)=Lh∞+oL. Thus
I(R:W_A|Z)=f_T(∅)−f_T(A)=oL uniformly proper A,
whereas I(R:W_all|Z)=L h∞−H_{L,T}+oL. If fine entropy density falls below h∞ by constant δ>0, reference information appears only when ALL M seam groups retained: all proper subsets carry negligible info density, full keys carry δL+oL. This is a precise asymptotic (M,M)-secret-sharing-like winding synergy characterization, not just lower bound on each omission cost. Classical labels each huge in T, so not information-theoretically impossible by itself. Need Haar-specific rarity/high-degree influence control. No claim adaptive A chosen from record obeys same lower (choice label may itself reveal info).

## 2. One actual-condition seam heat-bath, no scalar likelihood penalty

Condition bulk Z=z under actual law. Let q_z(w) be actual conditional key distribution, finite groups for finite T; posterior matrix ρ_z(w), mean ρ_z. Choose uniform independent seam j, then keep W_-j and replace W_j by an independent draw from actual q_z(W_j|W_-j), conditional on W_-j (not uniform reference). Result W' has exactly same actual conditional distribution q_z. Joint cq density after this classical resampling, conditional on j revealed, has posterior E_j^q ρ_z(w')=E[ρ_z(W)|Z=z,W_-j=w'_-j], because new key independent old key/reference given others. Thus entropy given Z,W',j equals average missing-seam entropy ≥Lh∞; hiding independent j can only increase entropy. This needs only ONE random seam resampling, not noise probability with many replaced groups.

On Hilbert space of matrix-valued functions over actual q_z define P_z=(1/M)Σ_j E_j^q, each conditional-expectation projection self-adjoint/orthogonal in L²(q_z). Hidden-j posterior after heat-bath is P_z ρ_z(w), and actual key marginal unchanged. Therefore exact joint cq trace distance (trace norm convention) is E_{Z,W~q}||ρ_Z(W)−P_Zρ_Z(W)||₁. Put B_z(w)=ρ_z^{-1/4}ρ_z(w)ρ_z^{-1/4}, inverse on common prior support. Since multiplication by fixed prior commutes conditional averaging, Schatten 4,2,4 with ||ρ_z^{1/4}||_4²=1, then Cauchy/Jensen gives upper
sqrt[(1/M)Σ_j E_{Z,W~q} ||B_z(w)−E_j^q B_z(w)||₂²].
Hence actual conditional matrix variance Dirichlet energy o(1) implies cq trace stability and by reference-dimension entropy continuity full H_{L,T}≥Lh∞−oL. More generally need heat-bath conditional entropy increase oL, equivalent to plateau up to uniform oL above; no raw scalar density amplification. This is a reformulation, not a bound on actual variance. Arbitrary parity-like reference dependence can have high energy for each group despite low proper-subset information.

## 3. Exact top Boolean entropy coefficient isolates cycle closure

Assume M≥3 equal even spatial blocks (or allow unequal using explicit interval labels). For any proper retained A, factorization gives f_T(A)=sum g_T(I) over connected open intervals I of blocks delimited by missing seams, where g_T(I) is expected local reference entropy conditioning its internal kept labels and boundary reset labels; independent of remote omitted pattern by exact product reset and marginalized exterior. A single missing seam gives one open interval of all M blocks, distinguished by cut bond. Consider top Boolean difference Δ_all f=Σ_{A⊂[M]}(−1)^{M−|A|} f_T(A). In sum over proper A, each component interval of length n<M requires its n−1 interior edges retained and two bounding seams omitted. All M−n−1 exterior edges free, so its alternating contribution cancels unless n=M−1 (then two omissions, sign+). Whole open component requires exactly one missing edge, sign−. Therefore exact
Δ_all f=f_T(full)−Σ_j g_T(open whole cut j)+Σ_j g_T(open interval excluding block j).
For equal even blocks by translation, f_T(full)−M g_T(M)+M g_T(M−1). This isolates winding closure in top entropy interaction, not a generic low-order correlation. Bounding this coefficient or open interval increment sufficiently sharply might give plateau; no such analyticity/decay estimate established. Classical key likelihood pressure alone does not control this quantum conditional entropy coefficient.

## AI disclosure
This research and manuscript were developed with AI assistance. Independent mathematical audit here refers to separately conducted proof review, not external peer review or complete machine formalization.
