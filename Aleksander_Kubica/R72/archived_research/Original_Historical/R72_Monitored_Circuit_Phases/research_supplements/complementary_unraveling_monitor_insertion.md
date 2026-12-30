**Sai Suhas Rangineeni** — Research supplement (December 24, 2026)

**Verification and scope:** Exact matrix/instrument identity with finite-depth Lipschitz corollary. Independently reviewed algebraic scope; no full Lean formalization, homogeneous-p monotonicity or passive lifetime claim.

# Exact complementary-unraveling identity for measurement insertion

Scope: finite-d actual Haar circuit with arbitrary normalized pure reference/system state conditioned on a shared past record. This is a structural comparison, not homogeneous-p monotonicity, and not an exponential passive-memory theorem.

## Single insertion

At a chosen site immediately before a future full independent Haar matching, introduce d-dimensional mediator W in a coherent copying isometry C|j>_A=|j>_A|j>_W in the computational monitoring basis. W is never acted on afterward. Run the entire actual future instrument (gates, masks, projective outcomes), leaving its genuine fine classical record Y and terminal physical system B. This is a valid normalized cq state on RWB,Y; gate and mask reference measures and all Born weights are retained. Measure W only now, so either of two local basis measurements commutes with the entire future instrument.

Computational basis Z on W: its branch Kraus is P_z=|z><z| on A, precisely the extra projective monitor inserted originally. Fourier basis X with |x>=d^(-1/2)sum_j exp(2πixj/d)|j>: its branch Kraus is d^(-1/2)U_x, U_x diagonal unitary. Since X occurs before the future full matching in the equivalent reordered experiment, x is uniform given the past, independently of logical input. For each x, multiply U_x into the first incident future Haar gate on the right. Independent Haar law invariant; this deterministic relabeling of known gate control changes no normalized branch entropy and preserves mask/outcome law. Thus the Fourier-unraveling average conditional reference entropy equals the original no-insertion average (with x retained). This equality needs a full Haar gate after the insertion, or another independent right-invariant gate law absorbing the on-site phase. If no future instrument, Fourier unitary trivially preserves reference entropy; terminal insertion is the usual monotone entropy decrease.

The common premeasurement cq state's marginal RY is identical for either basis measurement by trace preservation on W. Hence exactly
E S(R | no insertion full record) - E S(R | inserted full record)
 = S(R|YX) - S(R|YZ)
 = I(R:Z|Y) - I(R:X|Y),
where the two classical CMI terms are evaluated in their respective computational/Fourier measurement cq states of the same R W Y mediator. No uniform-outcome assumption for Y, no normalized-state Jensen substitute.

The unconditioned R W state immediately after coherent copy is diagonal in W, because tracing the orthogonal copied physical A basis kills off-diagonal blocks. Averaging the future TP instrument preserves it. Thus Fourier X is independent of R with uniform marginal, before Y conditioning. In particular
I(R:X|Y)=I(X:Y|R)-I(X:Y)
         =I(R:Y|X)-I(R:Y).
This is exactly phase-reference information unlocked by the future record, not a nonnegative information gain from the inserted computational record itself. It may dominate I(R:Z|Y), as the audited explicit actual-Haar conditional nonmonotonicity witnesses. Correct monotonic order is refinement of a fixed instrument's classical outcome, not changing its complementary unraveling.

For a pure input R/sys and complete efficient future record, normalized RWB conditional on Y is pure. Under either complete rank-one W measurement, remaining RB is pure; consequently I(R:J|Y)-I(B:J|Y)=S(R|Y)-S(B|Y) for J=Z or X. The same insertion difference is therefore I(B:Z|Y)-I(B:X|Y). This input/output entropy symmetry does not fix its sign. In particular no homogeneous averaging argument follows merely from product Haar gauge invariance or swapping the two physical sides.

## Multiple insertions and finite-depth continuity

Copy any subset M of disjoint sites of a single layer into W_M, then choose computational/Fourier basis independently at each port. Fourier phases on distinct sites multiply into the product of the next full matching Haar gates (both endpoints of a pair may contribute commuting on-site phases), so the same exact identity for changing all M from X to Z holds with joint registers X_M,Z_M. Each CMI lies between zero and |M| log_2 d. Thus absolute change in expected full-record reference entropy from altering a single-layer deterministic monitoring mask only on M is at most |M| log_2 d, for every shared earlier record and arbitrary future mask law independent of those fresh Haar controls. This statement concerns average over future controls/outcomes. At terminal layer same bound by ordinary projective information gain.

For two deterministic mask schedules over T layers, telescope Hamming differences one layer at a time, averaging shared earlier records in each comparison. Bound |Δ E S(R)|≤Hamming(mask1,mask2) log_2 d, assuming independent Haar controls throughout. Coupling homogeneous Bernoulli p and p' masks by shared independent uniforms then gives per-site finite-horizon bound |h_{L,T}(p)-h_{L,T}(p')|≤T |p-p'| log_2 d (also trivially ≤log_2 d). This does not give a uniform-in-T continuity or monotonicity statement.

## Full common coherent instrument representation

More generally insert coherent computational-copy mediators on every site after every gate layer, without yet measuring any mediator. The subsequent physical gates act only on physical wires, so all mediator measurements commute with later physical gates and may be moved to their chronological locations. For any deterministic mask, measure corresponding mediators computationally and every other mediator in Fourier basis. At each chronological Fourier branch the Kraus is d^(-1/2) times known local phase; absorb into next independent Haar pair gates, and ignore terminal output phases (local unitary on B). This recursively yields exactly the actual entropy/record-law experiment under mask-specific relabeled independent Haar controls, retaining independent auxiliary uniform Fourier labels. Gates remain independent Haar after predictable unitary right multiplication; previous computational outcomes and Fourier labels do not alter fresh control law. Thus all mask-pattern entropy experiments admit one common coherent all-copy dilation with different complementary-basis measurements. It is not a common classical refinement, and discarding controls or hidden mediators invalidates a naive comparison.

The unresolved task is to bound the future conditional phase CMI in the actual global ensemble strongly enough to infer homogeneous-p ordering or phase-wide persistence. Local entropy density alone does not provide that bound. This note gives exact reformulation only.


## AI disclosure
This research and manuscript were developed with AI assistance. Independent mathematical review does not constitute external peer review or complete machine formalization.

