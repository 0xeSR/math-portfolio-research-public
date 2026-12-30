# AC(2): global counterexample to the precise Gao–Kyng–Spielman conjecture

**Status:** complete actual source counterexample, newly verified in pinned Lean, pending ordinary mathematical peer review. One distinct source question (the O(log²m), perhaps O(log m), hierarchy in §6). Do not count the two nested proposed rates twice; do not count or claim the separate large-k conjecture in this package. No external submission.

## Actual theorem and graph
For every integer r≥2 use R=(r+1)^4 connected gadgets. Each gadget has one center of degree r+1, r B spokes of weight one, one unique terminal A spoke of weight two; all 3(r+1) noncenters have a tiny complete graph with ε=(r+1)^−3, and successive boosters are linked by positive weight-one edges. The actual edge list is split into two half-weight copies. Every legal factor-two minimum-degree choice while any center remains is forced to an unprocessed center; source SM2.3 processes by increasing aggregate weight, with t=min(actual copies,2), so A is last. Any tie order of B and adaptive eligible center choice is covered by the model. Subsequent selector can be any admissible source choice (in particular the actual stated ordering); graph, pivot and remaining factor energy are defined from the concrete weighted multiedge list.

At each center the A-bottleneck event has conditional probability at least q=4/[r²(r+1)²], by the exact source law. Since Rq≥1, the probability of at least one such event is ≥1−exp(−1). Condition on the complete center phase. For the bad gadget, test vector x_A=1, x_v=2/(r+2), zero elsewhere has original Laplacian energy ≥1 and accumulated pivot energy plus remaining multigraph energy ≤3/r. The source-step total-energy martingale and conditional Markov bound give factor energy ≤6/r with probability≥1/2. The bad center's coordinate vector supplies an exact source anchor quotient≥1, retained monotonically. The original graph is connected by the booster-edge chain. Thus the probability the actual factor fails the scaled spectral comparison with ANY κ<r/6 is at least (1−exp(−1))/2, with input m≤640 r^6 (actual split list≤1280 r^6). The global conjecture therefore fails at both proposed logarithmic rates.

## Kernel verification and scope
Lean 4.29.0-rc4, Mathlib 294b7c26a7cac74c34b43ddace82c85ebff331b1. 20 source modules freshly compile under this pinned environment; final printed endpoint axioms [propext, choice/Classical.choice, Quot.sound] only; no sorry/admit or added axiom. lean/REPLAY.sh recreates a new build directory. The final unconditional theorem AC2Final.AC2_global_polylog_counterexample bounds the exact finite law of the actual factor failing RelativeBound originalEnergy (factorEnergy t) κ. This predicate is existence of a>0 such that aL≼F≼κaL, equivalent to generalized condition number ≤κ on the common positive quotient. The endpoint requires no positivity/spectral interval hypothesis; rank deficiency itself fails the comparison. Standard whitening/Rayleigh characterization and the source connectivity/rank-preservation property identify the same condition number used by GKS. AC2Concrete.AC2_concrete_global_counterexample additionally gives the usual explicit extrema ratio given the standard generalized spectral endpoints; ACRayleigh.condition_from_small_quotient verifies this transfer, and AC2Witness gives a second unconditional witness statement.

- AC2Law: explicit normalized finite laws, conditional expectation, Markov.
- AC2Sampler: actual SM2.3 t=min(copies,2), independent draws, clique and pivot identity, unbiased exact clique quadratic form.
- AC2Event: actual A-last sample energy event and telescoping probability lower.
- AC2Run: adaptive finite tower and progress-indexed conditional trial amplification.
- AC2Global: actual edge grouping, graph partition, source-step moment, validity and factor monotonicity.
- AC2Graph/GraphBridge: concrete connected gadget graph weights, exact star/clique/bridge energies, actual split edge labels and grouping, finite edge count.
- AC2DegreeBridge/OrderingStep: actual capped multiplicities and preservation/forced center for legal factor-two pivot.
- AC2Prefix: actual first phase with dynamic center pick, arbitrary tied B ordering, progress and persistent success, final complete phase.
- AC2Projection: exact projection of phase transitions to sourceStep on actual graph and stored pivots; actual harmonic witness and anchor.
- AC2Order: reachable actual degree state and legal pivot unprocessed-center theorem.
- AC2Endpoint: actual adaptive continuation and conditional Markov global bound.
- AC2Concrete: concrete initial source energy, exact source prefix transition and source theorem with usual spectral extrema transfer.
- AC2Final: unconditional concrete scaled spectral comparison failure theorem.
- AC2Witness: independent unconditional actual energy-witness endpoint.
- AC2Connected: positive-weight connected graph witness (star/clique + chain).
- ACAmplification/ACAsymptotic/ACRayleigh: exact probability constant, eventual polynomial versus polylog rate, generalized spectral quotient transfer.

The source is the 2026 SISC paper §3.3, §3.4, §6 pp.25–26 author manuscript and official supplement SM2.3/SM4. The separate 2023 arXiv preliminary version and prior Kyng–Sachdeva sampling theorem are distinguished. Source/prior audit included; priority remains provisional, not a claim of exhaustive search or peer acceptance.
