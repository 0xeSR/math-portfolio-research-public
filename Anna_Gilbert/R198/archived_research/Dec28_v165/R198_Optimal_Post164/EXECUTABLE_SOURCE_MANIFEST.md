# R198 executable raw-bag-to-optimal repair complete fresh generic source chain (Dec28 04:28 UTC)
Base compiled ancestor folder Recovery_Portfolio_Dec27/R198_Interval_Count_Post149. SHA256 manifest and exact existing source bytes:
d235be3ac0d1fc45331184241a2bdad135df853d0655bd4d8daa55b032e84dc9  Recovery_Portfolio_Dec27/R198_Interval_Count_Post149/SHA256SUMS.txt
a78a90d71442cad90a5a98f26a2e401c4a2d1a386d0e9ad9234ea723144b3e4c  Recovery_Portfolio_Dec27/R198_Interval_Count_Post149/GilbertIntervalCharge.lean
f95f0e654b5237b6fcb2286bee4d90eff7ec8c89f49b32569f7296a8e352c704  Recovery_Portfolio_Dec27/R198_Interval_Count_Post149/GilbertIntervalConnection.lean
927d6558d902d0bd5932c8b3bdbdb3b52e4d4612f430dec3ade5f25868d2041f  Recovery_Portfolio_Dec27/R198_Interval_Count_Post149/GilbertQ3.lean
9290ab50a142dce4556f23fe6ecf31a5e5a9cfee8c44864519c4ba650362044b  Recovery_Portfolio_Dec27/R198_Interval_Count_Post149/GilbertQ7Fit.lean
342045623841f08390858b73928a5605c9537d2b395d04a42b927a5b554c343f  Recovery_Portfolio_Dec27/R198_Interval_Count_Post149/GilbertQ7Graph.lean

New 15 modules in topological order, exact UTF-8 source with final LF:
75a790c32c4a47fddc466144a26f8bf631f320843239c9ca98d40963d5fb8985  GilbertWidthCompletion.lean  ← /agent_notes/R198_GilbertWidthCompletion_src.md
70d62d757fa86f6a3f1a390171695c94f61d436378fb77b60ddfee82c56d1c7a  GilbertMetricGlue.lean  ← /agent_notes/R198_GilbertMetricGlue_src.md
c8a0168a00a2a10bd5b0babbbb9221ee6052ceeee1e0788f931f8defe645957f  GilbertPlanMetric.lean  ← /agent_notes/R198_GilbertPlanMetric_src.md
b589a96f9c7a2c457da4525d77b79cb7a89fd0b541807480422a91aaf1912314  GilbertBagElimination.lean  ← /agent_notes/R198_GilbertBagElimination_src.md
5c64917a2e1fc9f43460975e9999bc4f0abd5dd6b0064972298e75130f3b2b88  GilbertWalkMetric.lean  ← /agent_notes/R198_GilbertWalkMetric_src.md
bd417eb0ef1a4702b114c27f544f07de1d92379d24732968790474d4473882e0  GilbertWidthGraphRepair.lean  ← /agent_notes/R198_GilbertWidthGraphRepair_src.md
4a2635088bae4c8805d0f3d4b85dd12de57de2afe13b2945799d4834a2abe6f9  GilbertIntegerRepair.lean  ← /agent_notes/R198_GilbertIntegerRepair_src.md
5a2f9cf11156706bda74fe0661a393de860a447a006b169a4e519b01bec9dc5c  GilbertOptimalRepair.lean  ← /agent_notes/R198_GilbertOptimalRepair_src.md
07466cc26d02068299a16cdd3d34f8de6d241a66bf46bb8f1b2d83e85b2988df  GilbertDPBacktrack.lean  ← /agent_notes/R198_GilbertDPBacktrack_src.md
f5dcbc7773fa2048a9a89958abafae1d84c8d34f6dbb04620ab4896457a74dca  GilbertTraceGraph.lean  ← /agent_notes/R198_GilbertTraceGraph_src.md
3bf3cf988d6c3e850e76ed2960621058e31f514866625e29cb1424a73c2f85c2  GilbertReturnedRepair.lean  ← /agent_notes/R198_GilbertReturnedRepair_src.md
56bf7e15478132f000d2d21d6d5cb4a7e9f1dbbe6e82c5e2e04769a9cd4d5b7e  GilbertTreeCompiler.lean  ← /agent_notes/R198_GilbertTreeCompiler_src.md
46a86d5bf31d199871a69a8d73026a0056ff950a6946551a198cb003104301f3  GilbertBagCompiler.lean  ← /agent_notes/R198_GilbertBagCompiler_src.md
2a508c9ad8e28fa8bee7aaa29111085f3eb1746e5ee7876c96f452146c010588  GilbertTreeToPlan.lean  ← /agent_notes/R198_GilbertTreeToPlan_src.md
55a73cbc7700357460f32904282f228eae048d31864b07375d4f631339e7cbc6  GilbertExecutableRepair.lean  ← /agent_notes/R198_GilbertExecutableRepair_src.md
Worker combined strict Lean4.33 exit0 for initial full 11-module chain (23 named principal reports all standard axioms); new TreeCompiler, BagCompiler, TreeToPlan independently strict PASS with exact dependency subsets, and final `GilbertExecutableRepair.executable_repair_correct` combined strict PASS against all actually necessary imported declaration sources (redundant superseded theorem proofs pruned only in stdin replay to fit shell argument limits, not source artifacts). Final principal axiom report [propext, Classical.choice, Quot.sound]; root separate full source/kernel closure pending. 
Actual executable `repairBags L adj w io` consumes raw parent-before-child width≤2 bag list, adjacency Bool, positive integer weights, mode. It constructs actual SP tree via fresh vertex introduction and edge sprouting, compiles Plan/E from tree, runs interval DP and first feasible budget, backtracks natural split witness, returns actual original unordered edge list and clamped integer values plus exact minimum edit count. Verified all graph walk inequalities (positive lengths bounded max input; exact unit costs; unrestricted/increase-only), optimal against arbitrary ordered-field positive repairs, disconnected/redundant bag cases, literal table record bound. No external graph, metric, integer or compiler premise besides actual valid ordered bags, graph symmetry/coverage, input positive weights. `ResultCorrect` literal theorem. Original named pinned Mathlib replay and fresh complete metered machine/bit-complexity analysis remain separate; no claim of fully machine-polynomial runtime by new chain alone. Owner original metered receipt exists separately.
Executed strict #eval actual raw solver (all five succeeded):
- triangle weights 1,1,6, unrestricted: some (1, [(0,1),(0,2),(2,1)], [5,6,1])
- same increase-only: same output
- same graph plus disconnected isolated vertices 3,4: same output
- two isolated vertices 0,5: some (0, [], [])
- triangle heavy edge 2^100, inc: some (1, [(0,1),(0,2),(2,1)], [1267650600228229401496703205375,1267650600228229401496703205376,1]).
