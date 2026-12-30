# Lean module index

[Start here](../README.md) · [Build instructions](README.md) · [Printed statements](logs/statements.txt) · [Axiom audit](logs/Audit.txt)

Each of the 165 proof modules appears once, grouped by primary use. Shared modules appear at the end. A source may also support another question indirectly through imports. The linked counts open the module’s build log. Declaration names point to their source lines. The names omit the common `Gilbert.` prefix.

| Primary use | Modules | Named declarations |
|---|---:|---:|
| [Q1](#q1) | 25 | 137 |
| [Q2](#q2) | 32 | 136 |
| [Q3](#q3) | 44 | 232 |
| [Q4](#q4) | 12 | 71 |
| [Q5](#q5) | 12 | 57 |
| [Q6](#q6) | 30 | 134 |
| [Q7](#q7) | 2 | 20 |
| [Q8](#q8) | 1 | 8 |
| [Shared](#shared) | 7 | 45 |
| **Total** | **165** | **840** |

## Q1

[Planar repair with two weights](../questions/Q1.md)

| Source | Proofs | Named declarations |
|---|---:|---|
| [Bivalued](Bivalued.lean) | [12](logs/Bivalued.txt) | [`cover_of_ports`](Bivalued.lean#L31) · [`ports_of_cover`](Bivalued.lean#L98) · [`reduction_value`](Bivalued.lean#L133) · [`reduction_value_strip`](Bivalued.lean#L147) · [`small_gadgets`](Bivalued.lean#L215) · [`gadget_L4`](Bivalued.lean#L217) · [`gadget_L5`](Bivalued.lean#L218) · [`gadget_L3_MR`](Bivalued.lean#L219) · [`gadget_L3_IOMR`](Bivalued.lean#L220) · [`gadget_L2_MR`](Bivalued.lean#L221) · [`UL_R1`](Bivalued.lean#L239) · [`UL_R2`](Bivalued.lean#L248) |
| [ConnectorCount](ConnectorCount.lean) | [6](logs/ConnectorCount.txt) | [`two`](ConnectorCount.lean#L9) · [`second`](ConnectorCount.lean#L14) · [`enough`](ConnectorCount.lean#L25) · [`projected`](ConnectorCount.lean#L32) · [`single_strip`](ConnectorCount.lean#L69) · [`ports`](ConnectorCount.lean#L86) |
| [LightPaths](LightPaths.lean) | [4](logs/LightPaths.txt) | [`light_sum`](LightPaths.lean#L9) · [`dichotomy`](LightPaths.lean#L20) · [`light_test`](LightPaths.lean#L33) · [`trivial_repair`](LightPaths.lean#L60) |
| [PlaneBasis](PlaneBasis.lean) | [4](logs/PlaneBasis.txt) | [`nonedge`](PlaneBasis.lean#L27) · [`span_eq`](PlaneBasis.lean#L45) · [`basis`](PlaneBasis.lean#L60) · [`planar_reduction`](PlaneBasis.lean#L73) |
| [PlaneChecks](PlaneChecks.lean) | [6](logs/PlaneChecks.txt) | [`used`](PlaneChecks.lean#L21) · [`empty`](PlaneChecks.lean#L25) · [`strand_add`](PlaneChecks.lean#L48) · [`border_add`](PlaneChecks.lean#L53) · [`lift_add`](PlaneChecks.lean#L59) · [`linear`](PlaneChecks.lean#L67) |
| [PlaneColumns](PlaneColumns.lean) | [8](logs/PlaneColumns.txt) | [`delta`](PlaneColumns.lean#L15) · [`side_key`](PlaneColumns.lean#L19) · [`short_key`](PlaneColumns.lean#L31) · [`strand_key`](PlaneColumns.lean#L34) · [`strand_unique`](PlaneColumns.lean#L56) · [`rim_origin`](PlaneColumns.lean#L70) · [`rim_unique`](PlaneColumns.lean#L76) · [`ascend_eq`](PlaneColumns.lean#L85) |
| [PlaneEuler](PlaneEuler.lean) | [12](logs/PlaneEuler.txt) | [`invol`](PlaneEuler.lean#L21) · [`combine`](PlaneEuler.lean#L29) · [`grad_ok`](PlaneEuler.lean#L34) · [`grad_zero`](PlaneEuler.lean#L39) · [`spike`](PlaneEuler.lean#L57) · [`pair`](PlaneEuler.lean#L66) · [`path`](PlaneEuler.lean#L78) · [`prescribe`](PlaneEuler.lean#L91) · [`separate`](PlaneEuler.lean#L115) · [`unique`](PlaneEuler.lean#L128) · [`exactness`](PlaneEuler.lean#L141) · [`reduction`](PlaneEuler.lean#L209) |
| [PlaneJoin](PlaneJoin.lean) | [4](logs/PlaneJoin.txt) | [`collapse`](PlaneJoin.lean#L15) · [`split_mid`](PlaneJoin.lean#L18) · [`decompose`](PlaneJoin.lean#L25) · [`local_iff`](PlaneJoin.lean#L73) |
| [PlaneKernel](PlaneKernel.lean) | [7](logs/PlaneKernel.txt) | [`link`](PlaneKernel.lean#L14) · [`blank`](PlaneKernel.lean#L18) · [`strip_formula`](PlaneKernel.lean#L24) · [`symmetric`](PlaneKernel.lean#L30) · [`face`](PlaneKernel.lean#L36) · [`assemble`](PlaneKernel.lean#L40) · [`kernel`](PlaneKernel.lean#L59) |
| [PlaneMatrix](PlaneMatrix.lean) | [5](logs/PlaneMatrix.txt) | [`forward`](PlaneMatrix.lean#L26) · [`reverse`](PlaneMatrix.lean#L37) · [`represents`](PlaneMatrix.lean#L57) · [`cost`](PlaneMatrix.lean#L75) · [`transfer`](PlaneMatrix.lean#L83) |
| [PlaneParity](PlaneParity.lean) | [9](logs/PlaneParity.txt) | [`twice`](PlaneParity.lean#L27) · [`cancel`](PlaneParity.lean#L28) · [`sandwich`](PlaneParity.lean#L29) · [`same`](PlaneParity.lean#L30) · [`position`](PlaneParity.lean#L41) · [`corner`](PlaneParity.lean#L54) · [`back`](PlaneParity.lean#L81) · [`add_check`](PlaneParity.lean#L88) · [`zero_shift`](PlaneParity.lean#L97) |
| [PlaneRim](PlaneRim.lean) | [7](logs/PlaneRim.txt) | [`steps`](PlaneRim.lean#L17) · [`full`](PlaneRim.lean#L24) · [`scarce`](PlaneRim.lean#L41) · [`disjoint`](PlaneRim.lean#L50) · [`unique`](PlaneRim.lean#L59) · [`next_cast`](PlaneRim.lean#L63) · [`edge`](PlaneRim.lean#L65) |
| [PlaneSparse](PlaneSparse.lean) | [7](logs/PlaneSparse.txt) | [`around_used`](PlaneSparse.lean#L16) · [`only`](PlaneSparse.lean#L28) · [`seen_rim`](PlaneSparse.lean#L48) · [`nz`](PlaneSparse.lean#L53) · [`classified`](PlaneSparse.lean#L57) · [`certificate`](PlaneSparse.lean#L100) · [`two_basis`](PlaneSparse.lean#L112) |
| [SixGraph](SixGraph.lean) | [6](logs/SixGraph.txt) | [`distinct`](SixGraph.lean#L22) · [`read`](SixGraph.lean#L46) · [`chainVal`](SixGraph.lean#L49) · [`portVal`](SixGraph.lean#L55) · [`values`](SixGraph.lean#L62) · [`cardinality`](SixGraph.lean#L71) |
| [SixLayout](SixLayout.lean) | [3](logs/SixLayout.txt) | [`assign`](SixLayout.lean#L9) · [`size`](SixLayout.lean#L25) · [`subcubic`](SixLayout.lean#L34) |
| [SixLocal](SixLocal.lean) | [4](logs/SixLocal.txt) | [`up_range`](SixLocal.lean#L11) · [`rise`](SixLocal.lean#L14) · [`neutral`](SixLocal.lean#L20) · [`internal`](SixLocal.lean#L23) |
| [SixLower](SixLower.lean) | [3](logs/SixLower.txt) | [`shortcut`](SixLower.lean#L12) · [`local_charge`](SixLower.lean#L23) · [`strip_charge`](SixLower.lean#L46) |
| [SixPotential](SixPotential.lean) | [4](logs/SixPotential.txt) | [`bounded`](SixPotential.lean#L13) · [`distance`](SixPotential.lean#L34) · [`heavy_path`](SixPotential.lean#L55) · [`on_graph`](SixPotential.lean#L65) |
| [SixReduction](SixReduction.lean) | [1](logs/SixReduction.txt) | [`reduction`](SixReduction.lean#L14) |
| [SixSide](SixSide.lean) | [5](logs/SixSide.txt) | [`diff`](SixSide.lean#L20) · [`arm_bounds`](SixSide.lean#L27) · [`arm_ok`](SixSide.lean#L32) · [`invert`](SixSide.lean#L48) · [`cover_choice`](SixSide.lean#L59) |
| [SixSite](SixSite.lean) | [6](logs/SixSite.txt) | [`proper`](SixSite.lean#L16) · [`different`](SixSite.lean#L19) · [`spike_bound`](SixSite.lean#L25) · [`slope`](SixSite.lean#L29) · [`local_forces`](SixSite.lean#L61) · [`strip_forces`](SixSite.lean#L85) |
| [SixStrip](SixStrip.lean) | [2](logs/SixStrip.txt) | [`combine`](SixStrip.lean#L8) · [`spanning`](SixStrip.lean#L51) |
| [SixTags](SixTags.lean) | [5](logs/SixTags.txt) | [`port`](SixTags.lean#L23) · [`private_edge`](SixTags.lean#L33) · [`target`](SixTags.lean#L46) · [`within`](SixTags.lean#L56) · [`count`](SixTags.lean#L62) |
| [StripAssembly](StripAssembly.lean) | [4](logs/StripAssembly.txt) | [`lower`](StripAssembly.lean#L15) · [`attain`](StripAssembly.lean#L30) · [`sum_fee`](StripAssembly.lean#L39) · [`assembly`](StripAssembly.lean#L56) |
| [SupportWalk](SupportWalk.lean) | [3](logs/SupportWalk.txt) | [`envelope`](SupportWalk.lean#L8) · [`needed`](SupportWalk.lean#L68) · [`criterion`](SupportWalk.lean#L87) |

## Q2

[Where weak hardness starts](../questions/Q2.md)

| Source | Proofs | Named declarations |
|---|---:|---|
| [AfterSwap](AfterSwap.lean) | [3](logs/AfterSwap.txt) | [`no_third_pair`](AfterSwap.lean#L11) · [`total_motion`](AfterSwap.lean#L23) · [`no_reverse`](AfterSwap.lean#L31) |
| [Boundary](Boundary.lean) | [5](logs/Boundary.txt) | [`extend`](Boundary.lean#L10) · [`strict_min`](Boundary.lean#L39) · [`group_bound`](Boundary.lean#L53) · [`one_per_item`](Boundary.lean#L81) · [`rails`](Boundary.lean#L105) |
| [CommonRoute](CommonRoute.lean) | [5](logs/CommonRoute.txt) | [`along`](CommonRoute.lean#L26) · [`transfer`](CommonRoute.lean#L40) · [`common_route`](CommonRoute.lean#L49) · [`key_lt`](CommonRoute.lean#L84) · [`ordinary_increment`](CommonRoute.lean#L105) |
| [DisjointTraces](DisjointTraces.lean) | [4](logs/DisjointTraces.txt) | [`mixed_run`](DisjointTraces.lean#L12) · [`demand_run`](DisjointTraces.lean#L24) · [`opposite`](DisjointTraces.lean#L37) · [`corrected`](DisjointTraces.lean#L52) |
| [JointExtremum](JointExtremum.lean) | [2](logs/JointExtremum.txt) | [`extremal`](JointExtremum.lean#L43) · [`lemma_two`](JointExtremum.lean#L101) |
| [JointLemma](JointLemma.lean) | [1](logs/JointLemma.txt) | [`switches`](JointLemma.lean#L9) |
| [JointOrigins](JointOrigins.lean) | [4](logs/JointOrigins.txt) | [`third`](JointOrigins.lean#L11) · [`first`](JointOrigins.lean#L16) · [`oldD`](JointOrigins.lean#L59) · [`oldR`](JointOrigins.lean#L95) |
| [JointRun](JointRun.lean) | [6](logs/JointRun.txt) | [`slots`](JointRun.lean#L28) · [`motion_succ`](JointRun.lean#L33) · [`step`](JointRun.lean#L37) · [`bounds`](JointRun.lean#L69) · [`expires`](JointRun.lean#L88) · [`cap`](JointRun.lean#L97) |
| [JointStrict](JointStrict.lean) | [5](logs/JointStrict.txt) | [`near`](JointStrict.lean#L29) · [`dist`](JointStrict.lean#L35) · [`still`](JointStrict.lean#L72) · [`upper`](JointStrict.lean#L84) · [`demand`](JointStrict.lean#L91) |
| [JointThreshold](JointThreshold.lean) | [3](logs/JointThreshold.txt) | [`at_zero`](JointThreshold.lean#L14) · [`advance_left`](JointThreshold.lean#L18) · [`threshold`](JointThreshold.lean#L60) |
| [JointWord](JointWord.lean) | [3](logs/JointWord.txt) | [`two`](JointWord.lean#L12) · [`word`](JointWord.lean#L25) · [`centers`](JointWord.lean#L46) |
| [OffsetCount](OffsetCount.lean) | [3](logs/OffsetCount.txt) | [`best_unique`](OffsetCount.lean#L29) · [`best_function`](OffsetCount.lean#L37) · [`profile_count`](OffsetCount.lean#L50) |
| [PathThree](PathThree.lean) | [4](logs/PathThree.txt) | [`disjointDistance`](PathThree.lean#L10) · [`disjointDemand`](PathThree.lean#L15) · [`jointBeforeExpiry`](PathThree.lean#L26) · [`expiryTest`](PathThree.lean#L34) |
| [PrefixPruning](PrefixPruning.lean) | [4](logs/PrefixPruning.txt) | [`equal`](PrefixPruning.lean#L11) · [`best_of_mem`](PrefixPruning.lean#L24) · [`monotone`](PrefixPruning.lean#L36) · [`prefixes`](PrefixPruning.lean#L64) |
| [ProfileSemantics](ProfileSemantics.lean) | [6](logs/ProfileSemantics.txt) | [`third`](ProfileSemantics.lean#L15) · [`upper`](ProfileSemantics.lean#L18) · [`lower`](ProfileSemantics.lean#L45) · [`three`](ProfileSemantics.lean#L70) · [`stationary`](ProfileSemantics.lean#L82) · [`slide`](ProfileSemantics.lean#L90) |
| [RailBags](RailBags.lean) | [5](logs/RailBags.txt) | [`unique`](RailBags.lean#L33) · [`spine_size`](RailBags.lean#L40) · [`path_size`](RailBags.lean#L52) · [`backbone`](RailBags.lean#L61) · [`interval`](RailBags.lean#L70) |
| [RailCoordinates](RailCoordinates.lean) | [8](logs/RailCoordinates.txt) | [`metric`](RailCoordinates.lean#L17) · [`along`](RailCoordinates.lean#L25) · [`across`](RailCoordinates.lean#L31) · [`halves`](RailCoordinates.lean#L37) · [`increment`](RailCoordinates.lean#L68) · [`vertical`](RailCoordinates.lean#L73) · [`triangle`](RailCoordinates.lean#L78) · [`spread`](RailCoordinates.lean#L89) |
| [RailCycles](RailCycles.lean) | [3](logs/RailCycles.txt) | [`forced`](RailCycles.lean#L26) · [`rail_test`](RailCycles.lean#L48) · [`partition_iff`](RailCycles.lean#L68) |
| [RailGraph](RailGraph.lean) | [5](logs/RailGraph.txt) | [`ne`](RailGraph.lean#L31) · [`read`](RailGraph.lean#L56) · [`pos`](RailGraph.lean#L61) · [`bridge`](RailGraph.lean#L71) · [`total`](RailGraph.lean#L108) |
| [RailLower](RailLower.lean) | [6](logs/RailLower.txt) | [`exclusive`](RailLower.lean#L15) · [`forced`](RailLower.lean#L20) · [`clean`](RailLower.lean#L44) · [`other`](RailLower.lean#L50) · [`sum_rail`](RailLower.lean#L61) · [`necessity`](RailLower.lean#L102) |
| [RailReduction](RailReduction.lean) | [3](logs/RailReduction.txt) | [`formulation`](RailReduction.lean#L15) · [`integer`](RailReduction.lean#L31) · [`reduction`](RailReduction.lean#L50) |
| [RailUpper](RailUpper.lean) | [2](logs/RailUpper.txt) | [`exact_length`](RailUpper.lean#L9) · [`sufficiency`](RailUpper.lean#L70) |
| [RailWidth](RailWidth.lean) | [5](logs/RailWidth.txt) | [`pendant`](RailWidth.lean#L29) · [`cover`](RailWidth.lean#L35) · [`tree`](RailWidth.lean#L56) · [`sub`](RailWidth.lean#L81) · [`chain`](RailWidth.lean#L90) |
| [Replacement](Replacement.lean) | [4](logs/Replacement.txt) | [`all_slots`](Replacement.lean#L31) · [`pass_step`](Replacement.lean#L36) · [`shifted`](Replacement.lean#L42) · [`step`](Replacement.lean#L57) |
| [SlideExact](SlideExact.lean) | [5](logs/SlideExact.txt) | [`exact_tests`](SlideExact.lean#L23) · [`kept_pair`](SlideExact.lean#L41) · [`removed_pair`](SlideExact.lean#L46) · [`kept`](SlideExact.lean#L51) · [`removed`](SlideExact.lean#L59) |
| [Suffix](Suffix.lean) | [4](logs/Suffix.txt) | [`replay`](Suffix.lean#L8) · [`residual_step`](Suffix.lean#L47) · [`residual_expires`](Suffix.lean#L78) · [`strict_after_expiry`](Suffix.lean#L100) |
| [SwapBound](SwapBound.lean) | [6](logs/SwapBound.txt) | [`step_invariant`](SwapBound.lean#L43) · [`mixed_bound`](SwapBound.lean#L71) · [`after_swap`](SwapBound.lean#L83) · [`two_demands`](SwapBound.lean#L110) · [`same_sign`](SwapBound.lean#L130) · [`counterexample`](SwapBound.lean#L134) |
| [TraceBudget](TraceBudget.lean) | [4](logs/TraceBudget.txt) | [`same`](TraceBudget.lean#L22) · [`repeat_kind`](TraceBudget.lean#L26) · [`collide`](TraceBudget.lean#L55) · [`fifteen`](TraceBudget.lean#L63) |
| [TraceCaps](TraceCaps.lean) | [7](logs/TraceCaps.txt) | [`single_slots`](TraceCaps.lean#L53) · [`right_slots`](TraceCaps.lean#L60) · [`swap_slots`](TraceCaps.lean#L67) · [`stay_slot`](TraceCaps.lean#L74) · [`mixed_cap`](TraceCaps.lean#L80) · [`demand_cap`](TraceCaps.lean#L114) · [`distance_cap`](TraceCaps.lean#L144) |
| [TraceGap](TraceGap.lean) | [4](logs/TraceGap.txt) | [`hit`](TraceGap.lean#L9) · [`gap`](TraceGap.lean#L21) · [`rules`](TraceGap.lean#L69) · [`pair`](TraceGap.lean#L95) |
| [TraceLink](TraceLink.lean) | [5](logs/TraceLink.txt) | [`cap_of_eq`](TraceLink.lean#L53) · [`quiet`](TraceLink.lean#L67) · [`mixed`](TraceLink.lean#L103) · [`demands`](TraceLink.lean#L119) · [`distances`](TraceLink.lean#L134) |
| [TraceTail](TraceTail.lean) | [2](logs/TraceTail.txt) | [`tail`](TraceTail.lean#L11) · [`last_pair`](TraceTail.lean#L47) |

## Q3

[Polynomial repair at treewidth two](../questions/Q3.md)

| Source | Proofs | Named declarations |
|---|---:|---|
| [BacktrackPair](BacktrackPair.lean) | [4](logs/BacktrackPair.txt) | [`has_iff`](BacktrackPair.lean#L7) · [`witness`](BacktrackPair.lean#L15) · [`cand`](BacktrackPair.lean#L42) · [`found`](BacktrackPair.lean#L47) |
| [BagDecision](BagDecision.lean) | [1](logs/BagDecision.txt) | [`root_test`](BagDecision.lean#L16) |
| [BagMinor](BagMinor.lean) | [12](logs/BagMinor.txt) | [`pair_mem`](BagMinor.lean#L13) · [`edge_iff`](BagMinor.lean#L22) · [`vm`](BagMinor.lean#L25) · [`verts_insert`](BagMinor.lean#L27) · [`support`](BagMinor.lean#L29) · [`parent_lift`](BagMinor.lean#L34) · [`forget_verts`](BagMinor.lean#L42) · [`forget`](BagMinor.lean#L52) · [`image_verts`](BagMinor.lean#L71) · [`contract`](BagMinor.lean#L81) · [`survives`](BagMinor.lean#L139) · [`low_vertex`](BagMinor.lean#L199) |
| [BagOrder](BagOrder.lean) | [5](logs/BagOrder.txt) | [`pair_iff`](BagOrder.lean#L24) · [`weaken`](BagOrder.lean#L33) · [`small`](BagOrder.lean#L41) · [`attach`](BagOrder.lean#L58) · [`eliminate`](BagOrder.lean#L104) |
| [CompactRows](CompactRows.lean) | [3](logs/CompactRows.txt) | [`represents`](CompactRows.lean#L12) · [`separated`](CompactRows.lean#L15) · [`length_eq`](CompactRows.lean#L40) |
| [DPWork](DPWork.lean) | [8](logs/DPWork.txt) | [`flat_limit`](DPWork.lean#L11) · [`put_bound`](DPWork.lean#L27) · [`test_bound`](DPWork.lean#L37) · [`raw_bound`](DPWork.lean#L47) · [`bounded`](DPWork.lean#L58) · [`layer_cost`](DPWork.lean#L73) · [`here`](DPWork.lean#L91) · [`total`](DPWork.lean#L94) |
| [Disconnected](Disconnected.lean) | [2](logs/Disconnected.txt) | [`same_walk`](Disconnected.lean#L12) · [`bridge`](Disconnected.lean#L20) |
| [EndpointSize](EndpointSize.lean) | [11](logs/EndpointSize.txt) | [`zero`](EndpointSize.lean#L12) · [`nat`](EndpointSize.lean#L13) · [`mono`](EndpointSize.lean#L15) · [`max_size`](EndpointSize.lean#L18) · [`min_size`](EndpointSize.lean#L23) · [`plus`](EndpointSize.lean#L28) · [`minus`](EndpointSize.lean#L33) · [`series`](EndpointSize.lean#L38) · [`meet_iff`](EndpointSize.lean#L51) · [`parallel`](EndpointSize.lean#L54) · [`normalization`](EndpointSize.lean#L64) |
| [ExecutableBounds](ExecutableBounds.lean) | [3](logs/ExecutableBounds.txt) | [`lower_size`](ExecutableBounds.lean#L14) · [`result`](ExecutableBounds.lean#L19) · [`solve`](ExecutableBounds.lean#L51) |
| [FreeLeaf](FreeLeaf.lean) | [2](logs/FreeLeaf.txt) | [`empty_iff`](FreeLeaf.lean#L8) · [`free`](FreeLeaf.lean#L17) |
| [Glue](Glue.lean) | [12](logs/Glue.txt) | [`s_A`](Glue.lean#L32) · [`s_B`](Glue.lean#L34) · [`s_tri`](Glue.lean#L39) · [`s_symm`](Glue.lean#L45) · [`glue_same`](Glue.lean#L51) · [`glue_le`](Glue.lean#L55) · [`glue_cases`](Glue.lean#L66) · [`side3`](Glue.lean#L75) · [`side_k`](Glue.lean#L83) · [`tri_kk`](Glue.lean#L90) · [`glue_tri`](Glue.lean#L98) · [`glue_PM`](Glue.lean#L143) |
| [GraphDecision](GraphDecision.lean) | [4](logs/GraphDecision.txt) | [`read_edge`](GraphDecision.lean#L21) · [`cost_eq`](GraphDecision.lean#L27) · [`bridge`](GraphDecision.lean#L47) · [`graph_decision`](GraphDecision.lean#L73) |
| [GreedyCost](GreedyCost.lean) | [3](logs/GreedyCost.txt) | [`key_bound`](GreedyCost.lean#L11) · [`traverse`](GreedyCost.lean#L20) · [`measured_ok`](GreedyCost.lean#L55) |
| [GreedyWidth](GreedyWidth.lean) | [3](logs/GreedyWidth.txt) | [`found`](GreedyWidth.lean#L13) · [`picked`](GreedyWidth.lean#L21) · [`compiled`](GreedyWidth.lean#L42) |
| [IntegerBands](IntegerBands.lean) | [9](logs/IntegerBands.txt) | [`valid_iff`](IntegerBands.lean#L32) · [`cross_iff`](IntegerBands.lean#L35) · [`union_spec`](IntegerBands.lean#L40) · [`both_spec`](IntegerBands.lean#L43) · [`join_spec`](IntegerBands.lean#L46) · [`cons`](IntegerBands.lean#L62) · [`normal_cons`](IntegerBands.lean#L66) · [`put_ok`](IntegerBands.lean#L70) · [`tidy_ok`](IntegerBands.lean#L92) |
| [IntegerDP](IntegerDP.lean) | [6](logs/IntegerDP.txt) | [`lookup`](IntegerDP.lean#L31) · [`raw_iff`](IntegerDP.lean#L35) · [`parallel`](IntegerDP.lean#L50) · [`series`](IntegerDP.lean#L70) · [`single`](IntegerDP.lean#L98) · [`implements`](IntegerDP.lean#L103) |
| [IntervalCharge](IntervalCharge.lean) | [5](logs/IntervalCharge.txt) | [`eqCost`](IntervalCharge.lean#L30) · [`hit`](IntervalCharge.lean#L35) · [`triMax`](IntervalCharge.lean#L59) · [`minChild`](IntervalCharge.lean#L65) · [`collision`](IntervalCharge.lean#L94) |
| [IntervalCount](IntervalCount.lean) | [12](logs/IntervalCount.txt) | [`join_symm`](IntervalCount.lean#L20) · [`join_trans`](IntervalCount.lean#L24) · [`start_mem`](IntervalCount.lean#L35) · [`count_by_charge`](IntervalCount.lean#L43) · [`left_spec`](IntervalCount.lean#L65) · [`parallel_count`](IntervalCount.lean#L78) · [`region_self`](IntervalCount.lean#L130) · [`charge_unique`](IntervalCount.lean#L141) · [`make_charge`](IntervalCount.lean#L156) · [`tri_swap`](IntervalCount.lean#L171) · [`series_count`](IntervalCount.lean#L178) · [`endpoints`](IntervalCount.lean#L220) |
| [IntervalExistence](IntervalExistence.lean) | [8](logs/IntervalExistence.txt) | [`good_of_mem`](IntervalExistence.lean#L16) · [`one`](IntervalExistence.lean#L22) · [`transport`](IntervalExistence.lean#L26) · [`family`](IntervalExistence.lean#L30) · [`intersect`](IntervalExistence.lean#L50) · [`star_iff`](IntervalExistence.lean#L74) · [`series`](IntervalExistence.lean#L117) · [`starts`](IntervalExistence.lean#L140) |
| [IntervalProgram](IntervalProgram.lean) | [8](logs/IntervalProgram.txt) | [`clean_ok`](IntervalProgram.lean#L14) · [`combine_iff`](IntervalProgram.lean#L28) · [`ready`](IntervalProgram.lean#L54) · [`more`](IntervalProgram.lean#L72) · [`leaf`](IntervalProgram.lean#L76) · [`blank`](IntervalProgram.lean#L83) · [`par`](IntervalProgram.lean#L92) · [`ser`](IntervalProgram.lean#L109) |
| [IntervalTables](IntervalTables.lean) | [4](logs/IntervalTables.txt) | [`series_iff`](IntervalTables.lean#L14) · [`count_window`](IntervalTables.lean#L47) · [`B_eq`](IntervalTables.lean#L54) · [`parallel_bound`](IntervalTables.lean#L71) |
| [IntervalWork](IntervalWork.lean) | [4](logs/IntervalWork.txt) | [`one_layer`](IntervalWork.lean#L13) · [`add_scans`](IntervalWork.lean#L21) · [`budget`](IntervalWork.lean#L34) · [`polynomial`](IntervalWork.lean#L47) |
| [ListWork](ListWork.lean) | [3](logs/ListWork.txt) | [`scan_bound`](ListWork.lean#L14) · [`bound`](ListWork.lean#L41) · [`extra`](ListWork.lean#L66) |
| [MRPseudo](MRPseudo.lean) | [12](logs/MRPseudo.txt) | [`wt_nonneg`](MRPseudo.lean#L24) · [`bdd`](MRPseudo.lean#L29) · [`spd_le`](MRPseudo.lean#L33) · [`le_spd`](MRPseudo.lean#L36) · [`wt_append`](MRPseudo.lean#L41) · [`wt_reverse`](MRPseudo.lean#L45) · [`spd_PM`](MRPseudo.lean#L48) · [`spd_edge`](MRPseudo.lean#L63) · [`fl_PM`](MRPseudo.lean#L72) · [`fl_symm`](MRPseudo.lean#L92) · [`fl_le_wt`](MRPseudo.lean#L95) · [`mr_iff_pm`](MRPseudo.lean#L107) |
| [MergeIntervals](MergeIntervals.lean) | [9](logs/MergeIntervals.txt) | [`check`](MergeIntervals.lean#L14) · [`union_iff`](MergeIntervals.lean#L27) · [`shrinks`](MergeIntervals.lean#L54) · [`terminates`](MergeIntervals.lean#L63) · [`normalized`](MergeIntervals.lean#L81) · [`left_mem`](MergeIntervals.lean#L110) · [`earlier`](MergeIntervals.lean#L112) · [`canonical`](MergeIntervals.lean#L120) · [`rows`](MergeIntervals.lean#L141) |
| [Metered](Metered.lean) | [1](logs/Metered.txt) | [`complete`](Metered.lean#L33) |
| [MetricBridge](MetricBridge.lean) | [6](logs/MetricBridge.txt) | [`walk_nonneg`](MetricBridge.lean#L15) · [`extension`](MetricBridge.lean#L22) · [`restrict_pm`](MetricBridge.lean#L71) · [`consistent_iff`](MetricBridge.lean#L85) · [`floor_metric`](MetricBridge.lean#L93) · [`floor_fixed`](MetricBridge.lean#L123) |
| [OptimalBudget](OptimalBudget.lean) | [3](logs/OptimalBudget.txt) | [`full`](OptimalBudget.lean#L8) · [`monotone`](OptimalBudget.lean#L25) · [`optimal`](OptimalBudget.lean#L33) |
| [Outerplanar](Outerplanar.lean) | [2](logs/Outerplanar.txt) | [`R_twice`](Outerplanar.lean#L66) · [`antichain_card`](Outerplanar.lean#L105) |
| [ProfileCount](ProfileCount.lean) | [3](logs/ProfileCount.txt) | [`series`](ProfileCount.lean#L11) · [`injective_score`](ProfileCount.lean#L19) · [`charge`](ProfileCount.lean#L28) |
| [Rebuild](Rebuild.lean) | [7](logs/Rebuild.txt) | [`same`](Rebuild.lean#L36) · [`lifted`](Rebuild.lean#L46) · [`combine_edits`](Rebuild.lean#L61) · [`children`](Rebuild.lean#L103) · [`step`](Rebuild.lean#L125) · [`leaf`](Rebuild.lean#L139) · [`works`](Rebuild.lean#L163) |
| [RecoverySize](RecoverySize.lean) | [4](logs/RecoverySize.txt) | [`size`](RecoverySize.lean#L10) · [`lengths`](RecoverySize.lean#L16) · [`step`](RecoverySize.lean#L35) · [`all`](RecoverySize.lean#L75) |
| [RecoveryWork](RecoveryWork.lean) | [5](logs/RecoveryWork.txt) | [`positive`](RecoveryWork.lean#L13) · [`length`](RecoveryWork.lean#L18) · [`local_cost`](RecoveryWork.lean#L48) · [`square`](RecoveryWork.lean#L61) · [`overhead`](RecoveryWork.lean#L67) |
| [RepairOutput](RepairOutput.lean) | [4](logs/RepairOutput.txt) | [`zero_consistent`](RepairOutput.lean#L36) · [`from_edits`](RepairOutput.lean#L50) · [`recover_ok`](RepairOutput.lean#L73) · [`correct`](RepairOutput.lean#L98) |
| [SPComplete](SPComplete.lean) | [7](logs/SPComplete.txt) | [`minimizer`](SPComplete.lean#L30) · [`split_cost`](SPComplete.lean#L44) · [`leaf_cert`](SPComplete.lean#L54) · [`par_cert`](SPComplete.lean#L107) · [`ser_cert`](SPComplete.lean#L133) · [`certified`](SPComplete.lean#L176) · [`bounded_decision`](SPComplete.lean#L187) |
| [SPExact](SPExact.lean) | [8](logs/SPExact.txt) | [`cost_append`](SPExact.lean#L25) · [`cost_congr`](SPExact.lean#L29) · [`pm_mono`](SPExact.lean#L33) · [`pm_nonneg`](SPExact.lean#L37) · [`par_iff`](SPExact.lean#L42) · [`tri3_PM`](SPExact.lean#L83) · [`ser_iff`](SPExact.lean#L99) · [`leaf_iff`](SPExact.lean#L190) |
| [TableBounds](TableBounds.lean) | [6](logs/TableBounds.txt) | [`put_limited`](TableBounds.lean#L15) · [`tidy_limited`](TableBounds.lean#L32) · [`combine_limit`](TableBounds.lean#L41) · [`leaf_limit`](TableBounds.lean#L55) · [`endpoints`](TableBounds.lean#L64) · [`bounds`](TableBounds.lean#L83) |
| [TableWork](TableWork.lean) | [2](logs/TableWork.txt) | [`totals`](TableWork.lean#L15) · [`pair_attempts`](TableWork.lean#L34) |
| [TaggedNet](TaggedNet.lean) | [3](logs/TaggedNet.txt) | [`project`](TaggedNet.lean#L34) · [`unchanged`](TaggedNet.lean#L46) · [`grown`](TaggedNet.lean#L53) |
| [TaggedProof](TaggedProof.lean) | [1](logs/TaggedProof.txt) | [`realizes`](TaggedProof.lean#L11) |
| [TreeSolver](TreeSolver.lean) | [2](logs/TreeSolver.txt) | [`test`](TreeSolver.lean#L21) · [`correct`](TreeSolver.lean#L42) |
| [WidthDecision](WidthDecision.lean) | [4](logs/WidthDecision.txt) | [`endpoints`](WidthDecision.lean#L19) · [`merge`](WidthDecision.lean#L28) · [`assemble`](WidthDecision.lean#L43) · [`decision`](WidthDecision.lean#L71) |
| [WidthProgram](WidthProgram.lean) | [3](logs/WidthProgram.txt) | [`record_bound`](WidthProgram.lean#L17) · [`compile_plan`](WidthProgram.lean#L39) · [`evaluator`](WidthProgram.lean#L87) |
| [WidthTwo](WidthTwo.lean) | [8](logs/WidthTwo.txt) | [`ends`](WidthTwo.lean#L29) · [`inside`](WidthTwo.lean#L35) · [`incident`](WidthTwo.lean#L45) · [`fresh_dis`](WidthTwo.lean#L59) · [`sprout`](WidthTwo.lean#L64) · [`expand`](WidthTwo.lean#L73) · [`find_pair`](WidthTwo.lean#L102) · [`completion`](WidthTwo.lean#L116) |

## Q4

[Fixed-parameter tractability by solution size](../questions/Q4.md)

| Source | Proofs | Named declarations |
|---|---:|---|
| [BoundedCut](BoundedCut.lean) | [12](logs/BoundedCut.txt) | [`mr`](BoundedCut.lean#L24) · [`rho_symm`](BoundedCut.lean#L76) · [`rho_triangle`](BoundedCut.lean#L81) · [`R_coe`](BoundedCut.lean#L101) · [`R_top`](BoundedCut.lean#L108) · [`R_mono`](BoundedCut.lean#L111) · [`R_add`](BoundedCut.lean#L122) · [`newWt_walk`](BoundedCut.lean#L135) · [`edist_eq_one`](BoundedCut.lean#L152) · [`iomr_of_cut`](BoundedCut.lean#L156) · [`cut_of_mr`](BoundedCut.lean#L229) · [`reduction`](BoundedCut.lean#L305) |
| [CliqueBits](CliqueBits.lean) | [2](logs/CliqueBits.txt) | [`work_bound`](CliqueBits.lean#L35) · [`query`](CliqueBits.lean#L50) |
| [CliqueCut](CliqueCut.lean) | [15](logs/CliqueCut.txt) | [`A_big`](CliqueCut.lean#L113) · [`two_le_len`](CliqueCut.lean#L115) · [`pot_hard`](CliqueCut.lean#L141) · [`cut_of_clique`](CliqueCut.lean#L170) · [`mono`](CliqueCut.lean#L277) · [`step`](CliqueCut.lean#L280) · [`hard`](CliqueCut.lean#L288) · [`chain`](CliqueCut.lean#L324) · [`start_reach`](CliqueCut.lean#L338) · [`cut_first`](CliqueCut.lean#L343) · [`cut_second`](CliqueCut.lean#L355) · [`select`](CliqueCut.lean#L373) · [`clique_of_cut`](CliqueCut.lean#L406) · [`clique_iff_cut`](CliqueCut.lean#L516) · [`clique_iff_metric_repair`](CliqueCut.lean#L523) |
| [CliqueDriver](CliqueDriver.lean) | [5](logs/CliqueDriver.txt) | [`matches_graph`](CliqueDriver.lean#L26) · [`fpt_bound`](CliqueDriver.lean#L58) · [`branch_ok`](CliqueDriver.lean#L62) · [`solves`](CliqueDriver.lean#L88) · [`transfer`](CliqueDriver.lean#L114) |
| [CliqueMatrix](CliqueMatrix.lean) | [5](logs/CliqueMatrix.txt) | [`hard_all`](CliqueMatrix.lean#L23) · [`live_iff`](CliqueMatrix.lean#L35) · [`cell_iff`](CliqueMatrix.lean#L64) · [`lookup`](CliqueMatrix.lean#L81) · [`matrix_size`](CliqueMatrix.lean#L85) |
| [CliqueOutput](CliqueOutput.lean) | [2](logs/CliqueOutput.txt) | [`writes`](CliqueOutput.lean#L14) · [`transfer`](CliqueOutput.lean#L21) |
| [CliqueTransfer](CliqueTransfer.lean) | [10](logs/CliqueTransfer.txt) | [`only_k`](CliqueTransfer.lean#L12) · [`input_n`](CliqueTransfer.lean#L15) · [`plus`](CliqueTransfer.lean#L17) · [`times`](CliqueTransfer.lean#L27) · [`power`](CliqueTransfer.lean#L36) · [`slot_bound`](CliqueTransfer.lean#L51) · [`size_bound`](CliqueTransfer.lean#L63) · [`fpt`](CliqueTransfer.lean#L72) · [`count`](CliqueTransfer.lean#L77) · [`query`](CliqueTransfer.lean#L97) |
| [FiniteReduction](FiniteReduction.lean) | [5](logs/FiniteReduction.txt) | [`transfer`](FiniteReduction.lean#L8) · [`trim_id`](FiniteReduction.lean#L50) · [`inverse`](FiniteReduction.lean#L61) · [`finite_cut`](FiniteReduction.lean#L63) · [`finite_reduction`](FiniteReduction.lean#L75) |
| [OrdinaryClique](OrdinaryClique.lean) | [5](logs/OrdinaryClique.txt) | [`sound`](OrdinaryClique.lean#L19) · [`complete`](OrdinaryClique.lean#L26) · [`encode_iff`](OrdinaryClique.lean#L50) · [`reduce`](OrdinaryClique.lean#L74) · [`edgeless`](OrdinaryClique.lean#L85) |
| [PositiveReduction](PositiveReduction.lean) | [2](logs/PositiveReduction.txt) | [`positive_iff`](PositiveReduction.lean#L16) · [`positive_reduction`](PositiveReduction.lean#L47) |
| [ReductionSize](ReductionSize.lean) | [3](logs/ReductionSize.txt) | [`length_bound`](ReductionSize.lean#L10) · [`tag_injective`](ReductionSize.lean#L22) · [`vertex_count`](ReductionSize.lean#L26) |
| [SlotDecode](SlotDecode.lean) | [5](logs/SlotDecode.txt) | [`undo`](SlotDecode.lean#L22) · [`undo_name`](SlotDecode.lean#L40) · [`exact_slot`](SlotDecode.lean#L60) · [`inspect_iff`](SlotDecode.lean#L77) · [`builds`](SlotDecode.lean#L90) |

## Q5

[Approximation and cycle deficits](../questions/Q5.md)

| Source | Proofs | Named declarations |
|---|---:|---|
| [Deficit](Deficit.lean) | [3](logs/Deficit.txt) | [`excess`](Deficit.lean#L9) · [`deficit_one`](Deficit.lean#L24) · [`project`](Deficit.lean#L35) |
| [DemandBits](DemandBits.lean) | [2](logs/DemandBits.txt) | [`costs`](DemandBits.lean#L43) · [`transfer`](DemandBits.lean#L56) |
| [DemandCost](DemandCost.lean) | [4](logs/DemandCost.txt) | [`small`](DemandCost.lean#L29) · [`computed`](DemandCost.lean#L40) · [`arcs`](DemandCost.lean#L53) · [`price`](DemandCost.lean#L70) |
| [DemandDriver](DemandDriver.lean) | [2](logs/DemandDriver.txt) | [`equivalence`](DemandDriver.lean#L33) · [`transfer`](DemandDriver.lean#L80) |
| [DemandGraph](DemandGraph.lean) | [6](logs/DemandGraph.txt) | [`symmetric`](DemandGraph.lean#L55) · [`positive`](DemandGraph.lean#L63) · [`unit_deficit`](DemandGraph.lean#L76) · [`tight_base`](DemandGraph.lean#L104) · [`private_eq`](DemandGraph.lean#L116) · [`repair_of_cut`](DemandGraph.lean#L129) |
| [DemandMatrix](DemandMatrix.lean) | [5](logs/DemandMatrix.txt) | [`count_eq`](DemandMatrix.lean#L10) · [`all`](DemandMatrix.lean#L23) · [`value`](DemandMatrix.lean#L42) · [`entry`](DemandMatrix.lean#L67) · [`matrix_size`](DemandMatrix.lean#L70) |
| [DemandProjection](DemandProjection.lean) | [7](logs/DemandProjection.txt) | [`base_size`](DemandProjection.lean#L12) · [`unused`](DemandProjection.lean#L19) · [`monotone_path`](DemandProjection.lean#L40) · [`small_cut`](DemandProjection.lean#L59) · [`all_cut`](DemandProjection.lean#L87) · [`projection`](DemandProjection.lean#L100) · [`reduction`](DemandProjection.lean#L107) |
| [DemandThreshold](DemandThreshold.lean) | [3](logs/DemandThreshold.txt) | [`dominates`](DemandThreshold.lean#L8) · [`cost`](DemandThreshold.lean#L26) · [`quantitative`](DemandThreshold.lean#L51) |
| [GreedyFamily](GreedyFamily.lean) | [14](logs/GreedyFamily.txt) | [`path_iff`](GreedyFamily.lean#L31) · [`live_iff`](GreedyFamily.lean#L38) · [`paths_card`](GreedyFamily.lean#L41) · [`block_iff`](GreedyFamily.lean#L46) · [`gate_load`](GreedyFamily.lean#L49) · [`paths_total`](GreedyFamily.lean#L58) · [`two_branches`](GreedyFamily.lean#L73) · [`branch_lt`](GreedyFamily.lean#L84) · [`best`](GreedyFamily.lean#L97) · [`remainder`](GreedyFamily.lean#L135) · [`nonempty`](GreedyFamily.lean#L141) · [`greedy`](GreedyFamily.lean#L144) · [`optimum`](GreedyFamily.lean#L170) · [`unbounded`](GreedyFamily.lean#L192) |
| [MulticutTransfer](MulticutTransfer.lean) | [2](logs/MulticutTransfer.txt) | [`size`](MulticutTransfer.lean#L9) · [`transfer`](MulticutTransfer.lean#L36) |
| [Q5Reduction](Q5Reduction.lean) | [5](logs/Q5Reduction.txt) | [`wt_ge`](Q5Reduction.lean#L19) · [`tight_of_eq`](Q5Reduction.lean#L33) · [`broken_classification`](Q5Reduction.lean#L55) · [`hit_of_multicut`](Q5Reduction.lean#L104) · [`multicut_of_hit`](Q5Reduction.lean#L113) |
| [RankMetric](RankMetric.lean) | [4](logs/RankMetric.txt) | [`gap_symm`](RankMetric.lean#L17) · [`gap_tri`](RankMetric.lean#L21) · [`pseudometric`](RankMetric.lean#L38) · [`valid`](RankMetric.lean#L53) |

## Q6

[Sparse Erdős–Rényi graphs](../questions/Q6.md)

| Source | Proofs | Named declarations |
|---|---:|---|
| [ERBits](ERBits.lean) | [5](logs/ERBits.txt) | [`flip_twice`](ERBits.lean#L14) · [`positive`](ERBits.lean#L24) · [`coin`](ERBits.lean#L34) · [`paired`](ERBits.lean#L47) · [`mass`](ERBits.lean#L86) |
| [ERClosure](ERClosure.lean) | [9](logs/ERClosure.txt) | [`seeds`](ERClosure.lean#L9) · [`increasing`](ERClosure.lean#L14) · [`closed_size`](ERClosure.lean#L16) · [`stable`](ERClosure.lean#L31) · [`spread`](ERClosure.lean#L37) · [`lower`](ERClosure.lean#L46) · [`contained`](ERClosure.lean#L59) · [`step`](ERClosure.lean#L71) · [`intermediate`](ERClosure.lean#L95) |
| [ERCombine](ERCombine.lean) | [3](logs/ERCombine.txt) | [`both`](ERCombine.lean#L11) · [`pass`](ERCombine.lean#L22) · [`pairs`](ERCombine.lean#L35) |
| [ERComplete](ERComplete.lean) | [4](logs/ERComplete.txt) | [`heights`](ERComplete.lean#L10) · [`diam`](ERComplete.lean#L26) · [`far_pairs`](ERComplete.lean#L51) · [`sparse`](ERComplete.lean#L78) |
| [ERCounts](ERCounts.lean) | [2](logs/ERCounts.txt) | [`push`](ERCounts.lean#L13) · [`effects`](ERCounts.lean#L34) |
| [ERCouple](ERCouple.lean) | [6](logs/ERCouple.txt) | [`nn`](ERCouple.lean#L17) · [`nested`](ERCouple.lean#L23) · [`marginal`](ERCouple.lean#L28) · [`indicator`](ERCouple.lean#L33) · [`retain`](ERCouple.lean#L49) · [`absent`](ERCouple.lean#L65) |
| [ERExpansion](ERExpansion.lean) | [5](logs/ERExpansion.txt) | [`rate`](ERExpansion.lean#L23) · [`witness`](ERExpansion.lean#L49) · [`missing_count`](ERExpansion.lean#L65) · [`numerical`](ERExpansion.lean#L75) · [`failure`](ERExpansion.lean#L92) |
| [ERExponent](ERExponent.lean) | [3](logs/ERExponent.txt) | [`log_bound`](ERExponent.lean#L6) · [`exponent`](ERExponent.lean#L28) · [`concentration`](ERExponent.lean#L50) |
| [ERFinal](ERFinal.lean) | [1](logs/ERFinal.txt) | [`from_counts`](ERFinal.lean#L8) |
| [ERForest](ERForest.lean) | [6](logs/ERForest.txt) | [`inc`](ERForest.lean#L14) · [`one`](ERForest.lean#L18) · [`edge_subset`](ERForest.lean#L40) · [`mono`](ERForest.lean#L46) · [`edge_choice`](ERForest.lean#L58) · [`forest`](ERForest.lean#L64) |
| [ERFrontier](ERFrontier.lean) | [8](logs/ERFrontier.txt) | [`seen_iff`](ERFrontier.lean#L14) · [`layer_eq`](ERFrontier.lean#L24) · [`base`](ERFrontier.lean#L30) · [`previous`](ERFrontier.lean#L40) · [`expand`](ERFrontier.lean#L54) · [`adjacent`](ERFrontier.lean#L68) · [`preserve`](ERFrontier.lean#L76) · [`free`](ERFrontier.lean#L100) |
| [ERGeometry](ERGeometry.lean) | [5](logs/ERGeometry.txt) | [`lift`](ERGeometry.lean#L9) · [`same`](ERGeometry.lean#L20) · [`embeds`](ERGeometry.lean#L33) · [`large`](ERGeometry.lean#L60) · [`far_bound`](ERGeometry.lean#L89) |
| [ERGrowth](ERGrowth.lean) | [5](logs/ERGrowth.txt) | [`first`](ERGrowth.lean#L16) · [`reaches`](ERGrowth.lean#L33) · [`union_bound`](ERGrowth.lean#L50) · [`finite`](ERGrowth.lean#L73) · [`whp`](ERGrowth.lean#L83) |
| [ERLarge](ERLarge.lean) | [3](logs/ERLarge.txt) | [`finite`](ERLarge.lean#L14) · [`vanish`](ERLarge.lean#L30) · [`linear`](ERLarge.lean#L35) |
| [ERLaw](ERLaw.lean) | [7](logs/ERLaw.txt) | [`adj_bit`](ERLaw.lean#L18) · [`nn`](ERLaw.lean#L31) · [`norm`](ERLaw.lean#L38) · [`exact_parameter`](ERLaw.lean#L43) · [`largest`](ERLaw.lean#L47) · [`giant_max`](ERLaw.lean#L71) · [`probability`](ERLaw.lean#L91) |
| [ERMeet](ERMeet.lean) | [4](logs/ERMeet.txt) | [`reach`](ERMeet.lean#L16) · [`finite`](ERMeet.lean#L27) · [`meeting`](ERMeet.lean#L56) · [`layer_large`](ERMeet.lean#L65) |
| [ERPaths](ERPaths.lean) | [3](logs/ERPaths.txt) | [`geodesic`](ERPaths.lean#L10) · [`exists_system`](ERPaths.lean#L25) · [`average`](ERPaths.lean#L39) |
| [ERReady](ERReady.lean) | [1](logs/ERReady.txt) | [`eventual`](ERReady.lean#L8) |
| [ERScale](ERScale.lean) | [4](logs/ERScale.txt) | [`typical`](ERScale.lean#L22) · [`uniform`](ERScale.lean#L45) · [`decay`](ERScale.lean#L73) · [`dominate`](ERScale.lean#L79) |
| [ERSlowRoots](ERSlowRoots.lean) | [5](logs/ERSlowRoots.txt) | [`per`](ERSlowRoots.lean#L13) · [`average`](ERSlowRoots.lean#L21) · [`mark`](ERSlowRoots.lean#L32) · [`few`](ERSlowRoots.lean#L45) · [`all`](ERSlowRoots.lean#L60) |
| [ERTilt](ERTilt.lean) | [3](logs/ERTilt.txt) | [`formula`](ERTilt.lean#L10) · [`lower`](ERTilt.lean#L21) · [`tail`](ERTilt.lean#L34) |
| [ERTransfer](ERTransfer.lean) | [3](logs/ERTransfer.txt) | [`together`](ERTransfer.lean#L9) · [`markov`](ERTransfer.lean#L29) · [`reduction`](ERTransfer.lean#L50) |
| [ERTravel](ERTravel.lean) | [3](logs/ERTravel.txt) | [`growth_lower`](ERTravel.lean#L15) · [`big_layer`](ERTravel.lean#L45) · [`travel`](ERTravel.lean#L57) |
| [ERTrials](ERTrials.lean) | [3](logs/ERTrials.txt) | [`ordered`](ERTrials.lean#L13) · [`size`](ERTrials.lean#L20) · [`enough`](ERTrials.lean#L35) |
| [ERWires](ERWires.lean) | [4](logs/ERWires.txt) | [`many`](ERWires.lean#L14) · [`missing`](ERWires.lean#L25) · [`untouched`](ERWires.lean#L40) · [`disconnected`](ERWires.lean#L69) |
| [ERWitness](ERWitness.lean) | [3](logs/ERWitness.txt) | [`row`](ERWitness.lean#L25) · [`col`](ERWitness.lean#L49) · [`comparison`](ERWitness.lean#L68) |
| [FatTriangles](FatTriangles.lean) | [9](logs/FatTriangles.txt) | [`color_count`](FatTriangles.lean#L9) · [`side_split`](FatTriangles.lean#L77) · [`near`](FatTriangles.lean#L99) · [`near`](FatTriangles.lean#L103) · [`ball_le`](FatTriangles.lean#L140) · [`nbhd_le`](FatTriangles.lean#L150) · [`class_le`](FatTriangles.lean#L168) · [`near_count`](FatTriangles.lean#L189) · [`thin_fraction`](FatTriangles.lean#L279) |
| [GiantLimit](GiantLimit.lean) | [4](logs/GiantLimit.txt) | [`half_lower`](GiantLimit.lean#L27) · [`transfer`](GiantLimit.lean#L39) · [`whp_mono`](GiantLimit.lean#L74) · [`limit`](GiantLimit.lean#L90) |
| [SphereDecay](SphereDecay.lean) | [5](logs/SphereDecay.txt) | [`one`](SphereDecay.lean#L11) · [`ball`](SphereDecay.lean#L18) · [`convolution`](SphereDecay.lean#L34) · [`decay`](SphereDecay.lean#L77) · [`estimate`](SphereDecay.lean#L82) |
| [TriangleMeans](TriangleMeans.lean) | [8](logs/TriangleMeans.txt) | [`first`](TriangleMeans.lean#L16) · [`last`](TriangleMeans.lean#L18) · [`half_side`](TriangleMeans.lean#L20) · [`half`](TriangleMeans.lean#L28) · [`half_real`](TriangleMeans.lean#L32) · [`mean_of_fraction`](TriangleMeans.lean#L40) · [`lower`](TriangleMeans.lean#L58) · [`upper`](TriangleMeans.lean#L80) |

## Q7

[Tree fitting and bounded mean slimness](../questions/Q7.md)

| Source | Proofs | Named declarations |
|---|---:|---|
| [Ladder](Ladder.lean) | [16](logs/Ladder.txt) | [`dist_eq_of_potential`](Ladder.lean#L75) · [`phi_spec`](Ladder.lean#L100) · [`dist_pt`](Ladder.lean#L158) · [`pt_injective`](Ladder.lean#L160) · [`btw_of_mem`](Ladder.lean#L168) · [`btw_inj`](Ladder.lean#L186) · [`mem_of_btw`](Ladder.lean#L195) · [`dist_rung`](Ladder.lean#L241) · [`cover`](Ladder.lean#L255) · [`sb_rot`](Ladder.lean#L278) · [`slim_le`](Ladder.lean#L283) · [`sum_sb`](Ladder.lean#L292) · [`total_slim`](Ladder.lean#L296) · [`quad`](Ladder.lean#L310) · [`total_err`](Ladder.lean#L326) · [`err_ge_slim`](Ladder.lean#L390) |
| [ScaledLadder](ScaledLadder.lean) | [4](logs/ScaledLadder.txt) | [`scale_fp`](ScaledLadder.lean#L8) · [`scale_err`](ScaledLadder.lean#L13) · [`scale_bounds`](ScaledLadder.lean#L26) · [`bounded_slim_linear_error`](ScaledLadder.lean#L38) |

## Q8

[Average four-point hyperbolicity of expanders](../questions/Q8.md)

| Source | Proofs | Named declarations |
|---|---:|---|
| [Expander](Expander.lean) | [8](logs/Expander.txt) | [`ball_mono`](Expander.lean#L18) · [`ball_step`](Expander.lean#L22) · [`growth_small`](Expander.lean#L30) · [`growth_large`](Expander.lean#L58) · [`abs_sub_eq_count`](Expander.lean#L89) · [`concentration`](Expander.lean#L110) · [`fp_le_const`](Expander.lean#L156) · [`expander_avgFp_le`](Expander.lean#L162) |

## Shared

| Source | Proofs | Named declarations |
|---|---:|---|
| [Applications](Applications.lean) · [Q1](../questions/Q1.md) · [Q5](../questions/Q5.md) · [Q6](../questions/Q6.md) | [6](logs/Applications.txt) | [`two_weights`](Applications.lean#L11) · [`low_ratio`](Applications.lean#L37) · [`cut_iff_hit`](Applications.lean#L47) · [`greedy_loads`](Applications.lean#L63) · [`mean_lower`](Applications.lean#L78) · [`slim_limit`](Applications.lean#L100) |
| [BitOrder](BitOrder.lean) · [Q4](../questions/Q4.md) · [Q5](../questions/Q5.md) | [1](logs/BitOrder.txt) | [`length`](BitOrder.lean#L34) |
| [BitResults](BitResults.lean) · [Q4](../questions/Q4.md) · [Q5](../questions/Q5.md) | [2](logs/BitResults.txt) | [`clique`](BitResults.lean#L19) · [`cut`](BitResults.lean#L49) |
| [BitTape](BitTape.lean) · [Q4](../questions/Q4.md) · [Q5](../questions/Q5.md) | [7](logs/BitTape.txt) | [`one`](BitTape.lean#L15) · [`invert`](BitTape.lean#L24) · [`block`](BitTape.lean#L37) · [`writes`](BitTape.lean#L45) · [`cost`](BitTape.lean#L54) · [`weaken`](BitTape.lean#L71) · [`matrix`](BitTape.lean#L82) |
| [FiniteLadder](FiniteLadder.lean) · [Q7](../questions/Q7.md) · [Q8](../questions/Q8.md) | [16](logs/FiniteLadder.txt) | [`finite`](FiniteLadder.lean#L25) · [`stays`](FiniteLadder.lean#L36) · [`fixed`](FiniteLadder.lean#L39) · [`fold_adj`](FiniteLadder.lean#L44) · [`inverse`](FiniteLadder.lean#L56) · [`distinct`](FiniteLadder.lean#L61) · [`reach`](FiniteLadder.lean#L64) · [`connected`](FiniteLadder.lean#L68) · [`isometry`](FiniteLadder.lean#L75) · [`side_iff`](FiniteLadder.lean#L87) · [`cover_side`](FiniteLadder.lean#L99) · [`exists_triangle`](FiniteLadder.lean#L120) · [`slim_bound`](FiniteLadder.lean#L129) · [`ratio`](FiniteLadder.lean#L137) · [`finite_obstruction`](FiniteLadder.lean#L143) · [`uniform_expanders`](FiniteLadder.lean#L178) |
| [FourPoint](FourPoint.lean) · [Q7](../questions/Q7.md) · [Q8](../questions/Q8.md) | [5](logs/FourPoint.txt) | [`top_twice`](FourPoint.lean#L20) · [`defect_perturb`](FourPoint.lean#L46) · [`fp_le_six`](FourPoint.lean#L75) · [`sum_six`](FourPoint.lean#L92) · [`avgFp_le_three_avgErr`](FourPoint.lean#L107) |
| [Network](Network.lean) · [Q3](../questions/Q3.md) · [Q4](../questions/Q4.md) | [8](logs/Network.txt) | [`table_bound`](Network.lean#L21) · [`parameter_bound`](Network.lean#L42) · [`active_src`](Network.lean#L57) · [`active_dst`](Network.lean#L60) · [`active_of_adj`](Network.lean#L63) · [`edgeCode_inj`](Network.lean#L83) · [`finite_active`](Network.lean#L87) · [`finite_repair_support`](Network.lean#L109) |

## Audit and examples

[Generated audit](Audit.lean) imports every proof file. The [execution driver](examples/RunRepairs.lean) and [independent checker](examples/check.py) are separate from the 840 declarations.
