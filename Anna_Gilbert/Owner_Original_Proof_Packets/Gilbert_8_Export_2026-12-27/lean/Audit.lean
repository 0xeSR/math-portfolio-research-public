import AfterSwap
import Applications
import BacktrackPair
import BagDecision
import BagMinor
import BagOrder
import BitOrder
import BitResults
import BitTape
import Bivalued
import Boundary
import BoundedCut
import CliqueBits
import CliqueCut
import CliqueDriver
import CliqueMatrix
import CliqueOutput
import CliqueTransfer
import CommonRoute
import CompactRows
import ConnectorCount
import DPWork
import Deficit
import DemandBits
import DemandCost
import DemandDriver
import DemandGraph
import DemandMatrix
import DemandProjection
import DemandThreshold
import Disconnected
import DisjointTraces
import ERBits
import ERClosure
import ERCombine
import ERComplete
import ERCounts
import ERCouple
import ERExpansion
import ERExponent
import ERFinal
import ERForest
import ERFrontier
import ERGeometry
import ERGrowth
import ERLarge
import ERLaw
import ERMeet
import ERPaths
import ERReady
import ERScale
import ERSlowRoots
import ERTilt
import ERTransfer
import ERTravel
import ERTrials
import ERWires
import ERWitness
import EndpointSize
import ExecutableBounds
import Expander
import FatTriangles
import FiniteLadder
import FiniteReduction
import FourPoint
import FreeLeaf
import GiantLimit
import Glue
import GraphDecision
import GreedyCost
import GreedyFamily
import GreedyWidth
import IntegerBands
import IntegerDP
import IntervalCharge
import IntervalCount
import IntervalExistence
import IntervalProgram
import IntervalTables
import IntervalWork
import JointExtremum
import JointLemma
import JointOrigins
import JointRun
import JointStrict
import JointThreshold
import JointWord
import Ladder
import LightPaths
import ListWork
import MRPseudo
import MergeIntervals
import Metered
import MetricBridge
import MulticutTransfer
import Network
import OffsetCount
import OptimalBudget
import OrdinaryClique
import Outerplanar
import PathThree
import PlaneBasis
import PlaneChecks
import PlaneColumns
import PlaneEuler
import PlaneJoin
import PlaneKernel
import PlaneMatrix
import PlaneParity
import PlaneRim
import PlaneSparse
import PositiveReduction
import PrefixPruning
import ProfileCount
import ProfileSemantics
import Q5Reduction
import RailBags
import RailCoordinates
import RailCycles
import RailGraph
import RailLower
import RailReduction
import RailUpper
import RailWidth
import RankMetric
import Rebuild
import RecoverySize
import RecoveryWork
import ReductionSize
import RepairOutput
import Replacement
import SPComplete
import SPExact
import ScaledLadder
import SixGraph
import SixLayout
import SixLocal
import SixLower
import SixPotential
import SixReduction
import SixSide
import SixSite
import SixStrip
import SixTags
import SlideExact
import SlotDecode
import SphereDecay
import StripAssembly
import Suffix
import SupportWalk
import SwapBound
import TableBounds
import TableWork
import TaggedNet
import TaggedProof
import TraceBudget
import TraceCaps
import TraceGap
import TraceLink
import TraceTail
import TreeSolver
import TriangleMeans
import WidthDecision
import WidthProgram
import WidthTwo

-- All explicit theorem and lemma declarations in the accompanying files.
#print axioms Gilbert.AfterSwap.no_third_pair
#print axioms Gilbert.AfterSwap.total_motion
#print axioms Gilbert.AfterSwap.no_reverse
#print axioms Gilbert.Applications.two_weights
#print axioms Gilbert.Applications.low_ratio
#print axioms Gilbert.Applications.cut_iff_hit
#print axioms Gilbert.Applications.greedy_loads
#print axioms Gilbert.Applications.mean_lower
#print axioms Gilbert.Applications.slim_limit
#print axioms Gilbert.BacktrackPair.has_iff
#print axioms Gilbert.BacktrackPair.witness
#print axioms Gilbert.BacktrackPair.cand
#print axioms Gilbert.BacktrackPair.found
#print axioms Gilbert.BagDecision.root_test
#print axioms Gilbert.BagMinor.pair_mem
#print axioms Gilbert.BagMinor.edge_iff
#print axioms Gilbert.BagMinor.vm
#print axioms Gilbert.BagMinor.verts_insert
#print axioms Gilbert.BagMinor.support
#print axioms Gilbert.BagMinor.parent_lift
#print axioms Gilbert.BagMinor.forget_verts
#print axioms Gilbert.BagMinor.forget
#print axioms Gilbert.BagMinor.image_verts
#print axioms Gilbert.BagMinor.contract
#print axioms Gilbert.BagMinor.survives
#print axioms Gilbert.BagMinor.low_vertex
#print axioms Gilbert.BagOrder.pair_iff
#print axioms Gilbert.BagOrder.weaken
#print axioms Gilbert.BagOrder.small
#print axioms Gilbert.BagOrder.attach
#print axioms Gilbert.BagOrder.eliminate
#print axioms Gilbert.BitOrder.length
#print axioms Gilbert.BitResults.clique
#print axioms Gilbert.BitResults.cut
#print axioms Gilbert.BitTape.one
#print axioms Gilbert.BitTape.invert
#print axioms Gilbert.BitTape.block
#print axioms Gilbert.BitTape.writes
#print axioms Gilbert.BitTape.cost
#print axioms Gilbert.BitTape.weaken
#print axioms Gilbert.BitTape.matrix
#print axioms Gilbert.Bivalued.cover_of_ports
#print axioms Gilbert.Bivalued.ports_of_cover
#print axioms Gilbert.Bivalued.reduction_value
#print axioms Gilbert.Bivalued.reduction_value_strip
#print axioms Gilbert.Bivalued.small_gadgets
#print axioms Gilbert.Bivalued.gadget_L4
#print axioms Gilbert.Bivalued.gadget_L5
#print axioms Gilbert.Bivalued.gadget_L3_MR
#print axioms Gilbert.Bivalued.gadget_L3_IOMR
#print axioms Gilbert.Bivalued.gadget_L2_MR
#print axioms Gilbert.Bivalued.UL_R1
#print axioms Gilbert.Bivalued.UL_R2
#print axioms Gilbert.Boundary.extend
#print axioms Gilbert.Boundary.strict_min
#print axioms Gilbert.Boundary.group_bound
#print axioms Gilbert.Boundary.one_per_item
#print axioms Gilbert.Boundary.rails
#print axioms Gilbert.Cut.IOMRFeasible.mr
#print axioms Gilbert.Cut.rho_symm
#print axioms Gilbert.Cut.rho_triangle
#print axioms Gilbert.Cut.R_coe
#print axioms Gilbert.Cut.R_top
#print axioms Gilbert.Cut.R_mono
#print axioms Gilbert.Cut.R_add
#print axioms Gilbert.Cut.newWt_walk
#print axioms Gilbert.Cut.edist_eq_one
#print axioms Gilbert.Cut.iomr_of_cut
#print axioms Gilbert.Cut.cut_of_mr
#print axioms Gilbert.Cut.reduction
#print axioms Gilbert.CliqueBits.work_bound
#print axioms Gilbert.CliqueBits.query
#print axioms Gilbert.CliqueCut.A_big
#print axioms Gilbert.CliqueCut.two_le_len
#print axioms Gilbert.CliqueCut.pot_hard
#print axioms Gilbert.CliqueCut.cut_of_clique
#print axioms Gilbert.CliqueCut.R.mono
#print axioms Gilbert.CliqueCut.R.step
#print axioms Gilbert.CliqueCut.R.hard
#print axioms Gilbert.CliqueCut.R.chain
#print axioms Gilbert.CliqueCut.start_reach
#print axioms Gilbert.CliqueCut.cut_first
#print axioms Gilbert.CliqueCut.cut_second
#print axioms Gilbert.CliqueCut.select
#print axioms Gilbert.CliqueCut.clique_of_cut
#print axioms Gilbert.CliqueCut.clique_iff_cut
#print axioms Gilbert.CliqueCut.clique_iff_metric_repair
#print axioms Gilbert.CliqueDriver.matches_graph
#print axioms Gilbert.CliqueDriver.fpt_bound
#print axioms Gilbert.CliqueDriver.branch_ok
#print axioms Gilbert.CliqueDriver.solves
#print axioms Gilbert.CliqueDriver.transfer
#print axioms Gilbert.CliqueMatrix.hard_all
#print axioms Gilbert.CliqueMatrix.live_iff
#print axioms Gilbert.CliqueMatrix.cell_iff
#print axioms Gilbert.CliqueMatrix.lookup
#print axioms Gilbert.CliqueMatrix.matrix_size
#print axioms Gilbert.CliqueOutput.writes
#print axioms Gilbert.CliqueOutput.transfer
#print axioms Gilbert.CliqueTransfer.only_k
#print axioms Gilbert.CliqueTransfer.input_n
#print axioms Gilbert.CliqueTransfer.plus
#print axioms Gilbert.CliqueTransfer.times
#print axioms Gilbert.CliqueTransfer.power
#print axioms Gilbert.CliqueTransfer.slot_bound
#print axioms Gilbert.CliqueTransfer.size_bound
#print axioms Gilbert.CliqueTransfer.fpt
#print axioms Gilbert.CliqueTransfer.count
#print axioms Gilbert.CliqueTransfer.query
#print axioms Gilbert.CommonRoute.along
#print axioms Gilbert.CommonRoute.transfer
#print axioms Gilbert.CommonRoute.common_route
#print axioms Gilbert.CommonRoute.key_lt
#print axioms Gilbert.CommonRoute.ordinary_increment
#print axioms Gilbert.CompactRows.represents
#print axioms Gilbert.CompactRows.separated
#print axioms Gilbert.CompactRows.length_eq
#print axioms Gilbert.ConnectorCount.two
#print axioms Gilbert.ConnectorCount.second
#print axioms Gilbert.ConnectorCount.enough
#print axioms Gilbert.ConnectorCount.projected
#print axioms Gilbert.ConnectorCount.single_strip
#print axioms Gilbert.ConnectorCount.ports
#print axioms Gilbert.DPWork.flat_limit
#print axioms Gilbert.DPWork.put_bound
#print axioms Gilbert.DPWork.test_bound
#print axioms Gilbert.DPWork.raw_bound
#print axioms Gilbert.DPWork.bounded
#print axioms Gilbert.DPWork.layer_cost
#print axioms Gilbert.DPWork.here
#print axioms Gilbert.DPWork.total
#print axioms Gilbert.Deficit.excess
#print axioms Gilbert.Deficit.deficit_one
#print axioms Gilbert.Deficit.project
#print axioms Gilbert.DemandBits.costs
#print axioms Gilbert.DemandBits.transfer
#print axioms Gilbert.DemandCost.small
#print axioms Gilbert.DemandCost.computed
#print axioms Gilbert.DemandCost.arcs
#print axioms Gilbert.DemandCost.price
#print axioms Gilbert.DemandDriver.equivalence
#print axioms Gilbert.DemandDriver.transfer
#print axioms Gilbert.DemandGraph.symmetric
#print axioms Gilbert.DemandGraph.positive
#print axioms Gilbert.DemandGraph.unit_deficit
#print axioms Gilbert.DemandGraph.tight_base
#print axioms Gilbert.DemandGraph.private_eq
#print axioms Gilbert.DemandGraph.repair_of_cut
#print axioms Gilbert.DemandMatrix.count_eq
#print axioms Gilbert.DemandMatrix.all
#print axioms Gilbert.DemandMatrix.value
#print axioms Gilbert.DemandMatrix.entry
#print axioms Gilbert.DemandMatrix.matrix_size
#print axioms Gilbert.DemandProjection.base_size
#print axioms Gilbert.DemandProjection.unused
#print axioms Gilbert.DemandProjection.monotone_path
#print axioms Gilbert.DemandProjection.small_cut
#print axioms Gilbert.DemandProjection.all_cut
#print axioms Gilbert.DemandProjection.projection
#print axioms Gilbert.DemandProjection.reduction
#print axioms Gilbert.DemandThreshold.dominates
#print axioms Gilbert.DemandThreshold.cost
#print axioms Gilbert.DemandThreshold.quantitative
#print axioms Gilbert.Disconnected.same_walk
#print axioms Gilbert.Disconnected.bridge
#print axioms Gilbert.DisjointTraces.mixed_run
#print axioms Gilbert.DisjointTraces.demand_run
#print axioms Gilbert.DisjointTraces.opposite
#print axioms Gilbert.DisjointTraces.corrected
#print axioms Gilbert.ERBits.flip_twice
#print axioms Gilbert.ERBits.positive
#print axioms Gilbert.ERBits.coin
#print axioms Gilbert.ERBits.paired
#print axioms Gilbert.ERBits.mass
#print axioms Gilbert.ERClosure.seeds
#print axioms Gilbert.ERClosure.increasing
#print axioms Gilbert.ERClosure.closed_size
#print axioms Gilbert.ERClosure.stable
#print axioms Gilbert.ERClosure.spread
#print axioms Gilbert.ERClosure.lower
#print axioms Gilbert.ERClosure.contained
#print axioms Gilbert.ERClosure.step
#print axioms Gilbert.ERClosure.intermediate
#print axioms Gilbert.ERCombine.both
#print axioms Gilbert.ERCombine.pass
#print axioms Gilbert.ERCombine.pairs
#print axioms Gilbert.ERComplete.heights
#print axioms Gilbert.ERComplete.diam
#print axioms Gilbert.ERComplete.far_pairs
#print axioms Gilbert.ERComplete.sparse
#print axioms Gilbert.ERCounts.push
#print axioms Gilbert.ERCounts.effects
#print axioms Gilbert.ERCouple.nn
#print axioms Gilbert.ERCouple.nested
#print axioms Gilbert.ERCouple.marginal
#print axioms Gilbert.ERCouple.indicator
#print axioms Gilbert.ERCouple.retain
#print axioms Gilbert.ERCouple.absent
#print axioms Gilbert.ERExpansion.rate
#print axioms Gilbert.ERExpansion.witness
#print axioms Gilbert.ERExpansion.missing_count
#print axioms Gilbert.ERExpansion.numerical
#print axioms Gilbert.ERExpansion.failure
#print axioms Gilbert.ERExponent.log_bound
#print axioms Gilbert.ERExponent.exponent
#print axioms Gilbert.ERExponent.concentration
#print axioms Gilbert.ERFinal.from_counts
#print axioms Gilbert.ERForest.inc
#print axioms Gilbert.ERForest.one
#print axioms Gilbert.ERForest.edge_subset
#print axioms Gilbert.ERForest.mono
#print axioms Gilbert.ERForest.edge_choice
#print axioms Gilbert.ERForest.forest
#print axioms Gilbert.ERFrontier.seen_iff
#print axioms Gilbert.ERFrontier.layer_eq
#print axioms Gilbert.ERFrontier.base
#print axioms Gilbert.ERFrontier.previous
#print axioms Gilbert.ERFrontier.expand
#print axioms Gilbert.ERFrontier.adjacent
#print axioms Gilbert.ERFrontier.preserve
#print axioms Gilbert.ERFrontier.free
#print axioms Gilbert.ERGeometry.lift
#print axioms Gilbert.ERGeometry.same
#print axioms Gilbert.ERGeometry.embeds
#print axioms Gilbert.ERGeometry.large
#print axioms Gilbert.ERGeometry.far_bound
#print axioms Gilbert.ERGrowth.first
#print axioms Gilbert.ERGrowth.reaches
#print axioms Gilbert.ERGrowth.union_bound
#print axioms Gilbert.ERGrowth.finite
#print axioms Gilbert.ERGrowth.whp
#print axioms Gilbert.ERLarge.finite
#print axioms Gilbert.ERLarge.vanish
#print axioms Gilbert.ERLarge.linear
#print axioms Gilbert.ERLaw.adj_bit
#print axioms Gilbert.ERLaw.nn
#print axioms Gilbert.ERLaw.norm
#print axioms Gilbert.ERLaw.exact_parameter
#print axioms Gilbert.ERLaw.largest
#print axioms Gilbert.ERLaw.giant_max
#print axioms Gilbert.ERLaw.probability
#print axioms Gilbert.ERMeet.reach
#print axioms Gilbert.ERMeet.finite
#print axioms Gilbert.ERMeet.meeting
#print axioms Gilbert.ERMeet.layer_large
#print axioms Gilbert.ERPaths.geodesic
#print axioms Gilbert.ERPaths.exists_system
#print axioms Gilbert.ERPaths.average
#print axioms Gilbert.ERReady.eventual
#print axioms Gilbert.ERScale.typical
#print axioms Gilbert.ERScale.uniform
#print axioms Gilbert.ERScale.decay
#print axioms Gilbert.ERScale.dominate
#print axioms Gilbert.ERSlowRoots.per
#print axioms Gilbert.ERSlowRoots.average
#print axioms Gilbert.ERSlowRoots.mark
#print axioms Gilbert.ERSlowRoots.few
#print axioms Gilbert.ERSlowRoots.all
#print axioms Gilbert.ERTilt.formula
#print axioms Gilbert.ERTilt.lower
#print axioms Gilbert.ERTilt.tail
#print axioms Gilbert.ERTransfer.together
#print axioms Gilbert.ERTransfer.markov
#print axioms Gilbert.ERTransfer.reduction
#print axioms Gilbert.ERTravel.growth_lower
#print axioms Gilbert.ERTravel.big_layer
#print axioms Gilbert.ERTravel.travel
#print axioms Gilbert.ERTrials.ordered
#print axioms Gilbert.ERTrials.size
#print axioms Gilbert.ERTrials.enough
#print axioms Gilbert.ERWires.many
#print axioms Gilbert.ERWires.missing
#print axioms Gilbert.ERWires.untouched
#print axioms Gilbert.ERWires.disconnected
#print axioms Gilbert.ERWitness.row
#print axioms Gilbert.ERWitness.col
#print axioms Gilbert.ERWitness.comparison
#print axioms Gilbert.EndpointSize.zero
#print axioms Gilbert.EndpointSize.nat
#print axioms Gilbert.EndpointSize.mono
#print axioms Gilbert.EndpointSize.max_size
#print axioms Gilbert.EndpointSize.min_size
#print axioms Gilbert.EndpointSize.plus
#print axioms Gilbert.EndpointSize.minus
#print axioms Gilbert.EndpointSize.series
#print axioms Gilbert.EndpointSize.meet_iff
#print axioms Gilbert.EndpointSize.parallel
#print axioms Gilbert.EndpointSize.normalization
#print axioms Gilbert.ExecutableBounds.lower_size
#print axioms Gilbert.ExecutableBounds.result
#print axioms Gilbert.ExecutableBounds.solve
#print axioms Gilbert.ball_mono
#print axioms Gilbert.ball_step
#print axioms Gilbert.growth_small
#print axioms Gilbert.growth_large
#print axioms Gilbert.abs_sub_eq_count
#print axioms Gilbert.concentration
#print axioms Gilbert.fp_le_const
#print axioms Gilbert.expander_avgFp_le
#print axioms Gilbert.Fat.color_count
#print axioms Gilbert.Fat.side_split
#print axioms Gilbert.Fat.MinsizeLE.near
#print axioms Gilbert.Fat.SlimLE.near
#print axioms Gilbert.Fat.ball_le
#print axioms Gilbert.Fat.nbhd_le
#print axioms Gilbert.Fat.class_le
#print axioms Gilbert.Fat.near_count
#print axioms Gilbert.Fat.thin_fraction
#print axioms Gilbert.FiniteLadder.finite
#print axioms Gilbert.FiniteLadder.stays
#print axioms Gilbert.FiniteLadder.fixed
#print axioms Gilbert.FiniteLadder.fold_adj
#print axioms Gilbert.FiniteLadder.inverse
#print axioms Gilbert.FiniteLadder.distinct
#print axioms Gilbert.FiniteLadder.reach
#print axioms Gilbert.FiniteLadder.connected
#print axioms Gilbert.FiniteLadder.isometry
#print axioms Gilbert.FiniteLadder.side_iff
#print axioms Gilbert.FiniteLadder.cover_side
#print axioms Gilbert.FiniteLadder.exists_triangle
#print axioms Gilbert.FiniteLadder.slim_bound
#print axioms Gilbert.FiniteLadder.ratio
#print axioms Gilbert.FiniteLadder.finite_obstruction
#print axioms Gilbert.FiniteLadder.uniform_expanders
#print axioms Gilbert.FiniteReduction.transfer
#print axioms Gilbert.FiniteReduction.trim_id
#print axioms Gilbert.FiniteReduction.inverse
#print axioms Gilbert.FiniteReduction.finite_cut
#print axioms Gilbert.FiniteReduction.finite_reduction
#print axioms Gilbert.top_twice
#print axioms Gilbert.defect_perturb
#print axioms Gilbert.fp_le_six
#print axioms Gilbert.sum_six
#print axioms Gilbert.avgFp_le_three_avgErr
#print axioms Gilbert.FreeLeaf.empty_iff
#print axioms Gilbert.FreeLeaf.free
#print axioms Gilbert.GiantLimit.half_lower
#print axioms Gilbert.GiantLimit.transfer
#print axioms Gilbert.GiantLimit.whp_mono
#print axioms Gilbert.GiantLimit.limit
#print axioms Gilbert.Glue.s_A
#print axioms Gilbert.Glue.s_B
#print axioms Gilbert.Glue.s_tri
#print axioms Gilbert.Glue.s_symm
#print axioms Gilbert.Glue.glue_same
#print axioms Gilbert.Glue.glue_le
#print axioms Gilbert.Glue.glue_cases
#print axioms Gilbert.Glue.side3
#print axioms Gilbert.Glue.side_k
#print axioms Gilbert.Glue.tri_kk
#print axioms Gilbert.Glue.glue_tri
#print axioms Gilbert.Glue.glue_PM
#print axioms Gilbert.GraphDecision.read_edge
#print axioms Gilbert.GraphDecision.cost_eq
#print axioms Gilbert.GraphDecision.bridge
#print axioms Gilbert.GraphDecision.graph_decision
#print axioms Gilbert.GreedyCost.key_bound
#print axioms Gilbert.GreedyCost.traverse
#print axioms Gilbert.GreedyCost.measured_ok
#print axioms Gilbert.GreedyFamily.path_iff
#print axioms Gilbert.GreedyFamily.live_iff
#print axioms Gilbert.GreedyFamily.paths_card
#print axioms Gilbert.GreedyFamily.block_iff
#print axioms Gilbert.GreedyFamily.gate_load
#print axioms Gilbert.GreedyFamily.paths_total
#print axioms Gilbert.GreedyFamily.two_branches
#print axioms Gilbert.GreedyFamily.branch_lt
#print axioms Gilbert.GreedyFamily.best
#print axioms Gilbert.GreedyFamily.remainder
#print axioms Gilbert.GreedyFamily.nonempty
#print axioms Gilbert.GreedyFamily.greedy
#print axioms Gilbert.GreedyFamily.optimum
#print axioms Gilbert.GreedyFamily.unbounded
#print axioms Gilbert.GreedyWidth.found
#print axioms Gilbert.GreedyWidth.picked
#print axioms Gilbert.GreedyWidth.compiled
#print axioms Gilbert.IntegerBands.valid_iff
#print axioms Gilbert.IntegerBands.cross_iff
#print axioms Gilbert.IntegerBands.union_spec
#print axioms Gilbert.IntegerBands.both_spec
#print axioms Gilbert.IntegerBands.join_spec
#print axioms Gilbert.IntegerBands.cons
#print axioms Gilbert.IntegerBands.normal_cons
#print axioms Gilbert.IntegerBands.put_ok
#print axioms Gilbert.IntegerBands.tidy_ok
#print axioms Gilbert.IntegerDP.lookup
#print axioms Gilbert.IntegerDP.raw_iff
#print axioms Gilbert.IntegerDP.parallel
#print axioms Gilbert.IntegerDP.series
#print axioms Gilbert.IntegerDP.single
#print axioms Gilbert.IntegerDP.implements
#print axioms Gilbert.IntervalCharge.Ticket.eqCost
#print axioms Gilbert.IntervalCharge.Ticket.hit
#print axioms Gilbert.IntervalCharge.triMax
#print axioms Gilbert.IntervalCharge.Ticket.minChild
#print axioms Gilbert.IntervalCharge.collision
#print axioms Gilbert.IntervalCharge.join_symm
#print axioms Gilbert.IntervalCharge.join_trans
#print axioms Gilbert.IntervalCharge.start_mem
#print axioms Gilbert.IntervalCharge.count_by_charge
#print axioms Gilbert.IntervalCharge.left_spec
#print axioms Gilbert.IntervalCharge.parallel_count
#print axioms Gilbert.IntervalCharge.region_self
#print axioms Gilbert.IntervalCharge.charge_unique
#print axioms Gilbert.IntervalCharge.make_charge
#print axioms Gilbert.IntervalCharge.tri_swap
#print axioms Gilbert.IntervalCharge.series_count
#print axioms Gilbert.IntervalCharge.endpoints
#print axioms Gilbert.IntervalExistence.good_of_mem
#print axioms Gilbert.IntervalExistence.one
#print axioms Gilbert.IntervalExistence.transport
#print axioms Gilbert.IntervalExistence.family
#print axioms Gilbert.IntervalExistence.intersect
#print axioms Gilbert.IntervalExistence.star_iff
#print axioms Gilbert.IntervalExistence.series
#print axioms Gilbert.IntervalExistence.starts
#print axioms Gilbert.IntervalProgram.clean_ok
#print axioms Gilbert.IntervalProgram.combine_iff
#print axioms Gilbert.IntervalProgram.ready
#print axioms Gilbert.IntervalProgram.more
#print axioms Gilbert.IntervalProgram.leaf
#print axioms Gilbert.IntervalProgram.blank
#print axioms Gilbert.IntervalProgram.par
#print axioms Gilbert.IntervalProgram.ser
#print axioms Gilbert.IntervalTables.series_iff
#print axioms Gilbert.IntervalTables.count_window
#print axioms Gilbert.IntervalTables.B_eq
#print axioms Gilbert.IntervalTables.parallel_bound
#print axioms Gilbert.IntervalWork.one_layer
#print axioms Gilbert.IntervalWork.add_scans
#print axioms Gilbert.IntervalWork.budget
#print axioms Gilbert.IntervalWork.polynomial
#print axioms Gilbert.JointExtremum.extremal
#print axioms Gilbert.JointExtremum.lemma_two
#print axioms Gilbert.JointLemma.switches
#print axioms Gilbert.JointOrigins.third
#print axioms Gilbert.JointOrigins.first
#print axioms Gilbert.JointOrigins.oldD
#print axioms Gilbert.JointOrigins.oldR
#print axioms Gilbert.JointRun.slots
#print axioms Gilbert.JointRun.motion_succ
#print axioms Gilbert.JointRun.step
#print axioms Gilbert.JointRun.bounds
#print axioms Gilbert.JointRun.expires
#print axioms Gilbert.JointRun.cap
#print axioms Gilbert.JointStrict.near
#print axioms Gilbert.JointStrict.dist
#print axioms Gilbert.JointStrict.still
#print axioms Gilbert.JointStrict.upper
#print axioms Gilbert.JointStrict.demand
#print axioms Gilbert.JointThreshold.at_zero
#print axioms Gilbert.JointThreshold.advance_left
#print axioms Gilbert.JointThreshold.threshold
#print axioms Gilbert.JointWord.two
#print axioms Gilbert.JointWord.word
#print axioms Gilbert.JointWord.centers
#print axioms Gilbert.Ladder.dist_eq_of_potential
#print axioms Gilbert.Ladder.phi_spec
#print axioms Gilbert.Ladder.dist_pt
#print axioms Gilbert.Ladder.pt_injective
#print axioms Gilbert.Ladder.btw_of_mem
#print axioms Gilbert.Ladder.btw_inj
#print axioms Gilbert.Ladder.mem_of_btw
#print axioms Gilbert.Ladder.dist_rung
#print axioms Gilbert.Ladder.cover
#print axioms Gilbert.Ladder.sb_rot
#print axioms Gilbert.Ladder.slim_le
#print axioms Gilbert.Ladder.sum_sb
#print axioms Gilbert.Ladder.total_slim
#print axioms Gilbert.Ladder.quad
#print axioms Gilbert.Ladder.total_err
#print axioms Gilbert.Ladder.err_ge_slim
#print axioms Gilbert.LightPaths.light_sum
#print axioms Gilbert.LightPaths.dichotomy
#print axioms Gilbert.LightPaths.light_test
#print axioms Gilbert.LightPaths.trivial_repair
#print axioms Gilbert.ListWork.scan_bound
#print axioms Gilbert.ListWork.bound
#print axioms Gilbert.ListWork.extra
#print axioms Gilbert.MRPseudo.wt_nonneg
#print axioms Gilbert.MRPseudo.bdd
#print axioms Gilbert.MRPseudo.spd_le
#print axioms Gilbert.MRPseudo.le_spd
#print axioms Gilbert.MRPseudo.wt_append
#print axioms Gilbert.MRPseudo.wt_reverse
#print axioms Gilbert.MRPseudo.spd_PM
#print axioms Gilbert.MRPseudo.spd_edge
#print axioms Gilbert.MRPseudo.fl_PM
#print axioms Gilbert.MRPseudo.fl_symm
#print axioms Gilbert.MRPseudo.fl_le_wt
#print axioms Gilbert.MRPseudo.mr_iff_pm
#print axioms Gilbert.MergeIntervals.check
#print axioms Gilbert.MergeIntervals.union_iff
#print axioms Gilbert.MergeIntervals.shrinks
#print axioms Gilbert.MergeIntervals.terminates
#print axioms Gilbert.MergeIntervals.normalized
#print axioms Gilbert.MergeIntervals.left_mem
#print axioms Gilbert.MergeIntervals.earlier
#print axioms Gilbert.MergeIntervals.canonical
#print axioms Gilbert.MergeIntervals.rows
#print axioms Gilbert.Metered.complete
#print axioms Gilbert.MetricBridge.walk_nonneg
#print axioms Gilbert.MetricBridge.extension
#print axioms Gilbert.MetricBridge.restrict_pm
#print axioms Gilbert.MetricBridge.consistent_iff
#print axioms Gilbert.MetricBridge.floor_metric
#print axioms Gilbert.MetricBridge.floor_fixed
#print axioms Gilbert.MulticutTransfer.size
#print axioms Gilbert.MulticutTransfer.transfer
#print axioms Gilbert.Network.table_bound
#print axioms Gilbert.Network.parameter_bound
#print axioms Gilbert.Network.active_src
#print axioms Gilbert.Network.active_dst
#print axioms Gilbert.Network.active_of_adj
#print axioms Gilbert.Network.edgeCode_inj
#print axioms Gilbert.Network.finite_active
#print axioms Gilbert.Network.finite_repair_support
#print axioms Gilbert.OffsetCount.best_unique
#print axioms Gilbert.OffsetCount.best_function
#print axioms Gilbert.OffsetCount.profile_count
#print axioms Gilbert.OptimalBudget.full
#print axioms Gilbert.OptimalBudget.monotone
#print axioms Gilbert.OptimalBudget.optimal
#print axioms Gilbert.OrdinaryClique.sound
#print axioms Gilbert.OrdinaryClique.complete
#print axioms Gilbert.OrdinaryClique.encode_iff
#print axioms Gilbert.OrdinaryClique.reduce
#print axioms Gilbert.OrdinaryClique.edgeless
#print axioms Gilbert.Outer.R_twice
#print axioms Gilbert.Outer.antichain_card
#print axioms Gilbert.PathThree.disjointDistance
#print axioms Gilbert.PathThree.disjointDemand
#print axioms Gilbert.PathThree.jointBeforeExpiry
#print axioms Gilbert.PathThree.expiryTest
#print axioms Gilbert.PlaneBasis.nonedge
#print axioms Gilbert.PlaneBasis.span_eq
#print axioms Gilbert.PlaneBasis.basis
#print axioms Gilbert.PlaneBasis.planar_reduction
#print axioms Gilbert.PlaneChecks.used
#print axioms Gilbert.PlaneChecks.empty
#print axioms Gilbert.PlaneChecks.strand_add
#print axioms Gilbert.PlaneChecks.border_add
#print axioms Gilbert.PlaneChecks.lift_add
#print axioms Gilbert.PlaneChecks.linear
#print axioms Gilbert.PlaneColumns.delta
#print axioms Gilbert.PlaneColumns.side_key
#print axioms Gilbert.PlaneColumns.short_key
#print axioms Gilbert.PlaneColumns.strand_key
#print axioms Gilbert.PlaneColumns.strand_unique
#print axioms Gilbert.PlaneColumns.rim_origin
#print axioms Gilbert.PlaneColumns.rim_unique
#print axioms Gilbert.PlaneColumns.ascend_eq
#print axioms Gilbert.PlaneEuler.invol
#print axioms Gilbert.PlaneEuler.combine
#print axioms Gilbert.PlaneEuler.grad_ok
#print axioms Gilbert.PlaneEuler.grad_zero
#print axioms Gilbert.PlaneEuler.spike
#print axioms Gilbert.PlaneEuler.pair
#print axioms Gilbert.PlaneEuler.path
#print axioms Gilbert.PlaneEuler.prescribe
#print axioms Gilbert.PlaneEuler.separate
#print axioms Gilbert.PlaneEuler.unique
#print axioms Gilbert.PlaneEuler.exactness
#print axioms Gilbert.PlaneEuler.reduction
#print axioms Gilbert.PlaneJoin.collapse
#print axioms Gilbert.PlaneJoin.split_mid
#print axioms Gilbert.PlaneJoin.decompose
#print axioms Gilbert.PlaneJoin.local_iff
#print axioms Gilbert.PlaneKernel.link
#print axioms Gilbert.PlaneKernel.blank
#print axioms Gilbert.PlaneKernel.strip_formula
#print axioms Gilbert.PlaneKernel.symmetric
#print axioms Gilbert.PlaneKernel.face
#print axioms Gilbert.PlaneKernel.assemble
#print axioms Gilbert.PlaneKernel.kernel
#print axioms Gilbert.PlaneMatrix.forward
#print axioms Gilbert.PlaneMatrix.reverse
#print axioms Gilbert.PlaneMatrix.represents
#print axioms Gilbert.PlaneMatrix.cost
#print axioms Gilbert.PlaneMatrix.transfer
#print axioms Gilbert.PlaneParity.twice
#print axioms Gilbert.PlaneParity.cancel
#print axioms Gilbert.PlaneParity.sandwich
#print axioms Gilbert.PlaneParity.same
#print axioms Gilbert.PlaneParity.position
#print axioms Gilbert.PlaneParity.corner
#print axioms Gilbert.PlaneParity.back
#print axioms Gilbert.PlaneParity.add_check
#print axioms Gilbert.PlaneParity.zero_shift
#print axioms Gilbert.PlaneRim.steps
#print axioms Gilbert.PlaneRim.full
#print axioms Gilbert.PlaneRim.scarce
#print axioms Gilbert.PlaneRim.disjoint
#print axioms Gilbert.PlaneRim.unique
#print axioms Gilbert.PlaneRim.next_cast
#print axioms Gilbert.PlaneRim.edge
#print axioms Gilbert.PlaneSparse.around_used
#print axioms Gilbert.PlaneSparse.only
#print axioms Gilbert.PlaneSparse.seen_rim
#print axioms Gilbert.PlaneSparse.nz
#print axioms Gilbert.PlaneSparse.classified
#print axioms Gilbert.PlaneSparse.certificate
#print axioms Gilbert.PlaneSparse.two_basis
#print axioms Gilbert.PositiveReduction.positive_iff
#print axioms Gilbert.PositiveReduction.positive_reduction
#print axioms Gilbert.PrefixPruning.equal
#print axioms Gilbert.PrefixPruning.best_of_mem
#print axioms Gilbert.PrefixPruning.monotone
#print axioms Gilbert.PrefixPruning.prefixes
#print axioms Gilbert.ProfileCount.series
#print axioms Gilbert.ProfileCount.injective_score
#print axioms Gilbert.ProfileCount.charge
#print axioms Gilbert.ProfileSemantics.third
#print axioms Gilbert.ProfileSemantics.upper
#print axioms Gilbert.ProfileSemantics.lower
#print axioms Gilbert.ProfileSemantics.three
#print axioms Gilbert.ProfileSemantics.stationary
#print axioms Gilbert.ProfileSemantics.slide
#print axioms Gilbert.Q5.wt_ge
#print axioms Gilbert.Q5.tight_of_eq
#print axioms Gilbert.Q5.broken_classification
#print axioms Gilbert.Q5.hit_of_multicut
#print axioms Gilbert.Q5.multicut_of_hit
#print axioms Gilbert.RailBags.unique
#print axioms Gilbert.RailBags.spine_size
#print axioms Gilbert.RailBags.path_size
#print axioms Gilbert.RailBags.backbone
#print axioms Gilbert.RailBags.interval
#print axioms Gilbert.RailCoordinates.metric
#print axioms Gilbert.RailCoordinates.along
#print axioms Gilbert.RailCoordinates.across
#print axioms Gilbert.RailCoordinates.halves
#print axioms Gilbert.RailCoordinates.increment
#print axioms Gilbert.RailCoordinates.vertical
#print axioms Gilbert.RailCoordinates.triangle
#print axioms Gilbert.RailCoordinates.spread
#print axioms Gilbert.RailCycles.forced
#print axioms Gilbert.RailCycles.rail_test
#print axioms Gilbert.RailCycles.partition_iff
#print axioms Gilbert.RailGraph.ne
#print axioms Gilbert.RailGraph.read
#print axioms Gilbert.RailGraph.pos
#print axioms Gilbert.RailGraph.bridge
#print axioms Gilbert.RailGraph.total
#print axioms Gilbert.RailLower.exclusive
#print axioms Gilbert.RailLower.forced
#print axioms Gilbert.RailLower.clean
#print axioms Gilbert.RailLower.other
#print axioms Gilbert.RailLower.sum_rail
#print axioms Gilbert.RailLower.necessity
#print axioms Gilbert.RailReduction.formulation
#print axioms Gilbert.RailReduction.integer
#print axioms Gilbert.RailReduction.reduction
#print axioms Gilbert.RailUpper.exact_length
#print axioms Gilbert.RailUpper.sufficiency
#print axioms Gilbert.RailWidth.pendant
#print axioms Gilbert.RailWidth.cover
#print axioms Gilbert.RailWidth.tree
#print axioms Gilbert.RailWidth.sub
#print axioms Gilbert.RailWidth.chain
#print axioms Gilbert.RankMetric.gap_symm
#print axioms Gilbert.RankMetric.gap_tri
#print axioms Gilbert.RankMetric.pseudometric
#print axioms Gilbert.RankMetric.valid
#print axioms Gilbert.Rebuild.same
#print axioms Gilbert.Rebuild.lifted
#print axioms Gilbert.Rebuild.combine_edits
#print axioms Gilbert.Rebuild.children
#print axioms Gilbert.Rebuild.step
#print axioms Gilbert.Rebuild.leaf
#print axioms Gilbert.Rebuild.works
#print axioms Gilbert.RecoverySize.size
#print axioms Gilbert.RecoverySize.lengths
#print axioms Gilbert.RecoverySize.step
#print axioms Gilbert.RecoverySize.all
#print axioms Gilbert.RecoveryWork.positive
#print axioms Gilbert.RecoveryWork.length
#print axioms Gilbert.RecoveryWork.local_cost
#print axioms Gilbert.RecoveryWork.square
#print axioms Gilbert.RecoveryWork.overhead
#print axioms Gilbert.ReductionSize.length_bound
#print axioms Gilbert.ReductionSize.tag_injective
#print axioms Gilbert.ReductionSize.vertex_count
#print axioms Gilbert.RepairOutput.zero_consistent
#print axioms Gilbert.RepairOutput.from_edits
#print axioms Gilbert.RepairOutput.recover_ok
#print axioms Gilbert.RepairOutput.correct
#print axioms Gilbert.Replacement.all_slots
#print axioms Gilbert.Replacement.pass_step
#print axioms Gilbert.Replacement.shifted
#print axioms Gilbert.Replacement.step
#print axioms Gilbert.SPComplete.minimizer
#print axioms Gilbert.SPComplete.split_cost
#print axioms Gilbert.SPComplete.leaf_cert
#print axioms Gilbert.SPComplete.par_cert
#print axioms Gilbert.SPComplete.ser_cert
#print axioms Gilbert.SPComplete.certified
#print axioms Gilbert.SPComplete.bounded_decision
#print axioms Gilbert.SPExact.cost_append
#print axioms Gilbert.SPExact.cost_congr
#print axioms Gilbert.SPExact.pm_mono
#print axioms Gilbert.SPExact.pm_nonneg
#print axioms Gilbert.SPExact.par_iff
#print axioms Gilbert.SPExact.tri3_PM
#print axioms Gilbert.SPExact.ser_iff
#print axioms Gilbert.SPExact.leaf_iff
#print axioms Gilbert.ScaledLadder.scale_fp
#print axioms Gilbert.ScaledLadder.scale_err
#print axioms Gilbert.ScaledLadder.scale_bounds
#print axioms Gilbert.ScaledLadder.bounded_slim_linear_error
#print axioms Gilbert.SixGraph.distinct
#print axioms Gilbert.SixGraph.read
#print axioms Gilbert.SixGraph.chainVal
#print axioms Gilbert.SixGraph.portVal
#print axioms Gilbert.SixGraph.values
#print axioms Gilbert.SixGraph.cardinality
#print axioms Gilbert.SixLayout.assign
#print axioms Gilbert.SixLayout.size
#print axioms Gilbert.SixLayout.subcubic
#print axioms Gilbert.SixLocal.up_range
#print axioms Gilbert.SixLocal.rise
#print axioms Gilbert.SixLocal.neutral
#print axioms Gilbert.SixLocal.internal
#print axioms Gilbert.SixLower.shortcut
#print axioms Gilbert.SixLower.local_charge
#print axioms Gilbert.SixLower.strip_charge
#print axioms Gilbert.SixPotential.bounded
#print axioms Gilbert.SixPotential.distance
#print axioms Gilbert.SixPotential.heavy_path
#print axioms Gilbert.SixPotential.on_graph
#print axioms Gilbert.SixReduction.reduction
#print axioms Gilbert.SixSide.diff
#print axioms Gilbert.SixSide.arm_bounds
#print axioms Gilbert.SixSide.arm_ok
#print axioms Gilbert.SixSide.invert
#print axioms Gilbert.SixSide.cover_choice
#print axioms Gilbert.SixSite.proper
#print axioms Gilbert.SixSite.different
#print axioms Gilbert.SixSite.spike_bound
#print axioms Gilbert.SixSite.slope
#print axioms Gilbert.SixSite.local_forces
#print axioms Gilbert.SixSite.strip_forces
#print axioms Gilbert.SixStrip.combine
#print axioms Gilbert.SixStrip.spanning
#print axioms Gilbert.SixTags.port
#print axioms Gilbert.SixTags.private_edge
#print axioms Gilbert.SixTags.target
#print axioms Gilbert.SixTags.within
#print axioms Gilbert.SixTags.count
#print axioms Gilbert.SlideExact.exact_tests
#print axioms Gilbert.SlideExact.kept_pair
#print axioms Gilbert.SlideExact.removed_pair
#print axioms Gilbert.SlideExact.kept
#print axioms Gilbert.SlideExact.removed
#print axioms Gilbert.SlotDecode.undo
#print axioms Gilbert.SlotDecode.undo_name
#print axioms Gilbert.SlotDecode.exact_slot
#print axioms Gilbert.SlotDecode.inspect_iff
#print axioms Gilbert.SlotDecode.builds
#print axioms Gilbert.SphereDecay.one
#print axioms Gilbert.SphereDecay.ball
#print axioms Gilbert.SphereDecay.convolution
#print axioms Gilbert.SphereDecay.decay
#print axioms Gilbert.SphereDecay.estimate
#print axioms Gilbert.StripAssembly.lower
#print axioms Gilbert.StripAssembly.attain
#print axioms Gilbert.StripAssembly.sum_fee
#print axioms Gilbert.StripAssembly.assembly
#print axioms Gilbert.Suffix.replay
#print axioms Gilbert.Suffix.residual_step
#print axioms Gilbert.Suffix.residual_expires
#print axioms Gilbert.Suffix.strict_after_expiry
#print axioms Gilbert.SupportWalk.envelope
#print axioms Gilbert.SupportWalk.needed
#print axioms Gilbert.SupportWalk.criterion
#print axioms Gilbert.SwapBound.step_invariant
#print axioms Gilbert.SwapBound.mixed_bound
#print axioms Gilbert.SwapBound.after_swap
#print axioms Gilbert.SwapBound.two_demands
#print axioms Gilbert.SwapBound.same_sign
#print axioms Gilbert.SwapBound.counterexample
#print axioms Gilbert.TableBounds.put_limited
#print axioms Gilbert.TableBounds.tidy_limited
#print axioms Gilbert.TableBounds.combine_limit
#print axioms Gilbert.TableBounds.leaf_limit
#print axioms Gilbert.TableBounds.endpoints
#print axioms Gilbert.TableBounds.bounds
#print axioms Gilbert.TableWork.totals
#print axioms Gilbert.TableWork.pair_attempts
#print axioms Gilbert.TaggedNet.project
#print axioms Gilbert.TaggedNet.unchanged
#print axioms Gilbert.TaggedNet.grown
#print axioms Gilbert.TaggedProof.realizes
#print axioms Gilbert.TraceBudget.same
#print axioms Gilbert.TraceBudget.repeat_kind
#print axioms Gilbert.TraceBudget.collide
#print axioms Gilbert.TraceBudget.fifteen
#print axioms Gilbert.TraceCaps.single_slots
#print axioms Gilbert.TraceCaps.right_slots
#print axioms Gilbert.TraceCaps.swap_slots
#print axioms Gilbert.TraceCaps.stay_slot
#print axioms Gilbert.TraceCaps.mixed_cap
#print axioms Gilbert.TraceCaps.demand_cap
#print axioms Gilbert.TraceCaps.distance_cap
#print axioms Gilbert.TraceGap.hit
#print axioms Gilbert.TraceGap.gap
#print axioms Gilbert.TraceGap.rules
#print axioms Gilbert.TraceGap.pair
#print axioms Gilbert.TraceLink.cap_of_eq
#print axioms Gilbert.TraceLink.quiet
#print axioms Gilbert.TraceLink.mixed
#print axioms Gilbert.TraceLink.demands
#print axioms Gilbert.TraceLink.distances
#print axioms Gilbert.TraceTail.tail
#print axioms Gilbert.TraceTail.last_pair
#print axioms Gilbert.TreeSolver.test
#print axioms Gilbert.TreeSolver.correct
#print axioms Gilbert.TriangleMeans.first
#print axioms Gilbert.TriangleMeans.last
#print axioms Gilbert.TriangleMeans.half_side
#print axioms Gilbert.TriangleMeans.half
#print axioms Gilbert.TriangleMeans.half_real
#print axioms Gilbert.TriangleMeans.mean_of_fraction
#print axioms Gilbert.TriangleMeans.lower
#print axioms Gilbert.TriangleMeans.upper
#print axioms Gilbert.WidthDecision.endpoints
#print axioms Gilbert.WidthDecision.merge
#print axioms Gilbert.WidthDecision.assemble
#print axioms Gilbert.WidthDecision.decision
#print axioms Gilbert.WidthProgram.record_bound
#print axioms Gilbert.WidthProgram.compile_plan
#print axioms Gilbert.WidthProgram.evaluator
#print axioms Gilbert.WidthTwo.ends
#print axioms Gilbert.WidthTwo.inside
#print axioms Gilbert.WidthTwo.incident
#print axioms Gilbert.WidthTwo.fresh_dis
#print axioms Gilbert.WidthTwo.sprout
#print axioms Gilbert.WidthTwo.expand
#print axioms Gilbert.WidthTwo.find_pair
#print axioms Gilbert.WidthTwo.completion

-- Q1 selected theorem statements
#check Gilbert.PlaneEuler.reduction
#check Gilbert.PlaneMatrix.transfer
#check Gilbert.PlaneBasis.planar_reduction
#check Gilbert.PlaneSparse.certificate
#check Gilbert.PlaneBasis.basis
#check Gilbert.SixLayout.subcubic
#check Gilbert.SixReduction.reduction
#check Gilbert.SixPotential.on_graph
#check Gilbert.SixLower.local_charge
#check Gilbert.SixLower.strip_charge
#check Gilbert.LightPaths.trivial_repair
#check Gilbert.LightPaths.light_test
#check Gilbert.StripAssembly.assembly
#check Gilbert.Bivalued.reduction_value
#check Gilbert.Bivalued.reduction_value_strip
#check Gilbert.ConnectorCount.single_strip

-- Q2 selected theorem statements
#check Gilbert.TraceGap.pair
#check Gilbert.JointLemma.switches
#check Gilbert.JointWord.centers
#check Gilbert.JointExtremum.lemma_two
#check Gilbert.JointThreshold.threshold
#check Gilbert.JointStrict.demand
#check Gilbert.JointStrict.dist
#check Gilbert.RailReduction.reduction
#check Gilbert.RailGraph.bridge
#check Gilbert.RailLower.necessity
#check Gilbert.RailUpper.sufficiency
#check Gilbert.RailWidth.tree
#check Gilbert.RailWidth.chain
#check Gilbert.ProfileSemantics.upper
#check Gilbert.ProfileSemantics.lower
#check Gilbert.ProfileSemantics.slide
#check Gilbert.PrefixPruning.prefixes
#check Gilbert.RailCycles.partition_iff
#check Gilbert.DisjointTraces.corrected
#check Gilbert.OffsetCount.profile_count

-- Q3 selected theorem statements
#check Gilbert.Metered.complete
#check Gilbert.GreedyCost.measured_ok
#check Gilbert.ListWork.extra
#check Gilbert.RepairOutput.correct
#check Gilbert.ExecutableBounds.solve
#check Gilbert.GreedyWidth.compiled
#check Gilbert.IntegerDP.implements
#check Gilbert.TableBounds.bounds
#check Gilbert.RecoveryWork.overhead
#check Gilbert.RecoverySize.all
#check Gilbert.WidthProgram.evaluator
#check Gilbert.WidthProgram.compile_plan
#check Gilbert.BagDecision.root_test
#check Gilbert.MergeIntervals.rows
#check Gilbert.IntervalWork.polynomial
#check Gilbert.GraphDecision.graph_decision

-- Q4 selected theorem statements
#check Gilbert.BitResults.clique
#check Gilbert.CliqueDriver.transfer
#check Gilbert.CliqueDriver.solves
#check Gilbert.SlotDecode.builds
#check Gilbert.CliqueMatrix.cell_iff
#check Gilbert.CliqueOutput.transfer
#check Gilbert.OrdinaryClique.reduce
#check Gilbert.CliqueTransfer.query
#check Gilbert.CliqueTransfer.fpt
#check Gilbert.PositiveReduction.positive_reduction
#check Gilbert.ReductionSize.vertex_count

-- Q5 selected theorem statements
#check Gilbert.BitResults.cut
#check Gilbert.DemandThreshold.quantitative
#check Gilbert.DemandDriver.transfer
#check Gilbert.DemandCost.computed
#check Gilbert.DemandCost.price
#check Gilbert.DemandMatrix.entry
#check Gilbert.DemandMatrix.matrix_size
#check Gilbert.DemandProjection.reduction
#check Gilbert.DemandProjection.projection
#check Gilbert.MulticutTransfer.transfer
#check Gilbert.Applications.cut_iff_hit
#check Gilbert.GreedyFamily.greedy
#check Gilbert.GreedyFamily.unbounded

-- Q6 selected theorem statements
#check Gilbert.ERComplete.sparse
#check Gilbert.ERPaths.average
#check Gilbert.ERPaths.exists_system
#check Gilbert.ERLarge.linear
#check Gilbert.ERGrowth.whp
#check Gilbert.ERExpansion.failure
#check Gilbert.ERMeet.meeting
#check Gilbert.ERComplete.far_pairs
#check Gilbert.ERComplete.diam
#check Gilbert.ERWitness.comparison
#check Gilbert.ERFinal.from_counts
#check Gilbert.ERGeometry.large
#check Gilbert.ERGeometry.far_bound
#check Gilbert.ERCounts.effects
#check Gilbert.ERLaw.probability
#check Gilbert.ERLaw.giant_max
#check Gilbert.ERTransfer.reduction
#check Gilbert.GiantLimit.limit
#check Gilbert.GiantLimit.transfer
#check Gilbert.SphereDecay.estimate
#check Gilbert.TriangleMeans.lower
#check Gilbert.TriangleMeans.upper
#check Gilbert.Applications.slim_limit

-- Q7 selected theorem statements
#check Gilbert.FiniteLadder.finite_obstruction
#check Gilbert.ScaledLadder.bounded_slim_linear_error

-- Q8 selected theorem statements
#check Gilbert.FiniteLadder.uniform_expanders
