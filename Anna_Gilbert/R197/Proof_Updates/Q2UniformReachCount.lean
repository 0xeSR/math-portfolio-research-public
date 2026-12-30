import Q2ReachTable
import Q2UniformCount
import Q2LocalConditions
namespace GilbertQ2UniformReachCount
open GilbertQ2IntegratedCount GilbertQ2LocalConditions GilbertQ2CenterFinite GilbertQ2JointReplay GilbertQ2TraceOpBridge GilbertQ2PermutationBridge GilbertQ2JointProfileBridge GilbertQ2Repair
open Q2TraceBuild Q2ChosenTrace Q2Disjoint Q2Offsets Q2ActualCount Q2UniformCount Q2ReachTable
set_option autoImplicit false
set_option maxHeartbeats 6000000

/- Uniform polynomial table cardinality: the atom dictionary is
   generated from all available local operations, and the center
   catalogue is generated from actual finite reachable layers.
   No externally supplied center or dictionary oracle remains. -/
theorem uniform_reachable_count (K:Int) (M:Motion) (T C L Ccap:Nat)
    (choices:Nat→List Q2TraceBuild.Op) (s:Schedule) (caps:Nat→List Int)
    (profiles:List Profile) (opsFor:Profile→Nat→Q2TraceBuild.Op) (labFor:Profile→Nat→Nat)
    (hK:0<K) (hchoices:∀ t<T,(choices t).length≤C)
    (hlabels:∀ t≤T,(s.labels t).length≤L) (hcaps:∀ t<T,(caps t).length≤Ccap)
    (allowed:∀ p,∀ t<T,opsFor p t∈choices t)
    (schedule:∀ p,∀ t<T,∀ i,M t i=motion (opsFor p t) i)
    (norm:∀ p,∀ k≤T,Norm (numerical (opsFor p) (Q2ActualCount.initial K) k))
    (upper:∀ p,∀ k<T,∀ c w,opsFor p k=.upper c w→0<w)
    (keep:∀ p,∀ k<T,∀ c w,opsFor p k=.keep c w→0≤w)
    (weights:∀ p,∀ k<T,0≤localAmount (opsFor p k)∧localAmount (opsFor p k)<K)
    (reset:∀ p,∀ k<T,rightK K (opsFor p k))
    (labelsOK:∀ p,∀ k≤T,labFor p k∈s.labels k)
    (choicesOK:∀ p,∀ k<T,opsFor p k∈s.choices k (labFor p k) (labFor p (k+1)))
    (capsOK:∀ p,∀ k<T,∀ c w,opsFor p k=.upper c w→w∈caps k)
    (maximalPrefix:∀ p,∀ perm:Perm,∀ k≤T,maximal (reachable K s perm k (labFor p k)) (actualP K perm (opsFor p) (Q2ActualCount.initial K) k))
    (hrow:∀ p∈profiles,∀ i,p i=Q2ActualCount.clip K (numerical (opsFor p) (Q2ActualCount.initial K) T) (nodeOf i))
    (hn:profiles.Nodup) (anti:∀ a,a∈profiles→∀ b,b∈profiles→dominates a b→a=b) :
    profiles.length≤countBound (2*(7+T*(C*24)+(T+1)*((T+1)*3))) (T*(L*(6*Ccap))) := by
  let labels:=labelList s caps T
  let layers:=layer K s caps T
  let weightFn:=weight s caps T
  have hcent:∀ p,CenterOK (opsFor p) (Q2ActualCount.initial K) T K (atomSet K M T choices) labels (extremum layers weightFn):=by
    intro p
    apply centerOK_verified K (opsFor p) (Q2ActualCount.initial K) T M (atomSet K M T choices) labels layers weightFn
    · exact atomSet_valid K M T choices (opsFor p) (allowed p) (schedule p)
    · intro x hx;exact symmetric_mem _ _ hx
    · omega
    · exact norm p
    · exact upper p
    · exact keep p
    · exact schedule_mark_ok K (opsFor p) T (weights p)
    · exact reset p
    · exact schedule_local_ok K (opsFor p) T hK (weights p)
    · exact layerOK_from_actual_table K s caps T (opsFor p) (Q2ActualCount.initial K) (labFor p) (labelsOK p) (choicesOK p) (capsOK p) (maximalPrefix p)
  exact uniform_principal_count K M T C (T*(L*(6*Ccap))) choices labels (extremum layers weightFn) profiles opsFor
    hchoices (records_bound s caps T L Ccap hlabels hcaps) allowed schedule norm upper keep hcent hrow hn anti

#print axioms uniform_reachable_count
end GilbertQ2UniformReachCount
