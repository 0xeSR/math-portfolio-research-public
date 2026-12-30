import Q2ActualCenterClosure
import Q2ActualCount
namespace GilbertQ2IntegratedCount
open GilbertQ2ActualCenterClosure GilbertQ2GenuineTrace GilbertQ2CenterFinite GilbertQ2JointReplay GilbertQ2TraceOpBridge GilbertQ2PermutationBridge GilbertQ2RankClipping GilbertQ2Repair
open Q2TraceBuild Q2ChosenTrace Q2Disjoint Q2Offsets Q2History Q2Centers Q2ActualCount
set_option autoImplicit false
set_option maxHeartbeats 6000000

/- The actual center callback is now a theorem. No center membership
   or numerical extremum is assumed in a validated schedule. -/
theorem centerOK_verified (K:Int) (ops:Nat→Q2TraceBuild.Op) (init:State) (T:Nat)
    (M:Motion) (atoms:List Int) (labels:List Nat) (layers:Nat→List P) (weight:Nat→Int)
    (hD:DictionaryOK ops init M T atoms) (hSym:Symmetric atoms) (hK:0≤K)
    (hn:∀ k≤T,Norm (numerical ops init k))
    (hu:∀ k<T,∀ c w,ops k=.upper c w→0<w)
    (hk:∀ k<T,∀ c w,ops k=.keep c w→0≤w)
    (hmark:∀ k<T,∀ j d i,Origin.mark j d∈origins (ops k) (true,i)→-K≤d)
    (hReset:∀ k<T,rightK K (ops k))
    (hLocal:∀ p:Perm,∀ t len,t+len≤T→rankLocalOK K (permSegment p ops t len))
    (hLayer:LayerOK K ops init T labels layers weight) :
    CenterOK ops init T K atoms labels (extremum layers weight) := by
  intro n m H G lo hi hHa hGa hhi hBlock hHs hGs hgen hneg
  apply actual_mixed_center_closure K ops init T M atoms labels layers weight hD hSym hK hn hu hk hmark hReset hLocal hLayer n m H G lo hi hHa hGa hhi hBlock hHs hGs
  · rw [rows_numeric]
    rcases n with ⟨s,i⟩
    cases s <;> simp [nongenuine,genuine] at * <;> omega
  · exact hneg

structure VerifiedRun (K:Int) (T:Nat) (M:Motion) (atoms:List Int) (labels:List Nat)
    (layers:Nat→List P) (weight:Nat→Int) where
  ops : Nat→Q2TraceBuild.Op
  dict : DictionaryOK ops (Q2ActualCount.initial K) M T atoms
  norm : ∀ k≤T,Norm (numerical ops (Q2ActualCount.initial K) k)
  upper : ∀ k<T,∀ c w,ops k=.upper c w→0<w
  keep : ∀ k<T,∀ c w,ops k=.keep c w→0≤w
  mark : ∀ k<T,∀ j d i,Origin.mark j d∈origins (ops k) (true,i)→-K≤d
  reset : ∀ k<T,rightK K (ops k)
  localWeight : ∀ p:Perm,∀ t len,t+len≤T→rankLocalOK K (permSegment p ops t len)
  layer : LayerOK K ops (Q2ActualCount.initial K) T labels layers weight

def verifiedToRun (K:Int) (T:Nat) (M:Motion) (atoms:List Int) (labels:List Nat)
    (layers:Nat→List P) (weight:Nat→Int) (hSym:Symmetric atoms) (hK:0≤K)
    (r:VerifiedRun K T M atoms labels layers weight) : Run K T M atoms labels (extremum layers weight) :=
  ⟨r.ops,r.dict,r.norm,r.upper,r.keep,centerOK_verified K r.ops (Q2ActualCount.initial K) T M atoms labels layers weight r.dict hSym hK r.norm r.upper r.keep r.mark r.reset r.localWeight r.layer⟩

/- Arbitrary retained tables of actual chosen schedules: the full
   pair-offset count now depends only on the true profile legality,
   fixed input atom/schedule dictionary and same-layer maximality
   invariants, not an assumed center-membership condition. -/
theorem integrated_actual_table_count (K:Int) (T:Nat) (M:Motion) (atoms:List Int) (labels:List Nat)
    (layers:Nat→List P) (weight:Nat→Int) (hSym:Symmetric atoms) (hK:0≤K)
    (profiles:List Profile) (runFor:Profile→VerifiedRun K T M atoms labels layers weight)
    (hrow:∀ p∈profiles,∀ i,p i=Q2ActualCount.clip K (numerical (runFor p).ops (Q2ActualCount.initial K) T) (nodeOf i))
    (hn:profiles.Nodup) (anti:∀ a,a∈profiles→∀ b,b∈profiles→dominates a b→a=b) :
    profiles.length≤6*(atoms.length^50+
      (2*(atoms.length^50+2*labels.length*atoms.length^50*atoms.length^50))*atoms.length^50*atoms.length^50)^6 :=
  principal_actual_table_count K T M atoms labels (extremum layers weight) profiles
    (fun p=>verifiedToRun K T M atoms labels layers weight hSym hK (runFor p)) hrow hn anti

#print axioms centerOK_verified
#print axioms integrated_actual_table_count
end GilbertQ2IntegratedCount
