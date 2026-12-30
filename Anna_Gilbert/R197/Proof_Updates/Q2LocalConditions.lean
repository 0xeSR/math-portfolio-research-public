import Q2IntegratedCount
namespace GilbertQ2LocalConditions
open GilbertQ2TraceOpBridge GilbertQ2PermutationBridge GilbertQ2RankClipping GilbertQ2Sentinel
open Q2TraceBuild
set_option autoImplicit false
set_option maxHeartbeats 4000000

def localAmount : Q2TraceBuild.Op→Int
  | .idle=>0
  | .upper _ w | .lower _ w | .keep _ w | .remove _ w _ _=>w

theorem amount_converted (K:Int) (p:Perm) (o:Q2TraceBuild.Op)
    (hK:0<K) (hw:0≤localAmount o∧localAmount o<K) :
    0≤amount (convert (permOp p o))∧amount (convert (permOp p o))<K := by
  cases o with
  | idle=>exact ⟨Int.le_refl _,hK⟩
  | upper i w=>by_cases ha:newSlot p i=0 <;> by_cases hb:newSlot p i=1 <;> simpa [localAmount,permOp,convert,amount,ha,hb] using hw
  | lower i w=>by_cases ha:newSlot p i=0 <;> by_cases hb:newSlot p i=1 <;> simpa [localAmount,permOp,convert,amount,ha,hb] using hw
  | keep i w=>by_cases ha:newSlot p i=0 <;> by_cases hb:newSlot p i=1 <;> simpa [localAmount,permOp,convert,amount,ha,hb] using hw
  | remove i q k io=>
    cases io <;> by_cases ha:newSlot p i=0 <;> by_cases hb:newSlot p i=1 <;>
      simp [localAmount,permOp,convert,amount,ha,hb] at hw ⊢ <;> omega

theorem schedule_local_ok (K:Int) (ops:Nat→Q2TraceBuild.Op) (T:Nat) (hK:0<K)
    (hw:∀ k<T,0≤localAmount (ops k)∧localAmount (ops k)<K) :
    ∀ p:Perm,∀ t len,t+len≤T→rankLocalOK K (permSegment p ops t len) := by
  intro p t len ht
  induction len generalizing t with
  | zero=>trivial
  | succ len ih=>
    have h:=amount_converted K p (ops t) hK (hw t (by omega))
    exact ⟨h.1,h.2,ih (t+1) (by omega)⟩

theorem mark_bounds (K:Int) (o:Q2TraceBuild.Op) (j i:Fin 3) (d:Int)
    (hw:localAmount o<K) (h:Origin.mark j d∈origins o (true,i)) : -K≤d := by
  cases o with
  | idle=>simp [origins,ordinaryArcs,freshArcs] at h
  | upper c w=>by_cases hc:i=c <;> simp [origins,ordinaryArcs,freshArcs,hc] at h
  | lower c w=>
    by_cases hc:i=c <;> simp [origins,ordinaryArcs,freshArcs,hc] at h
    simp [localAmount] at hw
    omega
  | keep c w=>
    by_cases hc:i=c <;> simp [origins,ordinaryArcs,freshArcs,hc] at h
    simp [localAmount] at hw
    omega
  | remove c q k io=>
    cases io <;> by_cases hc:i=c <;> simp [origins,ordinaryArcs,freshArcs,hc] at h
    simp [localAmount] at hw
    omega

theorem schedule_mark_ok (K:Int) (ops:Nat→Q2TraceBuild.Op) (T:Nat)
    (hw:∀ k<T,0≤localAmount (ops k)∧localAmount (ops k)<K) :
    ∀ k<T,∀ j d i,Origin.mark j d∈origins (ops k) (true,i)→-K≤d := by
  intro k hk j d i h
  exact mark_bounds K (ops k) j i d (hw k hk).2 h

#print axioms schedule_local_ok
#print axioms schedule_mark_ok
end GilbertQ2LocalConditions
