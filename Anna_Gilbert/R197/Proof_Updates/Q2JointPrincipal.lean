import Q2PriorityRecurrence
namespace GilbertQ2JointPrincipal
open GilbertQ2JointReplay GilbertQ2JointThreshold GilbertQ2JointExpiry GilbertQ2ActualExpansion GilbertQ2ActualExtrema GilbertQ2PriorityOrigins GilbertQ2ExtremalReplay GilbertQ2PriorityRecurrence
set_option autoImplicit false
set_option maxHeartbeats 4000000

/- The extremal principle at the prefix immediately before the
   second joint switch. The carried coordinates still occupy B.
   Both older-origin tests are computed by the actual rank recurrence.
   Reachability and nondominance are explicit finite-layer invariants. -/
theorem joint_extremal_principal (K A B w H v:Int) (ops:List Op)
    (start finish:P→Prop) (reaches:∀ p,start p→legalRun K p ops→finish (run K p ops))
    (hAB:B≤A) (hBw:w<B) (hw:0<w) (hH:0≤H) (hHw:H≤w) (hv:0<v)
    (hweights:weightsOK ops) (hord:bOrdinaryRun ops) (hl:legalRun K (joint A B w H) ops)
    (hj:jointDistanceRun K (joint A B w H) ops)
    (hswitch:(run K (joint A B w H) ops).db+v≤(run K (joint A B w H) ops).da ∨
      (run K (joint A B w H) ops).db+v≤(run K (joint A B w H) ops).dc)
    (hmax:Maximal (run K (joint A B w H) ops) finish)
    (hnegative:0<(run K (joint A B w H) ops).rb)
    (hpriorityD:(rankRun K (rankE (joint A B w H) initial) ops).db.fresh=false)
    (hpriorityS:(rankRun K (rankE (joint A B w H) initial) ops).rb.fresh=false) :
    ∃ u,H≤u ∧ u≤w ∧ (u=w ∨ u∈criticalCaps 0 ops) ∧
      (∀ A' H',start (joint A' B w H')→H'≤u→A'≤A) ∧
      (∀ B' H',start (joint A B' w H')→H'≤u→B≤B') := by
  obtain ⟨u,huH,huw,hdesc,hsafe⟩:=safe_threshold_from_joint K A B w (joint A B w H) ops hAB hBw hw rfl (by simp [joint]) hH hHw hweights hl hj
  change H≤u at huH
  have hu:0≤u:=by omega
  have hexp:=second_switch_forces_expiry K A B w u v (joint A B w H) ops hAB hBw hw hu huw hv rfl rfl rfl hweights hord hj hswitch
  have hNN:NN (joint A B w H):=by simp [NN,joint];omega
  have hr:=actual_relative_init K (joint A B w H) ops
  have hD:(select (joint A B w H) newD (exprD (expRun K initial ops) 1)).fresh=false:=by
    have he:=congrArg R.db hr
    simp [rankE,exprD] at he ⊢
    rw [he]
    exact hpriorityD
  have hS:(select (joint A B w H) newS (exprS (expRun K initial ops) 1)).fresh=false:=by
    have he:=congrArg R.rb hr
    simp [rankE,exprS] at he ⊢
    rw [he]
    exact hpriorityS
  have hneg:eval (joint A B w H) (exprS (expRun K initial ops) 1)<0:=by
    rw [actual_S]
    simp [SignedS]
    omega
  refine ⟨u,huH,huw,hdesc,?_,?_⟩
  · exact upper_extremum K A B w H u ops 1 start finish reaches hNN hu hl hsafe hexp hmax hD
  · exact demand_extremum K A B w H u ops 1 start finish reaches hNN hu hl hsafe hexp hmax hneg hS

#print axioms joint_extremal_principal
end GilbertQ2JointPrincipal
