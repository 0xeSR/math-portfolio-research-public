import Aggregate
namespace ChoiFlow
open Lean.Grind SyndromeLP
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
variable {H K E S I : Type}

theorem grouped_site_scalar [DecidableEq S](Ss:List S)(hS:Ss.Nodup)(Elist:List E)
    (label:E→S)(touch:S→Bool)(f:E→F)(hLabel:∀ e∈Elist,label e∈Ss):
    sumOver Ss (fun s=>if touch s then sumOver Elist (fun e=>if label e=s then f e else 0) else 0)=
      sumOver Elist (fun e=>if touch (label e) then f e else 0):=by
  have he:sumOver Ss (fun s=>if touch s then sumOver Elist (fun e=>if label e=s then f e else 0) else 0)=
      sumOver Ss (fun s=>sumOver Elist (fun e=>if label e=s∧touch s=true then f e else 0)):=by
    apply sum_eq_on;intro s _
    cases ht:touch s
    · simp [sum_zero]
    · simp
  rw [he,finite_fubini]
  apply sum_eq_on;intro e he
  have hh:sumOver Ss (fun s=>if label e=s∧touch s=true then f e else 0)=
    sumOver Ss (fun s=>if s=label e then (if touch s then f e else 0) else 0):=by
    apply sum_eq_on;intro s _
    by_cases hs:s=label e
    · subst s;cases touch (label e)<;>simp
    · simp [hs,Ne.symm hs]
  rw [hh,supported_singleton_sum Ss hS (label e) (hLabel e he)]

theorem group_reference_test [DecidableEq S](L:List H)(R:List K)(Elist:List E)
    (label:E→S)(M:E→Mat (H×K) F)(s:S)(v:K→F):
    qform R (pTrace L (groupMatrix Elist label M s)) v=
      sumOver Elist (fun e=>if label e=s then qform R (pTrace L (M e)) v else 0):=by
  let N:E→Mat (H×K) F:=fun e i j=>if label e=s then M e i j else 0
  change qform R (pTrace L (mSum Elist N)) v=_
  rw [partial_sum,qform_sum]
  apply sum_eq_on;intro e _
  by_cases h:label e=s
  · simp [N,h]
  · have h0:qform R (pTrace L (fun _ _=>(0:F))) v=0:=by
      unfold qform pTrace
      have he:sumOver R (fun i=>sumOver R (fun j=>v i*sumOver L (fun _=>(0:F))*v j))=
        sumOver R (fun _=>(0:F)):=by
        apply sum_eq_on;intro i _
        rw [sum_zero]
        have he2:sumOver R (fun j=>v i*0*v j)=sumOver R (fun _=>(0:F)):=by
          apply sum_eq_on;intro j _;grind
        rw [he2,sum_zero]
      rw [he,sum_zero]
    simp [N,h,h0]

/-- Grouping by declared physical support preserves the exact
input-operator resource budget. No scalar average over inputs replaces
the universal reference-vector tests. -/
theorem grouped_actual_site_budget [DecidableEq S](L:List H)(R:List K)(Ss:List S)(hS:Ss.Nodup)
    (Elist:List E)(label:E→S)(hLabel:∀ e∈Elist,label e∈Ss)
    (touch:S→I→Bool)(A:E→Mat (H×K) F)(cost:E→(K→F)→F)(cap:I→F)
    (hStep:∀ e∈Elist,∀ v,qform R (pTrace L (A e)) v≤2*cost e v)
    (hCap:∀ i v,sumOver Elist (fun e=>if touch (label e) i then cost e v else 0)≤cap i*
      sumOver R (fun k=>v k*v k)):
    ∀ i v,sumOver Ss (fun s=>if touch s i then qform R (pTrace L (groupMatrix Elist label A s)) v else 0)
      ≤2*cap i*sumOver R (fun k=>v k*v k):=by
  intro i v
  have he:sumOver Ss (fun s=>if touch s i then qform R (pTrace L (groupMatrix Elist label A s)) v else 0)=
    sumOver Ss (fun s=>if touch s i then sumOver Elist (fun e=>if label e=s then qform R (pTrace L (A e)) v else 0) else 0):=by
    apply sum_eq_on;intro s _
    rw [group_reference_test L R Elist label A s v]
  rw [he,grouped_site_scalar Ss hS Elist label (fun s=>touch s i) _ hLabel]
  have h:sumOver Elist (fun e=>if touch (label e) i then qform R (pTrace L (A e)) v else 0)≤
    sumOver Elist (fun e=>2*(if touch (label e) i then cost e v else 0)):=by
    apply sum_mono;intro e he
    cases ht:touch (label e) i
    · simp;grind
    · simp;exact hStep e he v
  rw [sum_mul_left] at h
  have hh:=hCap i v
  grind

#print axioms grouped_actual_site_budget
end ChoiFlow
