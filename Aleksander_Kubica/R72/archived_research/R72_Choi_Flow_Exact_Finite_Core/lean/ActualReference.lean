import PartialBudget
namespace ChoiFlow
open Lean.Grind SyndromeLP
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
variable {H K E : Type}

def refSlice (R:List K)(x:H×K→E→F)(v:K→F)(h:H)(e:E):F:=
  sumOver R (fun k=>v k*x (h,k) e)

theorem traced_gram_qform (L:List H)(R:List K)(Elist:List E)(x:H×K→E→F)(v:K→F):
    qform R (pTrace L (gram Elist x)) v=
    sumOver L (fun h=>sumOver Elist (fun e=>refSlice R x v h e*refSlice R x v h e)):=by
  unfold qform pTrace
  have h1:sumOver R (fun i=>sumOver R (fun j=>v i*sumOver L (fun h=>gram Elist x (h,i) (h,j))*v j))=
    sumOver R (fun i=>sumOver R (fun j=>sumOver L (fun h=>v i*gram Elist x (h,i) (h,j)*v j))):=by
    apply sum_eq_on;intro i _
    apply sum_eq_on;intro j _
    rw [←sum_mul_left,←sum_mul_right]
  rw [h1]
  have h2:sumOver R (fun i=>sumOver R (fun j=>sumOver L (fun h=>v i*gram Elist x (h,i) (h,j)*v j)))=
    sumOver R (fun i=>sumOver L (fun h=>sumOver R (fun j=>v i*gram Elist x (h,i) (h,j)*v j))):=by
    apply sum_eq_on;intro i _
    exact finite_fubini R L _
  rw [h2,finite_fubini]
  apply sum_eq_on;intro h _
  exact gram_qform R Elist (fun k e=>x (h,k) e) v

def opApply (L:List H)(Elist:List E)(M:H→E→H→E→F)(a:H→E→F)(h:H)(e:E):F:=
  sumOver L (fun i=>sumOver Elist (fun f=>M h e i f*a i f))
def squaredNorm (L:List H)(Elist:List E)(a:H→E→F):F:=
  sumOver L (fun h=>sumOver Elist (fun e=>a h e*a h e))

def localAction (L:List H)(Elist:List E)(M:H→E→H→E→F)(x:H×K→E→F)(i:H×K)(e:E):F:=
  opApply L Elist M (fun h f=>x (h,i.2) f) i.1 e

/-- Local matrix acts only on the physical/bath indices: testing a
reference vector commutes exactly with that action. -/
theorem slice_local_action (L:List H)(R:List K)(Elist:List E)(M:H→E→H→E→F)
    (x:H×K→E→F)(v:K→F)(h:H)(e:E):
    refSlice R (localAction L Elist M x) v h e=opApply L Elist M (refSlice R x v) h e:=by
  unfold refSlice localAction opApply
  dsimp only
  have he:sumOver R (fun k=>v k*sumOver L (fun i=>sumOver Elist (fun f=>M h e i f*x (i,k) f)))=
    sumOver R (fun k=>sumOver L (fun i=>sumOver Elist (fun f=>v k*(M h e i f*x (i,k) f)))):=by
    apply sum_eq_on;intro k _
    rw [←sum_mul_left];apply sum_eq_on;intro i _
    rw [←sum_mul_left]
  rw [he,finite_fubini]
  apply sum_eq_on;intro i _
  rw [finite_fubini]
  apply sum_eq_on;intro f _
  rw [←sum_mul_left]
  apply sum_eq_on;intro k _;grind

/-- Finite actual local operator norm premise implies all input-reference
PSD budget tests simultaneously, not just maximally mixed trace. -/
theorem operator_to_reference_norm (L:List H)(R:List K)(Elist:List E)(M:H→E→H→E→F)
    (x:H×K→E→F)(d:F)
    (hOp:∀ a:H→E→F,squaredNorm L Elist (opApply L Elist M a)≤d*d*squaredNorm L Elist a):
    ∀ v:K→F,qform R (pTrace L (gram Elist (localAction L Elist M x))) v≤
       d*d*qform R (pTrace L (gram Elist x)) v:=by
  intro v
  rw [traced_gram_qform,traced_gram_qform]
  have he:sumOver L (fun h=>sumOver Elist (fun e=>refSlice R (localAction L Elist M x) v h e*
        refSlice R (localAction L Elist M x) v h e))=
    squaredNorm L Elist (opApply L Elist M (refSlice R x v)):=by
    unfold squaredNorm
    apply sum_eq_on;intro h _
    apply sum_eq_on;intro e _
    rw [slice_local_action]
  rw [he]
  exact hOp (refSlice R x v)

theorem actual_step_operator_budget (L:List H)(R:List K)(Elist:List E)(M:H→E→H→E→F)
    (x:H×K→E→F)(d:F)(hd:0<d)
    (hOp:∀ a:H→E→F,squaredNorm L Elist (opApply L Elist M a)≤d*d*squaredNorm L Elist a):
    ∀ v:K→F,qform R (pTrace L (stepA Elist d x (localAction L Elist M x))) v≤
      2*d*qform R (pTrace L (gram Elist x)) v:=
  step_reference_budget L R Elist d hd x _ (operator_to_reference_norm L R Elist M x d hOp)

#print axioms traced_gram_qform
#print axioms operator_to_reference_norm
#print axioms actual_step_operator_budget
end ChoiFlow
