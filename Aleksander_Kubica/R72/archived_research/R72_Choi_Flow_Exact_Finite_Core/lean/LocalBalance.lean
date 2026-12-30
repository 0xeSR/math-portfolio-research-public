import WeakInterpolation
namespace ChoiFlow
open Lean.Grind SyndromeLP
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
variable {H K E : Type}

def inner (L:List H)(Elist:List E)(a b:H→E→F):F:=
  sumOver L (fun h=>sumOver Elist (fun e=>a h e*b h e))

theorem inner_trace (L:List H)(Elist:List E)(x:H×K→E→F)(i j:K):
    pTrace L (gram Elist x) i j=
      inner L Elist (fun h e=>x (h,i) e) (fun h e=>x (h,j) e):=rfl

/-- A local isometric vacuum/nonvacuum block acts trivially on the
retained index. Its exact inner-product equality forces the true
reduced Choi marginal (entrywise, not just scalar trace) to remain
unchanged. The local isometry condition is explicitly assumed. -/
theorem actual_local_marginal (L:List H)(Elist:List E)(M C:H→E→H→E→F)
    (x:H×K→E→F)
    (hIso:∀ a b:H→E→F,
      inner L Elist (fun h e=>a h e+opApply L Elist M a h e) (fun h e=>b h e+opApply L Elist M b h e)+
      inner L Elist (opApply L Elist C a) (opApply L Elist C b)=inner L Elist a b):
    pTrace L (mAdd (gram Elist (fun i e=>x i e+localAction L Elist M x i e))
       (gram Elist (localAction L Elist C x)))=pTrace L (gram Elist x):=by
  rw [partial_add]
  funext i j
  unfold mAdd
  rw [inner_trace,inner_trace,inner_trace]
  exact hIso (fun h e=>x (h,i) e) (fun h e=>x (h,j) e)

theorem partial_sub (L:List H)(M N:Mat (H×K) F):
    pTrace L (mSub M N)=mSub (pTrace L M) (pTrace L N):=by
  funext i j;unfold pTrace mSub;rw [sum_sub]

/-- Combined literal finite local Choi PSD-flow witness, balance,
and operator budget. Retained label K is any physical complement or
input-reference index; the whole physical trace budget uses the
chosen partition of its physical/bath labels separately. -/
theorem local_positive_balanced (Ilist:List (H×K))(L:List H)(Elist:List E)(M C:H→E→H→E→F)
    (x:H×K→E→F)(d:F)(hd:0<d)
    (hIso:∀ a b:H→E→F,
      inner L Elist (fun h e=>a h e+opApply L Elist M a h e) (fun h e=>b h e+opApply L Elist M b h e)+
      inner L Elist (opApply L Elist C a) (opApply L Elist C b)=inner L Elist a b):
    PSD Ilist (stepA Elist d x (localAction L Elist M x))∧
    PSD Ilist (stepB Elist d x (localAction L Elist M x) (localAction L Elist C x))∧
    pTrace L (stepA Elist d x (localAction L Elist M x))=
    pTrace L (stepB Elist d x (localAction L Elist M x) (localAction L Elist C x)):=by
  obtain ⟨ha,hb⟩:=step_split_psd Ilist Elist d hd x (localAction L Elist M x) (localAction L Elist C x)
  refine ⟨ha,hb,?_⟩
  apply step_local_balance
  intro i j
  rw [step_update_identity,partial_sub,actual_local_marginal L Elist M C x hIso]
  unfold mSub;grind

#print axioms actual_local_marginal
#print axioms local_positive_balanced
end ChoiFlow
