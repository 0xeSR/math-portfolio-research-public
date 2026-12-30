import ChoiGram
namespace ChoiFlow
open Lean.Grind SyndromeLP
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
variable {H K E I : Type}

def pTrace (L:List H)(M:Mat (H×K) F):Mat K F:=
  fun i j=>sumOver L (fun h=>M (h,i) (h,j))

theorem partial_add (L:List H)(M N:Mat (H×K) F):
    pTrace L (mAdd M N)=mAdd (pTrace L M) (pTrace L N):=by
  funext i j;unfold pTrace mAdd;rw [sum_add]
theorem partial_scale (L:List H)(M:Mat (H×K) F)(c:F):
    pTrace L (mScale c M)=mScale c (pTrace L M):=by
  funext i j;unfold pTrace mScale;rw [sum_mul_left]

/-- The exact finite matrix difference for a weak local isometry's
vacuum and nonvacuum blocks, reduced over the bath. -/
theorem step_update_identity (L:List E)(x y z:I→E→F):
    stepDelta L x y z=mSub (mAdd (gram L (fun i e=>x i e+y i e)) (gram L z)) (gram L x):=by
  funext i j
  unfold stepDelta mAdd mSub gram cross
  dsimp only
  have he:sumOver L (fun e=>(x i e+y i e)*(x j e+y j e))=
    sumOver L (fun e=>x i e*x j e)+sumOver L (fun e=>x i e*y j e+y i e*x j e)+sumOver L (fun e=>y i e*y j e):=by
    rw [←sum_add,←sum_add];apply sum_eq_on;intro e _;grind
  rw [he];grind

theorem step_split_difference (L:List E)(d:F)(x y z:I→E→F):
    mSub (stepB L d x y z) (stepA L d x y)=stepDelta L x y z:=by
  funext i j;unfold stepB mAdd mSub;grind

/-- Physical local balance is preserved by the positive split whenever
the actual local update has unchanged retained marginal. -/
theorem step_local_balance (L:List H)(Elist:List E)(d:F)(x y z:H×K→E→F)
    (h:∀ i j,pTrace L (stepDelta Elist x y z) i j=0):
    pTrace L (stepA Elist d x y)=pTrace L (stepB Elist d x y z):=by
  unfold stepB
  rw [partial_add]
  funext i j
  unfold mAdd;rw [h];grind

/-- Actual operator-valued budget bound tested on every reference vector.
The norm contraction condition for the local no-event error is an
explicit premise; the arithmetic yields the exact factor two. -/
theorem step_reference_budget (L:List H)(R:List K)(Elist:List E)(d:F)(hd:0<d)
    (x y:H×K→E→F)
    (hNorm:∀ v:K→F,qform R (pTrace L (gram Elist y)) v≤
        d*d*qform R (pTrace L (gram Elist x)) v):
    ∀ v:K→F,qform R (pTrace L (stepA Elist d x y)) v≤
      2*d*qform R (pTrace L (gram Elist x)) v:=by
  intro v;unfold stepA
  rw [partial_add,partial_scale,partial_scale,qform_add,qform_scale,qform_scale]
  have hdi:0≤d⁻¹:=by
    by_cases h:0≤d⁻¹
    · exact h
    · have hp:=Lean.Grind.OrderedRing.mul_nonneg (show 0≤d by grind) (show 0≤ -d⁻¹ by grind);grind
  have h:=Lean.Grind.OrderedRing.mul_nonneg hdi
    (show 0≤d*d*qform R (pTrace L (gram Elist x)) v-qform R (pTrace L (gram Elist y)) v by
      have hh:=hNorm v;grind)
  have he:d⁻¹*(d*d*qform R (pTrace L (gram Elist x)) v-qform R (pTrace L (gram Elist y)) v)=
    d*qform R (pTrace L (gram Elist x)) v-d⁻¹*qform R (pTrace L (gram Elist y)) v:=by grind
  rw [he] at h
  grind

#print axioms step_update_identity
#print axioms step_split_difference
#print axioms step_local_balance
#print axioms step_reference_budget
end ChoiFlow
