import IncidenceDual
namespace ChoiFlow
open Lean.Grind SyndromeLP
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
variable {I E : Type}

def Mat (I F:Type):=I→I→F
def gram (L:List E)(x:I→E→F):Mat I F:=fun i j=>sumOver L (fun e=>x i e*x j e)
def cross (L:List E)(x y:I→E→F):Mat I F:=fun i j=>sumOver L (fun e=>x i e*y j e+y i e*x j e)
def qform (Ilist:List I)(M:Mat I F)(v:I→F):F:=
  sumOver Ilist (fun i=>sumOver Ilist (fun j=>v i*M i j*v j))
def PSD (L:List I)(M:Mat I F):Prop:=∀ v:I→F,0≤qform L M v
def mAdd (M N:Mat I F):Mat I F:=fun i j=>M i j+N i j
def mSub (M N:Mat I F):Mat I F:=fun i j=>M i j-N i j
def mScale (a:F)(M:Mat I F):Mat I F:=fun i j=>a*M i j

theorem sq_nonneg (a:F):0≤a*a:=by
  by_cases h:0≤a
  · exact Lean.Grind.OrderedRing.mul_nonneg h h
  · have h':0≤ -a:=by grind
    have hh:=Lean.Grind.OrderedRing.mul_nonneg h' h';grind

theorem qform_add (L:List I)(M N:Mat I F)(v:I→F):
    qform L (mAdd M N) v=qform L M v+qform L N v:=by
  unfold qform mAdd
  rw [←sum_add]
  apply sum_eq_on;intro i _
  rw [←sum_add]
  apply sum_eq_on;intro j _;grind

theorem qform_scale (L:List I)(M:Mat I F)(v:I→F)(c:F):
    qform L (mScale c M) v=c*qform L M v:=by
  unfold qform mScale
  rw [←sum_mul_left]
  apply sum_eq_on;intro i _
  rw [←sum_mul_left]
  apply sum_eq_on;intro j _;grind

theorem psd_add (L:List I)(M N:Mat I F)(hM:PSD L M)(hN:PSD L N):PSD L (mAdd M N):=by
  intro v;rw [qform_add]
  have h1:=hM v;have h2:=hN v;grind

theorem psd_scale (L:List I)(M:Mat I F)(c:F)(hM:PSD L M)(hc:0≤c):PSD L (mScale c M):=by
  intro v;rw [qform_scale]
  exact Lean.Grind.OrderedRing.mul_nonneg hc (hM v)

/-- Actual finite reduced real Choi Gram is PSD, via an explicit sum of
squares on arbitrary input test vectors. -/
theorem gram_qform (L:List I)(K:List E)(x:I→E→F)(v:I→F):
    qform L (gram K x) v=
      sumOver K (fun e=>sumOver L (fun i=>v i*x i e)*sumOver L (fun j=>v j*x j e)):=by
  unfold qform gram
  have h1:sumOver L (fun i=>sumOver L (fun j=>v i*sumOver K (fun e=>x i e*x j e)*v j))=
    sumOver L (fun i=>sumOver L (fun j=>sumOver K (fun e=>v i*x i e*v j*x j e))):=by
    apply sum_eq_on;intro i _
    apply sum_eq_on;intro j _
    rw [←sum_mul_left,←sum_mul_right]
    apply sum_eq_on;intro e _;grind
  rw [h1]
  have h2:sumOver L (fun i=>sumOver L (fun j=>sumOver K (fun e=>v i*x i e*v j*x j e)))=
    sumOver L (fun i=>sumOver K (fun e=>sumOver L (fun j=>v i*x i e*v j*x j e))):=by
    apply sum_eq_on;intro i _
    exact finite_fubini L K _
  rw [h2,finite_fubini]
  apply sum_eq_on;intro e _
  have h3:sumOver L (fun i=>sumOver L (fun j=>v i*x i e*v j*x j e))=
    sumOver L (fun i=>v i*x i e*sumOver L (fun j=>v j*x j e)):=by
    apply sum_eq_on;intro i _
    rw [←sum_mul_left];apply sum_eq_on;intro j _;grind
  rw [h3,sum_mul_right]

theorem gram_psd (L:List I)(K:List E)(x:I→E→F):PSD L (gram K x):=by
  intro v;rw [gram_qform]
  apply sum_nonneg;intro e _;exact sq_nonneg _

def stepA (K:List E)(delta:F)(x y:I→E→F):Mat I F:=
  mAdd (mScale delta (gram K x)) (mScale delta⁻¹ (gram K y))
def stepDelta (K:List E)(x y z:I→E→F):Mat I F:=
  mAdd (mAdd (cross K x y) (gram K y)) (gram K z)
def stepB (K:List E)(delta:F)(x y z:I→E→F):Mat I F:=
  mAdd (stepA K delta x y) (stepDelta K x y z)

/-- Exact Choi step positive split as reduced Gram of delta X+Y, no
square-root or complex spectral calculus assumed in this finite core. -/
theorem stepB_square (K:List E)(d:F)(hd:d≠0)(x y z:I→E→F):
    stepB K d x y z =
      mAdd (mAdd (mScale d⁻¹ (gram K (fun i e=>d*x i e+y i e))) (gram K y)) (gram K z):=by
  funext i j
  unfold stepB stepA stepDelta mAdd mScale gram cross
  have h1:sumOver K (fun e=>(d*x i e+y i e)*(d*x j e+y j e))=
    d*d*sumOver K (fun e=>x i e*x j e)+d*sumOver K (fun e=>x i e*y j e+y i e*x j e)+sumOver K (fun e=>y i e*y j e):=by
    rw [←sum_mul_left,←sum_mul_left,←sum_add,←sum_add]
    apply sum_eq_on;intro e _;grind
  rw [h1];grind

theorem step_split_psd (L:List I)(K:List E)(d:F)(hd:0<d)(x y z:I→E→F):
    PSD L (stepA K d x y)∧PSD L (stepB K d x y z):=by
  have hdi:0≤d⁻¹:=by
    by_cases h:0≤d⁻¹
    · exact h
    · have hp:=Lean.Grind.OrderedRing.mul_nonneg (show 0≤d by grind) (show 0≤ -d⁻¹ by grind)
      grind
  constructor
  · exact psd_add L _ _ (psd_scale L _ _ (gram_psd L K x) (by grind))
      (psd_scale L _ _ (gram_psd L K y) hdi)
  · rw [stepB_square K d (by grind) x y z]
    exact psd_add L _ _ (psd_add L _ _ (psd_scale L _ _ (gram_psd L K _) hdi) (gram_psd L K y)) (gram_psd L K z)

#print axioms gram_psd
#print axioms step_split_psd
end ChoiFlow
