import R04PauliBellOrthogonal
import R04FiniteRecovery
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R04IsometricRecovery
open Lean.Grind R04PauliOperator R04Finite R04FiniteBessel R04ComplexBessel R04PauliBellOrthogonal R04FiniteRecovery
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
local instance : NatCast F := Semiring.natCast
def applyU {B Y:Type}(M:List B)(U:B→Y→F×F)(x:B→F×F)(y:Y):F×F:=
 (sumOn M (fun b=>(U b y).1*(x b).1-(U b y).2*(x b).2),
  sumOn M (fun b=>(U b y).1*(x b).2+(U b y).2*(x b).1))
theorem realLift_applyU {B Y:Type}(M:List B)(U:B→Y→F×F)(x:B→F×F):
 realLift (applyU M U x)=fun yc=>sumOn (complexCoordinates M) (fun bc=>realLift x bc*realBasis U bc yc):=by
 funext yc
 rcases yc with ⟨y,c⟩
 unfold complexCoordinates
 rw[sum_cross]
 cases c
 · change sumOn M (fun b=>(U b y).1*(x b).1-(U b y).2*(x b).2)=_
   apply sumOn_congr
   intro b _
   simp only[sumOn,realLift,realBasis,Bool.false_eq_true,if_false,if_true,rotate]
   grind
 · change sumOn M (fun b=>(U b y).1*(x b).2+(U b y).2*(x b).1)=_
   apply sumOn_congr
   intro b _
   simp only[sumOn,realLift,realBasis,Bool.false_eq_true,if_false,if_true,rotate]
   grind
theorem real_applyU_inner {B Y:Type}[DecidableEq B](M:List B)(L:List Y)(hN:M.Nodup)
 (U:B→Y→F×F)(hU:ComplexOrthonormal L M U)(x y:B→F×F):
 realInner L (applyU M U x) (applyU M U y)=realInner M x y:=by
 rw[←lift_dot,←lift_dot M,realLift_applyU,realLift_applyU]
 rw[dot_sum]
 unfold dot
 apply sumOn_congr
 intro b hb
 change realLift x b*dot (complexCoordinates L) (realBasis U b)
  (fun yc=>sumOn (complexCoordinates M) (fun bc=>realLift y bc*realBasis U bc yc))=_
 rw[dot_symm]
 rw[projection_coeff (complexCoordinates L) (complexCoordinates M) (cross_nodup _ _ hN (by decide))
  (realBasis U) (double_orthonormal L M U hU) (realLift y) b hb]
theorem rotate_applyU {B Y:Type}(M:List B)(U:B→Y→F×F)(x:B→F×F):
 rotate (applyU M U x)=applyU M U (rotate x):=by
 funext y
 apply Prod.ext
 · change -(sumOn M (fun b=>(U b y).1*(x b).2+(U b y).2*(x b).1))=
    sumOn M (fun b=>(U b y).1*(-(x b).2)-(U b y).2*(x b).1)
   rw[←sumOn_neg]
   apply sumOn_congr
   intro b _
   grind
 · change sumOn M (fun b=>(U b y).1*(x b).1-(U b y).2*(x b).2)=
    sumOn M (fun b=>(U b y).1*(x b).1+(U b y).2*(-(x b).2))
   apply sumOn_congr
   intro b _
   grind
theorem imag_applyU_inner {B Y:Type}[DecidableEq B](M:List B)(L:List Y)(hN:M.Nodup)
 (U:B→Y→F×F)(hU:ComplexOrthonormal L M U)(x y:B→F×F):
 imagInner L (applyU M U x) (applyU M U y)=imagInner M x y:=by
 rw[←rotate_real,rotate_applyU,real_applyU_inner M L hN U hU,rotate_real]
def liftCode {A B Y:Type}(M:List B)(U:B→Y→F×F)(v:A×B→F×F)(ay:A×Y):F×F:=
 applyU M U (fun b=>v (ay.1,b)) ay.2
theorem liftCode_real {A B Y:Type}[DecidableEq B](R:List A)(M:List B)(L:List Y)(hN:M.Nodup)
 (U:B→Y→F×F)(hU:ComplexOrthonormal L M U)(x y:A×B→F×F):
 realInner (cross R L) (liftCode M U x) (liftCode M U y)=realInner (cross R M) x y:=by
 unfold realInner
 rw[sum_cross,sum_cross]
 apply sumOn_congr
 intro a _
 exact real_applyU_inner M L hN U hU (fun b=>x (a,b)) (fun b=>y (a,b))
theorem liftCode_imag {A B Y:Type}[DecidableEq B](R:List A)(M:List B)(L:List Y)(hN:M.Nodup)
 (U:B→Y→F×F)(hU:ComplexOrthonormal L M U)(x y:A×B→F×F):
 imagInner (cross R L) (liftCode M U x) (liftCode M U y)=imagInner (cross R M) x y:=by
 unfold imagInner
 rw[sum_cross,sum_cross]
 apply sumOn_congr
 intro a _
 exact imag_applyU_inner M L hN U hU (fun b=>x (a,b)) (fun b=>y (a,b))
theorem compressed_orthonormal {A B Y I:Type}[DecidableEq B][DecidableEq I]
 (R:List A)(M:List B)(L:List Y)(hN:M.Nodup)(Ixs:List I)
 (U:B→Y→F×F)(hU:ComplexOrthonormal L M U)(v:I→A×B→F×F)(physical:I→A×Y→F×F)
 (hLift:∀i∈Ixs,liftCode M U (v i)=physical i)
 (hPhys:ComplexOrthonormal (cross R L) Ixs physical):
 ComplexOrthonormal (cross R M) Ixs v:=by
 intro i hi j hj
 have h:=hPhys i hi j hj
 rw[←hLift i hi,←hLift j hj,liftCode_real R M L hN U hU,liftCode_imag R M L hN U hU] at h
 exact h
#print axioms realLift_applyU
#print axioms real_applyU_inner
#print axioms rotate_applyU
#print axioms imag_applyU_inner
#print axioms liftCode_real
#print axioms liftCode_imag
#print axioms compressed_orthonormal
end R04IsometricRecovery
