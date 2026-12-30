import R04ComplexBessel
import R04ErasureRank
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R04PauliBellTrace
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04ClassicalSecret R04PauliOperator R04FiniteBessel R04ComplexBessel R04Syndrome R04ErasureRank
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
local instance : NatCast F := Semiring.natCast
def allStates (n:Nat):List (Vec n):=listSupportedVec fullMask
theorem allStates_support {n:Nat}(x:Vec n):supportedVec (fullMask (n:=n)) x:=by intro i hi;contradiction
theorem pauli_product_diag {n:Nat}(u v:Label n)(x:Vec n):
 signF (dotBit u.2 (vxor x u.1))*matrixEntry (F:=F) v (vxor x u.1) x=
 signF (dotBit u.2 v.1)*matrixEntry (F:=F) (add u v) x x:=by
 classical
 let e:=fun z:Vec n=>if z=x then (1:F) else 0
 have h:=pauliAction_mul (F:=F) u v e x
 unfold pauliAction at h
 -- use basis action on both matrix entries rather than unfold inner action
 change signF (dotBit u.2 (vxor x u.1))*pauliAction v e (vxor x u.1)=
  signF (dotBit u.2 v.1)*pauliAction (add u v) e x at h
 have hv:pauliAction v e (vxor x u.1)=matrixEntry (F:=F) v (vxor x u.1) x:=pauliAction_basis _ _ _
 have hu:pauliAction (add u v) e x=matrixEntry (F:=F) (add u v) x x:=pauliAction_basis _ _ _
 rwa[hv,hu] at h
def traceLeft {n:Nat}(u:Label n)(M:Vec n→Vec n→F):F:=
 sumOn (allStates n) (fun x=>signF (dotBit u.2 (vxor x u.1))*M (vxor x u.1) x)
theorem traceLeft_pauli {n:Nat}(u v:Label n):
 traceLeft (F:=F) u (matrixEntry v)=signF (dotBit u.2 v.1)*tracePauli fullMask (add u v):=by
 unfold traceLeft tracePauli allStates
 rw[←sumOn_mul_left]
 exact sumOn_congr _ _ _ (fun x _=>pauli_product_diag u v x)
theorem traceLeft_density_zero {n:Nat}(G:Label n→Prop)(φ:Label n→F)(u:Label n)(hu:¬G u):
 traceLeft u (densityMatrix G fullMask φ)=0:=by
 classical
 unfold traceLeft densityMatrix
 have he:(fun x:Vec n=>signF (F:=F) (dotBit u.2 (vxor x u.1))*
   ((1/(2:F)^maskCount (fullMask (n:=n)))*sumOn (elems (On G fullMask)) (fun v=>φ v*matrixEntry v (vxor x u.1) x)))=
  (fun x=> (1/(2:F)^maskCount (fullMask (n:=n)))*
   sumOn (elems (On G fullMask)) (fun v=>φ v*(signF (dotBit u.2 (vxor x u.1))*matrixEntry v (vxor x u.1) x))) :=by
   funext x
   let C: F:=1/(2:F)^maskCount (fullMask (n:=n))
   let a: F:=signF (dotBit u.2 (vxor x u.1))
   change a*(C*sumOn (elems (On G fullMask)) (fun v=>φ v*matrixEntry v (vxor x u.1) x))=
    C*sumOn (elems (On G fullMask)) (fun v=>φ v*(a*matrixEntry v (vxor x u.1) x))
   calc
     _=C*(a*sumOn (elems (On G fullMask)) (fun v=>φ v*matrixEntry v (vxor x u.1) x)):=by grind
     _=C*sumOn (elems (On G fullMask)) (fun v=>a*(φ v*matrixEntry v (vxor x u.1) x)):=by rw[sumOn_mul_left]
     _=_:=by
       apply congrArg (fun b=>C*b)
       apply sumOn_congr
       intro v _
       grind
 rw[he,sumOn_mul_left,sumOn_swap]
 have hZero:sumOn (elems (On G fullMask))
   (fun v=>sumOn (allStates n) (fun x=>φ v*(signF (dotBit u.2 (vxor x u.1))*matrixEntry v (vxor x u.1) x)))=0:=by
   rw[←sumOn_zero (elems (On G fullMask))]
   apply sumOn_congr
   intro v hv
   rw[sumOn_mul_left]
   change φ v*traceLeft u (matrixEntry v)=0
   rw[traceLeft_pauli,tracePauli_supported _ _ (full_support _) (by grind)]
   have hvG:G v:=((mem_elems _ _).mp hv).1
   have hNe:add u v≠zero:=by intro hh;exact hu ((add_eq_zero _ _).mp hh ▸ hvG)
   rw[if_neg hNe]
   grind
 rw[hZero]
 grind
#print axioms allStates_support
#print axioms pauli_product_diag
#print axioms traceLeft_pauli
#print axioms traceLeft_density_zero
end R04PauliBellTrace
