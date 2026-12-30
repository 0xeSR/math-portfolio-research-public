import R141ContinuousHullNormal
import R141LocalVolumeVariance
namespace R141ActualSignatureMesh
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141ReachableMarkBounds R141PoissonMarked R141PoissonCovariance R141MarkedEmptiness R141ScaleExponential R141ScaleLocalization R141CapSupport R141RealExponential R141ActualHullLocalization R141QuantizedMarks R141CapSignatureQuantization R141LocalVolumeVariance SmartMatrixLimit SmartCompactSequence
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem actual_body_signature_mesh (sup:SupExists (K:=K)){d:Nat}
 (A:V (K:=K) d→Prop)(R:K)(hR:0≤R)(hBox:Box R A)
 (P:Expectation {x:V (K:=K) d // A x} K)(x0:{x:V (K:=K) d // A x})
 (hBall:∀eps (c:{x:V (K:=K) d // A x}),P.valid (indicator (fun x=>CoordNear eps x.val c.val)))
 (E:List (V (K:=K) d→Prop))(hE:∀B,B∈E→P.valid (indicator (fun x=>B x.val))):
 ∃N:Nat→Nat,∃Q:(n:Nat)→{x:V (K:=K) d // A x}→Fin (N n),
 ∃rep:(n:Nat)→Fin (N n)→{x:V (K:=K) d // A x},
 ∃eps:Nat→K,(∀j,0≤eps j)∧(∀j,eps j≤1)∧Conv eps 0∧
 (∀j i,P.valid (fiberInd (Q j) i))∧(∀j x,CoordNear (eps j) x.val (rep j (Q j x)).val)∧
 (∀j B,B∈E→∀x,B (rep j (Q j x)).val↔B x.val):=by
 let X:Type:={x:V (K:=K) d // A x}
 let eps:=fun j:Nat=>((j+1:Nat):K)⁻¹
 let δ:=fun j=>eps j/2
 have hEps:∀j,0<eps j:=fun j=>Field.IsOrdered.inv_pos_iff.mpr (cast_succ_positive j)
 have hEps1:∀j,eps j≤1:=by
   intro j
   have hn:1≤((j+1:Nat):K):=by have h:=nat_nonnegative (K:=K) j;grind
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hn (Std.le_of_lt (hEps j))
   have hh:((j+1:Nat):K)*eps j=1:=Field.mul_inv_cancel (cast_succ_nonzero j)
   rw[hh] at h;grind
 have hδ:∀j,0<δ j:=by intro j;have h:=hEps j;unfold δ;grind
 have hNets:∀j,∃m:Nat,∃c:Fin m→X,∀x:X,∃i,CoordNear (δ j) x.val (c i).val:=fun j=>finite_coord_net sup A R (δ j) hR (hδ j) hBox
 let m0:=fun j=>Classical.choose (hNets j)
 let centers:=fun j=>Classical.choose (Classical.choose_spec (hNets j))
 have hNet:∀j (x:X),∃i,CoordNear (δ j) x.val (centers j i).val:=fun j=>Classical.choose_spec (Classical.choose_spec (hNets j))
 let q0:=fun j=>firstQuantizer A (δ j) (centers j) (hNet j)
 have hQ0:∀j i,P.valid (fiberInd (q0 j) i):=fun j=>first_quantizer_valid A (δ j) (centers j) (hNet j) P (fun i=>hBall (δ j) (centers j i))
 have hNear0:∀j (x:X),CoordNear (δ j) x.val (centers j (q0 j x)).val:=fun j x=>(first_quantizer_spec A (δ j) (centers j) (hNet j) x).1
 let hQuant:=fun j=>refined_all_list_mass P x0 (fun x=>x.val) (q0 j) (centers j) (δ j) (hNear0 j) E (hQ0 j) hE
 let N:=fun j=>Classical.choose (hQuant j)
 let Q:=fun j=>Classical.choose (Classical.choose_spec (hQuant j))
 let rep:=fun j=>Classical.choose (Classical.choose_spec (Classical.choose_spec (hQuant j)))
 have hSpec:=fun j=>Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hQuant j)))
 refine ⟨N,Q,rep,eps,fun j=>Std.le_of_lt (hEps j),hEps1,reciprocal_null sup,fun j=>(hSpec j).1,?_,fun j=>(hSpec j).2.2.1⟩
 intro j x
 have h:CoordNear (δ j+δ j) x.val (rep j (Q j x)).val:=(hSpec j).2.1 x
 have he:δ j+δ j=eps j:=by unfold δ;grind
 rw[he] at h
 exact h
end R141ActualSignatureMesh
#print axioms R141ActualSignatureMesh.actual_body_signature_mesh

