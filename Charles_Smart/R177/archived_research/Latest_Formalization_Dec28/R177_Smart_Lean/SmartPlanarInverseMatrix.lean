import SmartPlanarDerivativeCont
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartMatrixLimit SmartCILAssembly SmartRealCompactness SmartWedgeMinimum SmartCILError SmartCompactSequence SmartLogJetCalculus SmartFundamentalLog SmartTraceCompensation SmartPlanarLegendre
set_option linter.unusedSectionVars false
namespace SmartPlanarInverseMatrix
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]

def one2 :Matrix (K:=K) 2 :=mat2 1 0 0 1

theorem fin2_cases (i:Fin 2):i=0∨i=1:=by
  by_cases h:i.val=0
  · left;exact Fin.ext h
  · right;apply Fin.ext;have hi:=i.isLt;omega

theorem matMul2_assoc (A B C:Matrix (K:=K) 2):
    matMul2 (matMul2 A B) C=matMul2 A (matMul2 B C) := by
  funext i j
  simp only [matMul2_apply]
  grind

theorem one2_mul (A:Matrix (K:=K) 2):matMul2 one2 A=A := by
  funext i j
  rcases fin2_cases i with rfl|rfl
  · rw [matMul2_apply];change 1*A 0 j+0*A 1 j=A 0 j;grind
  · rw [matMul2_apply];change 0*A 0 j+1*A 1 j=A 1 j;grind

theorem mul_one2 (A:Matrix (K:=K) 2):matMul2 A one2=A := by
  funext i j
  rcases fin2_cases j with rfl|rfl
  · rw [matMul2_apply];change A i 0*1+A i 1*0=A i 0;grind
  · rw [matMul2_apply];change A i 0*0+A i 1*1=A i 1;grind

theorem inverse_left (A:Matrix (K:=K) 2)(h:det2 A≠0):
    matMul2 (inv2 A) A=one2 := by
  have hc:=Field.mul_inv_cancel h
  funext i j
  rcases fin2_cases i with rfl|rfl <;> rcases fin2_cases j with rfl|rfl <;> rw [matMul2_apply]
  · change (det2 A)⁻¹*A 1 1*A 0 0+(det2 A)⁻¹*(-A 0 1)*A 1 0=1
    unfold det2 at hc ⊢;grind
  · change (det2 A)⁻¹*A 1 1*A 0 1+(det2 A)⁻¹*(-A 0 1)*A 1 1=0
    grind
  · change (det2 A)⁻¹*(-A 1 0)*A 0 0+(det2 A)⁻¹*A 0 0*A 1 0=0
    grind
  · change (det2 A)⁻¹*(-A 1 0)*A 0 1+(det2 A)⁻¹*A 0 0*A 1 1=1
    unfold det2 at hc ⊢;grind

theorem inverse_right (A:Matrix (K:=K) 2)(h:det2 A≠0):
    matMul2 A (inv2 A)=one2 := by
  have hc:=Field.mul_inv_cancel h
  funext i j
  rcases fin2_cases i with rfl|rfl <;> rcases fin2_cases j with rfl|rfl <;> rw [matMul2_apply]
  · change A 0 0*((det2 A)⁻¹*A 1 1)+A 0 1*((det2 A)⁻¹*(-A 1 0))=1
    unfold det2 at hc ⊢;grind
  · change A 0 0*((det2 A)⁻¹*(-A 0 1))+A 0 1*((det2 A)⁻¹*A 0 0)=0
    grind
  · change A 1 0*((det2 A)⁻¹*A 1 1)+A 1 1*((det2 A)⁻¹*(-A 1 0))=0
    grind
  · change A 1 0*((det2 A)⁻¹*(-A 0 1))+A 1 1*((det2 A)⁻¹*A 0 0)=1
    unfold det2 at hc ⊢;grind

theorem inverse_derivative_unique (H B:Matrix (K:=K) 2)(hDet:det2 H≠0)
    (hChain:matMul2 H B=one2):B=inv2 H := by
  calc
    _=matMul2 one2 B:=(one2_mul B).symm
    _=matMul2 (matMul2 (inv2 H) H) B:=by rw [inverse_left H hDet]
    _=matMul2 (inv2 H) (matMul2 H B):=matMul2_assoc _ _ _
    _=inv2 H:=by rw [hChain,mul_one2]

theorem rotated_chain_hessian (H B Q:Matrix (K:=K) 2)(hDet:det2 H≠0)
    (hChain:matMul2 H B=one2)(hRot:Q=matMul2 (matMul2 (trans2 JMat) B) JMat):
    Q=rotatedInv2 H := by
  rw [hRot,inverse_derivative_unique H B hDet hChain]
  rfl

#print axioms inverse_derivative_unique
#print axioms rotated_chain_hessian
end SmartPlanarInverseMatrix
