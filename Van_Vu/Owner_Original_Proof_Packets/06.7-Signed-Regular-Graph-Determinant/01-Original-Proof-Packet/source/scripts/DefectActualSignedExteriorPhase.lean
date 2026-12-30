import GeneralizedBulk.Graph.ExteriorSwitching
import Vu.DefectChargedPhase
/-! At the actual switched vertices, the exterior charge is the phase of
the determinant of the untouched outside graph minor, not just a scalar
suggested by the limiting Schur identity. -/
noncomputable section
open Matrix GeneralizedBulk.Graph Vu.DefectChargedPhase
open scoped Classical
namespace Vu.DefectActualSignedExteriorPhase
attribute [local instance] outsideFintype
variable {V m:Type*}[Fintype V][Fintype m][DecidableEq V][DecidableEq m]
theorem block {n:Type*}[Fintype n][DecidableEq n] (A:Matrix m m ℂ)(B:Matrix m n ℂ)(C:Matrix n m ℂ)(D:Matrix n n ℂ)
 (hD:IsUnit D)(hF:IsUnit (fromBlocks A B C D)):
 (fromBlocks A B C D).det * (((fromBlocks A B C D)⁻¹).submatrix Sum.inl Sum.inl).det=D.det:=by
 have hS:=schurComplement_isUnit A B C D hD hF
 rw [inverse_boundary_eq_schurInverse A B C D hD hS]
 cases hD.nonempty_invertible
 rw [det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv]
 change D.det*(schurComplement A B C D).det*(schurComplement A B C D)⁻¹.det=D.det
 rw [mul_assoc,mul_comm (schurComplement A B C D).det,Matrix.det_nonsing_inv_mul_det _ ((Matrix.isUnit_iff_isUnit_det _).mp hS),mul_one]
theorem minor (H:Matrix V V ℂ)(hH:H.IsHermitian)(e:m→V)(he:Function.Injective e)(z:ℂ)(hz:z.im≠0):
 (H-z • 1).det * (((H-z • 1)⁻¹).submatrix e e).det=
 (H.submatrix (fun v:Outside e=>(v:V)) (fun v:Outside e=>(v:V))-z • 1).det:=by
 let K:=H-z • (1:Matrix V V ℂ);let v:=fun a:Outside e=>(a:V)
 let A:=K.submatrix e e;let B:=K.submatrix e v;let C:=K.submatrix v e;let D:=K.submatrix v v
 let q:=boundaryEquiv e he
 have hsplit:K.submatrix q q=fromBlocks A B C D:=boundary_reindex K e he
 have hdet:(fromBlocks A B C D).det=K.det:=by rw [←hsplit,det_submatrix_equiv_self]
 have hD:D=H.submatrix v v-z • 1:=by
   ext i j;simp only [D,K,v,submatrix_apply,sub_apply,smul_apply,smul_eq_mul,one_apply,Subtype.coe_inj]
 have hDu:IsUnit D:=hD ▸ hermitian_shift_isUnit _ (hH.submatrix v) z hz
 have hFu:IsUnit (fromBlocks A B C D):=by rw [Matrix.isUnit_iff_isUnit_det,hdet];exact (Matrix.isUnit_iff_isUnit_det _).mp (hermitian_shift_isUnit H hH z hz)
 have hinv:((fromBlocks A B C D)⁻¹).submatrix Sum.inl Sum.inl=K⁻¹.submatrix e e:=by
   rw [←hsplit,Matrix.inv_submatrix_equiv];rfl
 have hh:=block A B C D hDu hFu;rw [hdet,hinv,hD] at hh;exact hh
def exterior (G:SimpleGraph V)(e:Fin 4→V)(z:ℂ):ℂ:=
 unitPhase ((G.adjMatrix ℂ-z • 1).det)*unitPhase (graphBoundary G e z).det
theorem ident (G:SimpleGraph V)(e:Fin 4→V)(he:Function.Injective e)(z:ℂ)(hz:z.im≠0):
 exterior G e z=unitPhase (((G.adjMatrix ℂ).submatrix (fun v:Outside e=>(v:V)) (fun v:Outside e=>(v:V))-z • 1).det):=by
 unfold exterior;rw [←unitPhase_mul];exact congrArg unitPhase (minor _ (graphAdjacency_isHermitian G) e he z hz)
theorem swap (G:SimpleGraph V)(e:Fin 4→V)(z:ℂ):exterior G (e ∘ swapPartners) z=exterior G e z:=by
 have h:graphBoundary G (e ∘ swapPartners) z=(graphBoundary G e z).submatrix swapPartners swapPartners:=rfl
 unfold exterior;rw [h,det_submatrix_equiv_self]
theorem actual {N d:ℕ}(s:EdgePairState N d)(z:ℂ)(hz:z.im≠0):
 exterior (proposalSwitch s).val.1 (proposalSwitch s).val.2 z=exterior s.val.1 s.val.2 z:=by
 by_cases h:Accepted s
 · rw [proposalSwitch,dif_pos h]
   change exterior (switchGraph s.val.1 s.val.2) (s.val.2 ∘ swapPartners) z=_
   rw [swap,ident _ _ h.1 _ hz,ident _ _ h.1 _ hz,switchGraph_outsideMinor]
 · rw [proposalSwitch,dif_neg h]
#print axioms minor
#print axioms actual
end Vu.DefectActualSignedExteriorPhase
