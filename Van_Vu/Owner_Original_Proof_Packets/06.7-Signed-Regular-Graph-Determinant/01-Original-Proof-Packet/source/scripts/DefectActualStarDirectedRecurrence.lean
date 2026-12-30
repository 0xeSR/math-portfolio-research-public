import scripts.DefectActualGraphCavityPivot
import scripts.DefectActualComplexNBInverse
/-! The directed edge cavity inverse is linearized with no η-dependent
denominator: the exact nonlinear remainder contains the actual diagonal
deviation once more. Pointwise statement applies to both bond-punctured
and vertex-punctured messages after identifying their physical forcing. -/
noncomputable section
open Filter Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualNonbacktrackingCavity Vu.DefectActualComplexNBInverse Vu.DefectKestenMcKayCavityGlue
  Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualStarDirectedRecurrence
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem linearize (a h U e:ℂ) (ha:a≠0) (hh:h≠0) (hp:a⁻¹=h⁻¹-U-e):
    (a-h)-h^2*U=h^2*e+h*(a-h)*(U+e):=by
  have hw:=congrArg (fun z:ℂ=>a*h*z) hp
  change a*h*a⁻¹=a*h*(h⁻¹-U-e) at hw
  rw [mul_right_comm a h a⁻¹,mul_inv_cancel₀ ha,one_mul,mul_sub,mul_sub,
    mul_assoc a h h⁻¹,mul_inv_cancel₀ hh,mul_one] at hw
  linear_combination -hw
theorem linear_error (a h U e:ℂ) (ha:a≠0) (hh:h≠0) (H δ:ℝ)
    (hhH:‖h‖≤H) (hδ:‖a-h‖≤δ) (hp:a⁻¹=h⁻¹-U-e):
    ‖(a-h)-h^2*U‖≤(H^2+H*δ)*‖e‖+H*δ*‖U‖:=by
  have hH:0≤H:=(norm_nonneg _).trans hhH
  have hD:0≤δ:=(norm_nonneg _).trans hδ
  rw [linearize a h U e ha hh hp]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_pow]
  have hs:=mul_le_mul (mul_le_mul hhH hδ (norm_nonneg _) hH) (norm_add_le U e) (norm_nonneg _) (mul_nonneg hH hD)
  exact (add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hhH 2) (norm_nonneg _)) hs).trans_eq (by ring)
theorem complex_nb (G:Graph N d) (x:Field (N:=N)) (u v:Fin N) (huv:G.val.Adj u v):
    B (G:LocalLaw.RegularGraph N d) x u v=∑w∈(G.val.neighborFinset u).erase v,x w u:=by
  have hv:=(G.val.mem_neighborFinset u v).mpr huv
  exact sub_eq_of_eq_add (Finset.sum_erase_add (G.val.neighborFinset u) (fun w=>x w u) hv).symm
def pred (G:Graph N d) (u v:Fin N):Finset (Fin N):=(G.val.neighborFinset u).erase v
def diagSum (G:Graph N d) (a:Fin N→Fin N→ℂ) (u v:Fin N):ℂ:=∑w∈pred G u v,a w u
theorem pred_const (G:Graph N d) (u v:Fin N) (huv:G.val.Adj u v) (h:ℂ):
    (∑_: pred G u v,h)=((d:ℂ)-1)*h:=by
  have hv:=(G.val.mem_neighborFinset u v).mpr huv
  have hd:0<d:=by rw [←G.property.degree_eq u,←SimpleGraph.card_neighborFinset_eq_degree];exact Finset.card_pos.mpr ⟨v,hv⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,pred,Finset.card_erase_of_mem hv,
    SimpleGraph.card_neighborFinset_eq_degree,G.property.degree_eq,Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
theorem pred_center (G:Graph N d) (u v:Fin N) (huv:G.val.Adj u v) (a:Fin N→Fin N→ℂ) (h:ℂ):
   diagSum G a u v=((d:ℂ)-1)*h+B (G:LocalLaw.RegularGraph N d) (fun i j=>a i j-h) u v:=by
  rw [complex_nb G _ u v huv,Finset.sum_sub_distrib]
  have hc:(∑_∈pred G u v,h)=((d:ℂ)-1)*h:=by
    rw [←pred_const G u v huv h]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe]
  change diagSum G a u v=_+(diagSum G a u v-(∑_∈pred G u v,h))
  rw [hc];abel
theorem actual_edge (G:Graph N d) (u v:Fin N) (huv:G.val.Adj u v) (η:ℝ) (hd:3≤d) (hη:0<η)
    (A:Fin N→Fin N→ℂ) (ha:A u v≠0) (e:ℂ) (H δ:ℝ) (hH:‖g d η‖≤H) (hdif:‖A u v-g d η‖≤δ)
    (he:(A u v)⁻¹=-(η:ℂ)*Complex.I-diagSum G A u v-e):
    let x:=fun i j=>A i j-g d η
    ‖x u v+((cavityU d η)^2:ℝ)*B (G:LocalLaw.RegularGraph N d) x u v‖≤
      (H^2+H*δ)*‖e‖+H*δ*‖B (G:LocalLaw.RegularGraph N d) x u v‖:=by
  intro x
  let Z:=B (G:LocalLaw.RegularGraph N d) x u v
  have hs:=spectral_point d η hd hη
  have hp:(A u v)⁻¹=(g d η)⁻¹-Z-e:=by
    rw [he,pred_center G u v huv A (g d η)]
    dsimp only [Z,x]
    push_cast at hs
    linear_combination hs
  have hsq:(g d η)^2=-(((cavityU d η)^2:ℝ):ℂ):=by unfold g;rw [mul_pow,Complex.I_sq,Complex.ofReal_pow];ring
  have hw:=linear_error (A u v) (g d η) Z e ha (g_ne_zero d η hd hη) H δ hH hdif hp
  simpa only [hsq,neg_mul,sub_neg_eq_add,Z,x] using hw
#print axioms linearize
#print axioms linear_error
#print axioms actual_edge
end Vu.DefectActualStarDirectedRecurrence
