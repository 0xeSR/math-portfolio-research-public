import scripts.DefectActualEdgeWard
import Mathlib.Tactic
/-! Exact conditional graph identities for the stochastic same-size cavity
surgery and weighted alternate-matching drift: arbitrary weights measurable
on one full marked edge, and a fixed-root (not only graph-averaged) Ward law. -/
noncomputable section
open scoped BigOperators Classical
open Matrix
namespace Vu.DefectActualWeightedCross
open Vu.DefectActualSimpleSwitchRatio Vu.DefectActualRegularSwitchLaw
  Vu.DefectUniformGraphEndpoint Vu.DefectOrientedCovariance
  Vu.DefectActualEdgeResolventMoments Vu.DefectActualEdgeWard Vu.DefectActualSpectralLog
variable {N d : ℕ} (g : RegularGraph N d)
abbrev site (i : Bool) (e : OrientedEdge g) : Fin N:=endpoint i e.1 e.2.val
abbrev resolvent (η : ℝ) : Matrix (Fin N) (Fin N) ℂ:=(shifted g η)⁻¹
def R0 (η : ℝ) : ℂ:=1/((N:ℂ)*((d:ℂ)-(η:ℂ)*Complex.I))

theorem edge_expect_C (f : Fin N→Fin N→ℂ) :
    (𝔼 p : OrientedEdge g,f p.1 p.2.val)=edgeAverage g.val d f := by
  simpa only [edgeAverage,edgeSum,Fintype.card_fin] using orientedEdge_expect g f

theorem one_endpoint_C (hd : 0<d) (f : Fin N→ℂ) (i : Bool) :
    (𝔼 p : OrientedEdge g,f (site g i p)) = (∑ a,f a)/(N:ℂ) := by
  exact (edge_expect_C g (fun a b=>f (endpoint i a b))).trans
    (by simpa [Fintype.card_fin] using endpoint_mean g.val d g.property hd f i)

theorem uniform_row (η : ℝ) (hη : 0<η) (a : Fin N) :
    ∑ b,resolvent g η a b = 1/((d:ℂ)-(η:ℂ)*Complex.I) := by
  let z:=(η:ℂ)*Complex.I
  have hz : (d:ℂ)-z≠0 := by
    intro H
    have hr:=congrArg Complex.im H
    simp [z,Complex.mul_im] at hr
    linarith
  apply resolvent_row_sum g.val d g.property _ _ hz _ a
  rw [regular_complex_adj]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (shifted_det_nonzero g η hη))

theorem fixed_cross_mean (hd : 0<d) (η : ℝ) (hη : 0<η) (a : Fin N) (i : Bool) :
    (𝔼 q : OrientedEdge g,resolvent g η a (site g i q))=R0 (N:=N) (d:=d) η := by
  rw [one_endpoint_C g hd (resolvent g η a) i,uniform_row g η hη]
  unfold R0
  rw [div_div,mul_comm (d-((η:ℂ)*Complex.I):ℂ)]

/-- Exactly one full-edge coefficient inside the iid cross expectation;
no assumption it depends on only one endpoint, and no independence after
conditioning on a good-event restriction. -/
theorem left_weighted (hd : 0<d) (η : ℝ) (hη : 0<η)
    (f : OrientedEdge g→ℂ) (i j : Bool) :
    (𝔼 p : OrientedEdge g,𝔼 q : OrientedEdge g,f p*resolvent g η (site g i p) (site g j q))=
      (𝔼 p : OrientedEdge g,f p)*R0 (N:=N) (d:=d) η := by
  simp_rw [← Finset.mul_expect,fixed_cross_mean g hd η hη,← Finset.expect_mul]

theorem right_weighted (hd : 0<d) (η : ℝ) (hη : 0<η)
    (f : OrientedEdge g→ℂ) (i j : Bool) :
    (𝔼 p : OrientedEdge g,𝔼 q : OrientedEdge g,f q*resolvent g η (site g i p) (site g j q))=
      (𝔼 q : OrientedEdge g,f q)*R0 (N:=N) (d:=d) η := by
  rw [Finset.expect_comm]
  simpa only [shifted_inverse_symmetric g η (site g i _) (site g j _)] using
    left_weighted g hd η hη f j i

set_option maxHeartbeats 1200000 in
theorem iid_cross_product_trace (hd : 0<d) (K L : Matrix (Fin N) (Fin N) ℂ)
    (hL : L.transpose=L) (i i' j j' : Bool) :
    (𝔼 p : OrientedEdge g,𝔼 q : OrientedEdge g,
      K (site g i p) (site g j q)*L (site g i' p) (site g j' q))=
      Matrix.trace (kernel g.val d i i'*K*kernel g.val d j j'*L)/(N:ℂ)^2 := by
  let F:=fun (a b c e : Fin N)=>K (endpoint i a b) (endpoint j c e)*
    L (endpoint i' a b) (endpoint j' c e)
  calc
    _ = 𝔼 p : OrientedEdge g,edgeAverage g.val d (F p.1 p.2.val) := by
      apply Finset.expect_congr rfl
      intro p _
      exact edge_expect_C g (F p.1 p.2.val)
    _ = edgeAverage g.val d (fun a b=>edgeAverage g.val d (F a b)) :=
      edge_expect_C g (fun a b=>edgeAverage g.val d (F a b))
    _ = _ := by
      simpa only [F,Fintype.card_fin] using iid_covariance_trace g.val d g.property hd K L hL i i' j j'

theorem fixed_column_ward (hd : 0<d) (η : ℝ) (hη : 0<η) (a : Fin N) (j : Bool) :
    (𝔼 q : OrientedEdge g,Complex.normSq (resolvent g η a (site g j q))) =
      (resolvent g η a a).im/((N:ℝ)*η) := by
  let K:=resolvent g η
  let A:=g.val.adjMatrix ℂ
  let z:=(η:ℂ)*Complex.I
  have hinv : K*(A-z • (1:Matrix (Fin N) (Fin N) ℂ))=1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (shifted_det_nonzero g η hη))
  have hstar:=Vu.DefectWardResolvent.conjugate_inverse A K z (shifted_adjacency_hermitian g) hinv
  have hdif:=congrArg (fun M : Matrix (Fin N) (Fin N) ℂ =>(M a a).im)
    (Vu.DefectWardResolvent.resolvent_difference A K Kᴴ z (star z) hinv hstar)
  have hdiag : (K*Kᴴ) a a=((∑ b,Complex.normSq (K a b):ℝ):ℂ) := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,
      Complex.ofReal_sum]
  change (K a a-(Kᴴ) a a).im=((z-star z)*(K*Kᴴ) a a).im at hdif
  rw [hdiag] at hdif
  simp [Matrix.conjTranspose_apply,Complex.star_def,z,Complex.mul_im] at hdif
  rw [one_endpoint_real g hd (fun b=>Complex.normSq (K a b)) j]
  change (∑ b,Complex.normSq (K a b))/(N:ℝ)= (K a a).im/((N:ℝ)*η)
  have hsum : (∑ b,Complex.normSq (K a b))=(K a a).im/η := by
    apply (eq_div_iff hη.ne').2
    linarith only [hdif]
  rw [hsum]
  ring

#print axioms fixed_cross_mean
#print axioms left_weighted
#print axioms right_weighted
#print axioms iid_cross_product_trace
#print axioms fixed_column_ward
end Vu.DefectActualWeightedCross
