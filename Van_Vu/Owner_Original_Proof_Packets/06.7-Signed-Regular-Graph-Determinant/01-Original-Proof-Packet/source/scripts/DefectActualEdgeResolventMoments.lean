import scripts.DefectActualSimpleSwitchRatio
import Vu.DefectOrientedCovariance
import Vu.DefectWardResolvent
import Mathlib.Tactic

/-! Exact conditional resolvent means at the literal oriented graph edge
and at two independently sampled oriented edges. Fixed-graph formulas, not
a weighted stochastic approximation or claim of the full fluctuation law. -/
noncomputable section
open scoped BigOperators Classical
open Matrix
namespace Vu.DefectActualEdgeResolventMoments
open Vu.DefectActualSimpleSwitchRatio Vu.DefectActualRegularSwitchLaw
  Vu.DefectUniformGraphEndpoint Vu.DefectOrientedCovariance

def signal {N d : ℕ} (g : RegularGraph N d) (η : ℝ) : ℂ :=
  (shifted g η)⁻¹.trace / (N:ℂ)

theorem trace_edge_sum {N d : ℕ} (g : RegularGraph N d) (K : Matrix (Fin N) (Fin N) ℂ) :
    (∑ a, ∑ b ∈ g.val.neighborFinset a, K a b)=(K*g.val.adjMatrix ℂ).trace := by
  simp [Matrix.trace, SimpleGraph.mul_adjMatrix_apply]

/-- On a uniform oriented edge O=(a,b) of a fixed regular graph,
E K_ab=(1+z m)/d, exactly (including the N^{-1} corrections through m). -/
theorem one_edge_mean {N d : ℕ} (g : RegularGraph N d) (η : ℝ)
    (hN : 0<N) (hd : 0<d) (hη : 0<η) :
    (𝔼 e : OrientedEdge g, (shifted g η)⁻¹ e.1 e.2.val)=
      (1+((η:ℂ)*Complex.I)*signal g η)/(d:ℂ) := by
  let K:=(shifted g η)⁻¹
  let z:=(η:ℂ)*Complex.I
  have hinv : K*(g.val.adjMatrix ℂ-z • (1:Matrix (Fin N) (Fin N) ℂ))=1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (shifted_det_nonzero g η hη))
  have hk := Vu.DefectWardResolvent.right_action _ K z hinv
  rw [orientedEdge_expect, trace_edge_sum]
  change (K*g.val.adjMatrix ℂ).trace / (d:ℂ)/(N:ℂ)=_
  rw [hk,Matrix.trace_add,Matrix.trace_one,Matrix.trace_smul]
  change ((Fintype.card (Fin N):ℂ)+z*K.trace)/(d:ℂ)/(N:ℂ) = (1+z*(K.trace/(N:ℂ)))/(d:ℂ)
  rw [Fintype.card_fin]
  have hN' : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  have hd' : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  field_simp [hN',hd']; ring_nf; simp

theorem regular_complex_adj {N d : ℕ} (g : RegularGraph N d) :
    complexAdj g.val=g.val.adjMatrix ℂ := by ext i j; rfl

set_option maxHeartbeats 650000 in
theorem cross_edge_mean {N d : ℕ} (g : RegularGraph N d) (η : ℝ)
    (hN : 0<N) (hd : 0<d) (hη : 0<η) (i j : Bool) :
    (𝔼 p : OrientedEdge g, 𝔼 q : OrientedEdge g,
      (shifted g η)⁻¹ (endpoint i p.1 p.2.val) (endpoint j q.1 q.2.val))=
        1/((N:ℂ)*((d:ℂ)-(η:ℂ)*Complex.I)) := by
  let K:=(shifted g η)⁻¹
  let z:=(η:ℂ)*Complex.I
  have hz : (d:ℂ)-z≠0 := by
    intro hh
    have hv := congrArg Complex.im hh
    simp [z,Complex.mul_im] at hv
    linarith
  have hinv : K*(complexAdj g.val-z • (1:Matrix (Fin N) (Fin N) ℂ))=1 := by
    rw [regular_complex_adj]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (shifted_det_nonzero g η hη))
  have H := iid_resolvent_mean g.val d g.property hd (by simpa using hN) K z hz hinv i j
  rw [Fintype.card_fin] at H
  have hE (f : Fin N→Fin N→ℂ) :
      (𝔼 p : OrientedEdge g,f p.1 p.2.val)=edgeAverage g.val d f := by
    simpa only [edgeAverage,edgeSum,Fintype.card_fin] using orientedEdge_expect g f
  calc
    _ = 𝔼 p : OrientedEdge g, edgeAverage g.val d
        (fun c e=>K (endpoint i p.1 p.2.val) (endpoint j c e)) := by
      apply Finset.expect_congr rfl
      intro p _
      exact hE (fun c e=>K (endpoint i p.1 p.2.val) (endpoint j c e))
    _ = edgeAverage g.val d (fun a b=>edgeAverage g.val d
        (fun c e=>K (endpoint i a b) (endpoint j c e))) :=
      hE (fun a b=>edgeAverage g.val d (fun c e=>K (endpoint i a b) (endpoint j c e)))
    _ = _ := H

#print axioms one_edge_mean
#print axioms cross_edge_mean
end Vu.DefectActualEdgeResolventMoments
