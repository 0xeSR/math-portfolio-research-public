import scripts.DefectActualEdgeResolventMoments
import Mathlib.Tactic
/-! Conditional moment of a *literal iid-edge cross entry* of the
graph resolvent. This is inside the defect moment expansion; it is not
the high-height graph-to-graph variance of the determinant statistic. -/
noncomputable section
open scoped BigOperators Classical
open Matrix
namespace Vu.DefectActualEdgeWard
open Vu.DefectActualSimpleSwitchRatio Vu.DefectActualRegularSwitchLaw
  Vu.DefectUniformGraphEndpoint Vu.DefectOrientedCovariance
  Vu.DefectActualEdgeResolventMoments Vu.DefectActualSpectralLog

theorem one_endpoint_real {N d : ℕ} (g : RegularGraph N d) (hd : 0<d)
    (f : Fin N→ℝ) (i : Bool) :
    (𝔼 p : OrientedEdge g,f (endpoint i p.1 p.2.val)) = (∑ a,f a)/(N:ℝ) := by
  have hE (F : Fin N→Fin N→ℂ) :
      (𝔼 p : OrientedEdge g,F p.1 p.2.val)=edgeAverage g.val d F := by
    simpa only [edgeAverage,edgeSum,Fintype.card_fin] using orientedEdge_expect g F
  have h := (hE (fun a b=>(f (endpoint i a b):ℂ))).trans
    (endpoint_mean g.val d g.property hd (fun a=>(f a:ℂ)) i)
  rw [Fintype.card_fin] at h
  apply Complex.ofReal_injective
  simpa only [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast] using h

theorem iid_endpoints_real {N d : ℕ} (g : RegularGraph N d) (hd : 0<d)
    (f : Fin N→Fin N→ℝ) (i j : Bool) :
    (𝔼 p : OrientedEdge g,𝔼 q : OrientedEdge g,
      f (endpoint i p.1 p.2.val) (endpoint j q.1 q.2.val)) =
      (∑ a, ∑ b,f a b)/(N:ℝ)/(N:ℝ) := by
  calc
    _ = 𝔼 p : OrientedEdge g, (∑ b,f (endpoint i p.1 p.2.val) b)/(N:ℝ) := by
      apply Finset.expect_congr rfl
      intro p _
      exact one_endpoint_real g hd (f (endpoint i p.1 p.2.val)) j
    _ = (∑ a, ((∑ b,f a b)/(N:ℝ)))/(N:ℝ) :=
      one_endpoint_real g hd (fun a=>(∑ b,f a b)/(N:ℝ)) i
    _ = _ := by simp only [Finset.sum_div]

/-- This fixes the actual mesoscopic cross-entry second moment exactly:
conditioned on the entire graph, no tree approximation and no local-law
event is needed. On Im m≤C this gives C/(N eta) directly. -/
theorem actual_cross_ward {N d : ℕ} (g : RegularGraph N d) (hd : 0<d)
    (η : ℝ) (hη : 0<η) (i j : Bool) :
    (𝔼 p : OrientedEdge g,𝔼 q : OrientedEdge g,
      Complex.normSq ((shifted g η)⁻¹ (endpoint i p.1 p.2.val) (endpoint j q.1 q.2.val))) =
      (signal g η).im/((N:ℝ)*η) := by
  let K:=(shifted g η)⁻¹
  let z:=(η:ℂ)*Complex.I
  have hinv : K*(g.val.adjMatrix ℂ-z • (1:Matrix (Fin N) (Fin N) ℂ))=1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (shifted_det_nonzero g η hη))
  have hz : z.im=η := by simp [z,Complex.mul_im]
  have hw := Vu.DefectWardResolvent.ward_selfadjoint _ K z (hz.symm ▸ hη)
    (shifted_adjacency_hermitian g) hinv
  rw [Vu.DefectWardResolvent.frobenius_trace,hz] at hw
  rw [iid_endpoints_real g hd (fun a b=>Complex.normSq (K a b)) i j,hw]
  change (K.trace.im / η) / (N:ℝ) / (N:ℝ) = (K.trace / (N:ℂ)).im / ((N:ℝ)*η)
  rw [show (N:ℂ)=((N:ℝ):ℂ) by norm_cast, Complex.div_ofReal_im]
  ring

#print axioms iid_endpoints_real
#print axioms actual_cross_ward
end Vu.DefectActualEdgeWard
