import scripts.DefectActualHYBottomGap
import scripts.DefectKestenMcKayCavityGlue
/-! Uniform nonbacktracking cavity coercivity on the actual regular-graph
ensemble at *all* imaginary heights; the exceptional mass on Ω is bounded
by the published Huang--Yau rigidity source, independently rebuilt. -/
noncomputable section
open Filter LocalLaw
open scoped BigOperators Classical Topology
open Vu.DefectActualNonbacktrackingCavity Vu.DefectActualHYBottomGap Vu.DefectActualHYGeometryTransfer
  Vu.DefectUniformGraphEndpoint Vu.DefectTransportCoefficient Vu.DefectKestenMcKayCavityGlue
namespace Vu.DefectActualNativeNBInverse
variable {d N:ℕ}
def c (d:ℕ):ℝ:=min (1/4) (gap d/(2*((d:ℝ)-1)))
def factor (d:ℕ):ℝ:=32*((c d)^2+4*(d:ℝ)^2)/(c d)^2
theorem pos (hd:3≤d):0<c d:=by
  unfold c;apply lt_min (by norm_num)
  exact div_pos (gap_pos hd) (by
    have hh:(3:ℝ)≤d:=by exact_mod_cast hd
    linarith)
def good (g:LocalLaw.RegularGraph N d):Prop:=∀η:ℝ,0<η→∀ x r:Fin N→Fin N→ℝ,
    (∀u v,g.graph.Adj u v→x u v+(cavityU d η)^2*nb g x u v=r u v)→enorm2 g x≤factor d*enorm2 g r
theorem derive (hd:3≤d) (g:LocalLaw.RegularGraph N d) (hg:Bottom g):good g:=by
  intro η hη x r he
  let t:ℝ:=(cavityU d η)^2
  have hq:(2:ℝ)≤(d:ℝ)-1:=by
    have hh:(3:ℝ)≤d:=by exact_mod_cast hd
    linarith
  have ht:0≤t:=sq_nonneg _
  have hqt:((d:ℝ)-1)*t≤1:=by
    have hp:=cavity_quadratic d η hd hη
    have hu:=Vu.DefectTransportCoefficient.cavityU_pos d η hd hη.le
    dsimp [t];nlinarith [mul_nonneg hη.le hu.le]
  have hhalf:t≤1/2:=by nlinarith [mul_le_mul_of_nonneg_right hq ht]
  have hD:c d≤1+((d:ℝ)-1)*t^2+t*(-(d:ℝ)+gap d):=by
    exact (positive_denominator hq ht hqt (gap_pos hd)).trans_eq (by ring)
  have hw:=nonbacktracking_inverse g x r t (gap d) (c d) ht (pos hd) hD he hg
  have hx:0≤enorm2 g x:=by unfold enorm2;positivity
  have hr:0≤enorm2 g r:=by unfold enorm2;positivity
  have hh:t^2≤1/4:=by nlinarith [mul_self_le_mul_self ht hhalf]
  have h4:t^4≤1:=by nlinarith [sq_nonneg (t^2),mul_self_le_mul_self (sq_nonneg t) hh]
  have lo:(c d)^2/4≤(c d)^2*(1-t^2)^2:=by
    have hs:(1/4:ℝ)≤(1-t^2)^2:=by nlinarith [sq_nonneg (1/2-t^2)]
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (c d))]
  have hi:4*(1+t^2)*((c d)^2+2*(d:ℝ)^2*(t^2+t^4))≤8*((c d)^2+4*(d:ℝ)^2):=by
    have h1:4*(1+t^2)≤8:=by linarith
    have h2:(c d)^2+2*(d:ℝ)^2*(t^2+t^4)≤(c d)^2+4*(d:ℝ)^2:=by
      nlinarith [mul_le_mul_of_nonneg_left (show t^2+t^4≤2 by linarith) (by positivity : 0≤2*(d:ℝ)^2)]
    exact mul_le_mul h1 h2 (by positivity) (by norm_num)
  have h: (c d)^2/4*enorm2 g x≤8*((c d)^2+4*(d:ℝ)^2)*enorm2 g r:=
    (mul_le_mul_of_nonneg_right lo hx).trans (hw.trans (mul_le_mul_of_nonneg_right hi hr))
  unfold factor
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos (pos hd))]
  linarith

theorem overwhelming (d D:ℕ) (c₀:ℝ) (hd:3≤d) (hc:0<c₀) (hc1:c₀<1):
    ∀ᶠ N:ℕ in atTop,Nonempty (LocalLaw.RegularGraph N d)→
      mass (fun g:LocalLaw.RegularGraph N d=>Ω (logarithmicRadius (c₀/4) d N) g ∧ ¬good g)≤2/(N:ℝ)^D:=by
  filter_upwards [source_gap_overwhelming d D c₀ hd hc hc1] with N hw
  intro hn
  apply le_trans (eventMass_mono _ LocalLaw.RegularGraph.weight_nonnegative _) (hw hn)
  rintro g ⟨hΩ,hbad⟩
  exact ⟨hΩ,fun h=>hbad (derive hd g h)⟩
#print axioms derive
#print axioms overwhelming
end Vu.DefectActualNativeNBInverse
