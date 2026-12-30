import scripts.DefectActualBondRemainder
import scripts.DefectActualCompressionEnergy
/-! Bind all one-bond error terms to true same-graph old costs, the
actual deleted-bond Ward observable and the original local bad fraction.
The graph mean is squared only after averaging its own oriented edges. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualCappedEdgeMoment Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualOldMarkedCavity Vu.DefectKestenMcKayCavityGlue Vu.DefectActualSourceRescaling Vu.DefectActualHYMarkedDeletion
 Vu.DefectActualLiteralSourceCaps Vu.DefectActualBicyclicFlux Vu.DefectActualSourceDirectedCaps
 Vu.DefectActualUnclippedOldBlock Vu.DefectActualEnsembleFirstVariance Vu.DefectActualNormalizedFirstVariance
 Vu.DefectActualMeanBondPolynomial Vu.DefectActualCappedBondMean Vu.DefectActualBondRemainder
 Vu.DefectActualWeightedCross Vu.DefectActualEdgeResolventMoments Vu.DefectActualConditionalSwitchDrift
 Vu.DefectActualPairedEntryCap Vu.DefectActualLocalStarScale Vu.DefectActualCompressionEnergy
namespace Vu.DefectActualPhysicalBondBudget
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def mask (G:Graph N d) (r:ℕ) (e:OrientedEdge G):Prop:=T G r e.1 e.2.val
def av (G:Graph N d) (η:ℝ) (r:ℕ):ℂ:=𝔼 e:OrientedEdge G,cap G η (mask G r) e
theorem actual (G:Graph N d) (η γ a C:ℝ) (hd:3≤d) (hN:0<N) (hη:0<η) (l R:ℕ):
    let r:=radius d γ η;let ε:=error a C d N l (param d η);let E:=err d r η ε
    let B:=(ε+finiteReferenceConstant d)/factor d;let m:=center d η;let h:=g d η;let p₀:= -m*h
    let K:=(1-2*p₀)*(((η:ℂ)*Complex.I)/(d:ℂ))+2*m
    let P:=fun H:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (H:LocalLaw.RegularGraph N d)
    r≤l → 4*l+1≤R → good R G → P G → 0≤E → E≤1/16 →
    ‖av G η r‖^2≤8*(‖K‖^2*‖signal G η-m‖^2+
      (4*E^2*((𝔼 e:OrientedEdge G,cost G η (0,true) (0,true) e)+(𝔼 e:OrientedEdge G,cost G η (0,false) (0,true) e))+
       128*E^2*edgeScore G η P R+25*(B+1)^2*point G γ η)):=by
  intro r ε E B m h p₀ K P hr hR hg hp hE hE1
  let T₀:=mask G r
  have hx(e:OrientedEdge G)(he:T₀ e):‖u G η e-m‖≤E ∧ ‖v G η e-m‖≤E ∧ ‖p G η e-p₀‖≤E:=by
    have M:=mark_source G r l R η a C hd hη hr hR hg hp e he
    have H:=actual_old G hd η hη (Vu.DefectActualSameMateMean.site e) r l R M.short M.long M.cycles M.trees M.adjacent M.far ε M.law
    have h₁:=H (0,false) (0,false);have h₂:=H (0,true) (0,true);have h₃:=H (0,false) (0,true)
    constructor
    · simpa [u,Vu.DefectActualSameMateMean.site,m,K₀,Matrix.one_apply,Vu.DefectActualPairedEntryCap.J,Vu.DefectActualPairedEntryCap.swap] using h₁
    constructor
    · simpa [v,Vu.DefectActualSameMateMean.site,m,K₀,Matrix.one_apply,Vu.DefectActualPairedEntryCap.J,Vu.DefectActualPairedEntryCap.swap] using h₂
    · simpa [p,Vu.DefectActualSameMateMean.site,m,h,p₀,K₀,Matrix.one_apply,Vu.DefectActualPairedEntryCap.J,Vu.DefectActualPairedEntryCap.swap] using h₃
  have hB(e:OrientedEdge G)(_he:¬T₀ e):‖u G η e‖≤B ∧ ‖v G η e‖≤B ∧ ‖p G η e‖≤B:=
    ⟨literal_global G hd η hη a C l R hR hg hp _ _,literal_global G hd η hη a C l R hR hg hp _ _,literal_global G hd η hη a C l R hR hg hp _ _⟩
  let δ:=fun e:OrientedEdge G=>Vu.DefectActualNormalizedFirstVariance.bad G r e.1
  let W:=fun e:OrientedEdge G=>if good R G ∧ P G ∧ ownClose G e η m h then ‖cavity G e η‖^2 else 0
  have dpos(e:OrientedEdge G):0≤δ e:=by unfold δ Vu.DefectActualNormalizedFirstVariance.bad;split <;> norm_num
  have wpos(e:OrientedEdge G):0≤W e:=by unfold W;split <;> positivity
  have hc(e:OrientedEdge G):budget G η m p₀ T₀ E B e≤4*E^2*probErr G η m p₀ e+128*E^2*W e+25*(B+1)^2*δ e:=by
    by_cases ht:T₀ e
    · have hh:good R G ∧ P G ∧ ownClose G e η m h:=⟨hg,hp,old_ok G r l R η a C hd hη hr hR hg hp e ht hE1⟩
      simp only [budget,if_pos ht,W,if_pos hh]
      apply le_add_of_nonneg_right;exact mul_nonneg (by positivity) (dpos e)
    · have hn:¬(graphBall G.val e.1 (r+2)).IsTree:=fun hh=>ht (local_clean G r _ _ e.2.property hh).1
      simp only [budget,if_neg ht,δ,Vu.DefectActualNormalizedFirstVariance.bad,if_neg hn,mul_one]
      apply le_add_of_nonneg_left
      exact add_nonneg (mul_nonneg (by positivity) (by unfold probErr;positivity)) (mul_nonneg (by positivity) (wpos e))
  have hb:(𝔼 e:OrientedEdge G,δ e)=point G γ η:=vertices G (by omega) _
  have hpr(e:OrientedEdge G):probErr G η m p₀ e=cost G η (0,true) (0,true) e+cost G η (0,false) (0,true) e:=by
    rw [(cost_id G η e).2.2,(cost_id G η e).1];rfl
  have hw:=Finset.expect_le_expect (s:=Finset.univ) (fun e _=>hc e)
  simp_rw [hpr] at hw
  simp only [Finset.expect_add_distrib,←Finset.mul_expect,hb] at hw
  exact (graph_bound G η hη hN hd E B hE (by linarith) T₀ hx hB).trans (mul_le_mul_of_nonneg_left (add_le_add_left hw _) (by norm_num))
#print axioms actual
end Vu.DefectActualPhysicalBondBudget
