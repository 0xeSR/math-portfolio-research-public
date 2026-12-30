import scripts.DefectActualAlternateRational
import scripts.DefectAlternateNormedJet
import scripts.DefectActualChartLogCap
/-! For a literal accepted graph switch the full nonlinear marked
numerator differs from its explicit quadratic iid proxy by at most
K ε times the sum of the ten physical old/cross entry variances. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualConditionalSwitchDrift
 Vu.DefectActualTreeCavityNormalization Vu.DefectActualOldMarkedCavity Vu.DefectKestenMcKayCavityGlue
 Vu.DefectActualPairedEntryCap Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps Vu.DefectActualSourceRescaling
 Vu.DefectActualOldOnlyWard Vu.DefectActualOrdinaryHYGeometry Vu.DefectActualOrdinaryRejection
 Vu.DefectActualMarkedStarGeometry Vu.DefectActualDeletedPairComparison Vu.DefectActualAlternateLinearMean
 Vu.DefectActualAlternateCoordinates Vu.DefectActualAlternateRational Vu.DefectAlternateNumeratorJet
namespace Vu.DefectActualAlternateAcceptedRemainder
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def rows:Fin 10 → I 2:=![(0,false),(0,true),(0,false),(1,false),(1,true),(1,false),(0,false),(0,true),(0,false),(0,true)]
def cols:Fin 10 → I 2:=![(0,false),(0,true),(0,true),(1,false),(1,true),(1,true),(1,false),(1,true),(1,true),(1,false)]
theorem entry (s:Proposal N d) (η:ℝ) (k:Fin 10):
  let m:=center d η;let h:=g d η;let p:=p₀ d η
  dev s η m p k=raw (graphOf s) ((η:ℂ)*Complex.I) (v₂ s (rows k)) (v₂ s (cols k))-K₀ m h (rows k) (cols k):=by
  intro m h p;rw [entries]
  fin_cases k <;> simp [rows,cols,coords,Vu.DefectActualAlternateRational.tree,m,h,p,p₀,v₂,K₀,Vu.DefectActualPairedEntryCap.J,Vu.DefectActualPairedEntryCap.swap,Matrix.one_apply]
  all_goals rfl
theorem cap (s:Proposal N d) (hd:3≤d) (η a C:ℝ) (hη:0<η) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R):
    let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
    let E:=err d r η (error a C d N l (param d η));let q:=admiss R r P
    0≤E → guard q s → ‖dev s η (center d η) (p₀ d η)‖≤E:=by
  intro P E q hE hh
  have hg:=hh.2.1.1;have hp:=hh.2.1.2.2
  have hz:0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd)
  have trees(i:I 2):(graphBall (graphOf s).val (v₂ s i) (r+1)).IsTree:=by
    apply tree_move _ _ _ _ (step s i)
    change (graphBall (graphOf s).val (if i.1=0 then Vu.DefectActualRegularSwitchLaw.a s else c s) (r+2)).IsTree
    rcases i with ⟨u,k⟩;fin_cases u
    · exact hp.1
    · exact hp.2.1
  apply (pi_norm_le_iff_of_nonneg hE).mpr;intro k;rw [entry]
  exact actual_old (graphOf s) hd η hη (v₂ s) r l R hr hR hg trees (mates s) (different s r hp) _
    (fun i j=>literal_pairs _ hd a C l _ hz hh.2.1.2.1 _ _) (rows k) (cols k)
theorem actual:∃K:ℝ,0≤K ∧∀N d:ℕ,∀(s:Proposal N d)(η a C:ℝ)(r l R:ℕ)(hd:3≤d)(hη:0<η),
  let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a C d N l (param d η));let q:=admiss R r P
  let m:=center d η;let p:=p₀ d η;let x:=dev s η m p
  r≤l → 4*l+1≤R → 0≤E → 168*E≤1/2 → ∀hh:guard q s,
  ‖cavityNumerator (switchedGraph s hh.1) η (newEdge s hh.1)-jet m p 1 x‖≤K*E*(∑i,‖x i‖^2):=by
  obtain ⟨K,hK,hw⟩:=Vu.DefectAlternateNormedJet.actual
  refine ⟨K,hK,?_⟩;intro N d s η a C r l R hd hη P E q m p x hr hR hE hsmall hh
  have h₁:E≤1:=by linarith
  have hm:=center_norm d η hd hη;have hg:=cavity_norm d η hd hη
  have hp:‖p‖≤1:=by unfold p p₀;rw [norm_mul,norm_neg];simpa only [one_mul] using mul_le_mul hm hg (norm_nonneg _) zero_le_one
  have hq:Vu.DefectActualAlternateNumerator.q m m p=0:=by
    have hz:=Vu.DefectActualMeanBondPolynomial.center_zero m (g d η) (center_law d η hd hη)
    change (1-(-m*g d η))*(-m*g d η)+m*m=0;linear_combination hz
  have he:=cap s hd η a C hη r l R hr hR hE hh
  have hr':graphRatio (switchEquiv N d q) graphOf η s=den m p 1 x:=by
    rw [graphRatio_accepted_compression _ _ _ hη hh.1 hh.2,actual_switch_det_polynomial]
    dsimp only [x];rw [entries,(evaluated (coords s η) m p).2];rfl
  have hc:=Vu.DefectActualChartLogCap.ratio_cap s hd η a C hη r l R hr hR hE h₁
  change ‖graphRatio (switchEquiv N d q) graphOf η s-1‖≤168*E at hc
  rw [hr'] at hc
  have hh₁:=norm_sub_le (den m p 1 x) (den m p 1 x-1)
  rw [sub_sub_cancel,norm_one] at hh₁
  rw [Vu.DefectActualAlternateRational.actual s hh.1 η hη m p]
  exact hw m p x E hq hm hp he h₁ (by linarith only [hh₁,hc,hsmall])
#print axioms entry
#print axioms cap
#print axioms actual
end Vu.DefectActualAlternateAcceptedRemainder
