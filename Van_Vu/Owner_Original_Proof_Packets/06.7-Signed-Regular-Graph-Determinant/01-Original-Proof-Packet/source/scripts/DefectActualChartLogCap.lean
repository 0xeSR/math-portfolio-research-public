import scripts.DefectActualTraceMovedCap
/-! At both ends of an actual admissible switch the raw determinant stays close to one. The involution converts this directly to a two-sided real logarithmic bound, without an inverse-tail assumption. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualOldMarkedCavity Vu.DefectKestenMcKayCavityGlue Vu.DefectActualPairedEntryCap
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps Vu.DefectActualSourceRescaling
 Vu.DefectActualOldOnlyWard Vu.DefectActualOrdinaryHYGeometry Vu.DefectActualOrdinaryRejection
 Vu.DefectActualMarkedStarGeometry Vu.DefectActualDeletedPairComparison Vu.DefectActualRestrictedTraceTest
 Vu.DefectMesoscopicInversionTest Vu.DefectMesoscopicQuadraticCenter Vu.DefectActualMeanBondPolynomial
open Vu.DefectActualTraceMovedCap
namespace Vu.DefectActualChartLogCap
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
variable {N d:ℕ}
theorem determinant (Q:Block) (m h:ℂ) (E:ℝ) (hE:0≤E) (hE1:E≤1) (hm:‖m‖≤1) (hh:‖h‖≤1) (hl:h*(1+m*h)=m)
    (hcap:∀i j,‖Q i j-K₀ m h i j‖≤E):‖detₛ (x Q) (y Q) (z Q)-1‖≤168*E:=by
  let T:Block:=K₀ m h
  have ho:=tree m h hl;have hc:=coordinates Q T E hcap
  have hp:‖-m*h‖≤1:=by rw [norm_mul,norm_neg];exact (mul_le_mul hm hh (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have ha:‖x T‖≤3:=by rw [show x T=1-2*(-m*h) from ho.1];apply (norm_sub_le ..).trans;rw [norm_one,norm_mul,Complex.norm_ofNat];linarith
  have hb:‖y T‖≤2:=by rw [show y T=2*m from ho.2.1,norm_mul,Complex.norm_ofNat];linarith
  have hd:‖z T‖≤2:=by rw [show z T=2*m from ho.2.2.1,norm_mul,Complex.norm_ofNat];linarith
  have hg (a b:ℂ)(h₁:‖a-b‖≤4*E)(h₂:‖b‖≤3):‖a‖≤7:=by have hw:=norm_add_le (a-b) b;rw [sub_add_cancel] at hw;linarith
  have hw:=diff (x Q) (y Q) (z Q) (x T) (y T) (z T) 7 (by norm_num) (hg _ _ hc.1 ha) (by linarith)
    (hg _ _ hc.2.1 (by linarith)) (by linarith)
  have ht:detₛ (x T) (y T) (z T)=1:=ho.2.2.2
  rw [ht,energy] at hw
  have hs:‖detₛ (x Q) (y Q) (z Q)-1‖≤168*E:=by
    nlinarith only [hw,pow_le_pow_left₀ (norm_nonneg _) hc.1 2,pow_le_pow_left₀ (norm_nonneg _) hc.2.1 2,pow_le_pow_left₀ (norm_nonneg _) hc.2.2 2,norm_nonneg (detₛ (x Q) (y Q) (z Q)-1),hE]
  exact hs
theorem ratio_cap (s:Proposal N d) (hd:3≤d) (η a C:ℝ) (hη:0<η) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R):
    let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
    let E:=err d r η (error a C d N l (param d η))
    0≤E→E≤1→‖graphRatio (switchEquiv N d (admiss R r P)) graphOf η s-1‖≤168*E:=by
  intro P E hE hE1
  let G:=graphOf s;let q:=admiss R r P
  by_cases hh:guard q s
  · have hg:=hh.2.1.1;have hp:=hh.2.1.2.2
    have hz:0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd)
    have trees(i:I 2):(graphBall (graphOf s).val (v₂ s i) (r+1)).IsTree:=by
      apply tree_move _ _ _ _ (step s i)
      change (graphBall (graphOf s).val (if i.1=0 then Vu.DefectActualRegularSwitchLaw.a s else c s) (r+2)).IsTree
      rcases i with ⟨u,k⟩;fin_cases u
      · exact hp.1
      · exact hp.2.1
    let Q:Block:=fun i j=>raw G ((η:ℂ)*Complex.I) (v₂ s i) (v₂ s j)
    have hK:∀i j,‖Q i j-K₀ (center d η) (g d η) i j‖≤E:=actual_old G hd η hη (v₂ s) r l R hr hR hg trees (mates s) (different s r hp) _
      (fun i j=>literal_pairs _ hd a C l _ hz hh.2.1.2.1 _ _)
    have he:graphRatio (switchEquiv N d q) graphOf η s=detₛ (x Q) (y Q) (z Q):=by
      rw [graphRatio_accepted_compression _ _ _ hη hh.1 hh.2,actual_switch_det_polynomial]
      rfl
    rw [he];exact determinant Q _ _ E hE hE1 (center_norm d η hd hη) (cavity_norm d η hd hη) (center_law d η hd hη) hK
  · rw [graphRatio_reject _ _ _ hη s (by rw [fixed s q hh]),sub_self,norm_zero];positivity
theorem log_cap (s:Proposal N d) (hd:3≤d) (η a C:ℝ) (hη:0<η) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R):
    let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
    let E:=err d r η (error a C d N l (param d η))
    0≤E→E≤1→|Vu.DefectUniformGraphEndpoint.smoothedLogDet (graphOf (switchEquiv N d (admiss R r P) s)) η-Vu.DefectUniformGraphEndpoint.smoothedLogDet (graphOf s) η|≤168*E:=by
  intro P E hE hE1
  let q:=admiss R r P
  let τ:=switchEquiv N d q
  have hi:Function.Involutive τ:=restrictedFlip_involutive rawFlip (rawFlip_involutive N d) q
  have hh(w:Proposal N d):Real.log ‖graphRatio τ graphOf η w‖≤168*E:=by
    have hpos:=norm_pos_iff.mpr (graphRatio_nonzero τ graphOf η hη w)
    have htri:=norm_add_le (graphRatio τ graphOf η w-1) 1
    rw [sub_add_cancel,norm_one] at htri
    linarith only [Real.log_le_sub_one_of_pos hpos,htri,ratio_cap w hd η a C hη r l R hr hR hE hE1]
  rw [graphRatio_log_increment _ _ η hη s]
  apply abs_le.mpr
  refine ⟨?_,hh s⟩
  have hw:=hh (τ s)
  rw [graphRatio_reverse τ hi,norm_inv,Real.log_inv] at hw
  linarith only [hw]
#print axioms determinant
#print axioms ratio_cap
#print axioms log_cap
end Vu.DefectActualChartLogCap
