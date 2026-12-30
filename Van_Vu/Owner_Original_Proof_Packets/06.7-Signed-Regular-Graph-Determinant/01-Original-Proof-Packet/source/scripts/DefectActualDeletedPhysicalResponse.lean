import scripts.DefectActualCompressedCoordinates
/-! Actual fixed graph and accepted marked switch: the numerator and
determinant linear responses equal evaluations at the *physical* common
deleted graph, with a small factor times the actual ten-entry score.
This is the deterministic bridge between the iid jet and charted
variance; it simultaneously handles all within/cross labels. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualTreeCavityNormalization Vu.DefectActualSourceRescaling
 Vu.DefectActualOldMarkedCavity Vu.DefectKestenMcKayCavityGlue Vu.DefectActualPairedEntryCap Vu.DefectUniformGraphEndpoint
 Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYMarkedDeletion Vu.DefectActualOldOnlyWard
 Vu.DefectActualOrdinaryRejection Vu.DefectActualDeletedPairComparison Vu.DefectActualAlternateLinearMean
 Vu.DefectActualAlternateRational Vu.DefectAlternateNumeratorJet Vu.DefectActualPhysicalLinearCoordinates
 Vu.DefectActualFullDeletionLinearization Vu.DefectActualCompressedCoordinates
namespace Vu.DefectActualDeletedPhysicalResponse
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
abbrev Block:=Vu.DefectActualCompressedCoordinates.Block
theorem coefficient (u:ℝ):
  1-((u:ℂ)*Complex.I)^2≠0 ∧ ‖(1-((u:ℂ)*Complex.I)^2)⁻¹‖≤1:=by
  have h:1-((u:ℂ)*Complex.I)^2=((1+u^2:ℝ):ℂ):=by push_cast;rw [mul_pow,Complex.I_sq];ring
  rw [h];have hh:1≤1+u^2:=by linarith only [sq_nonneg u]
  refine ⟨Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hh).ne',?_⟩
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hh)]
  exact inv_le_one_of_one_le₀ hh
theorem actual (s:Proposal N d) (hd:3≤d) (η a₀ C:ℝ) (hη:0<η) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R):
  let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a₀ l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a₀ C d N l (param d η));let h:=g d η;let m:=center d η;let p:=p₀ d η
  let x:=dev s η m p;let D:=cut s η;let k:=(1-h^2)⁻¹
  0≤E→168*E≤1/2→ guard (admiss R r P) s→
   ‖d1 m p x-(2*k)*mix D‖≤4227072*E*‖x‖ ∧
   ‖Vu.DefectAlternateNumeratorJet.l m p (x 0) (x 1) (x 2)-k*D Vu.DefectActualPhysicalLinearCoordinates.a Vu.DefectActualPhysicalLinearCoordinates.b‖≤528384*E*‖x‖:=by
  intro P E h m p x D k hE hs hh
  let V':=V s η;let Z:Block:=T h*V'*T h;let D₀:=h • (1:Block)
  have hc:Vu.DefectActualPhysicalLinearCoordinates.coords V'=x:=Vu.DefectActualCompressedCoordinates.coords s η
  have hVs:=Vu.DefectActualCompressedCoordinates.symm s η
  have hscore:score V'≤16*‖x‖:=by simpa only [hc] using Vu.DefectActualCompressedCoordinates.cap V' hVs
  have hx:‖x‖≤E:=Vu.DefectActualAlternateAcceptedRemainder.cap s hd η a₀ C hη r l R hr hR hE hh
  have ha(i j:I 2):‖old s η i j-K₀ m h i j‖≤16*E:=by
    change ‖V' i j‖≤_;linarith only [Vu.DefectActualFullDeletionLinearization.entry V' i j,hscore,hx]
  have H(i j:I 2)(hne:i≠j):‖D i j-Z i j‖≤528384*E*‖x‖:=by
    have hw:=remainder (cut s η) (old s η) m h (16*E) (center_norm d η hd hη) (cavity_norm d η hd hη) (center_law d η hd hη)
       (by positivity) (by linarith only [hs]) (equation s η hη hh.1) ha i j
    change ‖((D-D₀-Z):Block) i j‖≤2064*(16*E)*score V' at hw
    simp only [Matrix.sub_apply,D₀,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,if_neg hne,mul_zero,sub_zero] at hw
    exact hw.trans ((mul_le_mul_of_nonneg_left hscore (by positivity : 0≤2064*(16*E))).trans_eq (by ring))
  obtain ⟨hn,hk⟩:=coefficient (cavityU d η)
  obtain ⟨hD,hQ⟩:=exact_linear V' m h hVs (center_law d η hd hη) hn
  rw [hc] at hD hQ
  have hnormk:‖k‖≤1:=hk
  have hnorm2:‖(2:ℂ)*k‖≤2:=by rw [norm_mul,Complex.norm_ofNat];linarith only [hnormk]
  have hat(i j:I 2)(hne:i≠j):‖Z i j-D i j‖≤528384*E*‖x‖:=by rw [norm_sub_rev];exact H i j hne
  have hmix:‖mix Z-mix D‖≤4*(528384*E*‖x‖):=by
    rw [show mix Z-mix D=(Z a e-D a e)+(Z b c-D b c)-(Z a b-D Vu.DefectActualPhysicalLinearCoordinates.a Vu.DefectActualPhysicalLinearCoordinates.b)-(Z c e-D c e) by unfold mix;ring]
    apply (norm_sub_le ..).trans;apply le_trans (add_le_add_right (norm_sub_le ..) _);apply le_trans (add_le_add_right (add_le_add_right (norm_add_le ..) _) _)
    linarith only [hat a e (by decide),hat b c (by decide),hat a b (by decide),hat c e (by decide)]
  have hpre:p= -(m*h):=neg_mul m h
  rw [hpre]
  constructor
  · change ‖d1 m (-(m*h)) x-(2*k)*mix D‖≤_
    rw [hD,div_eq_mul_inv,←mul_sub,norm_mul]
    exact (mul_le_mul hnorm2 hmix (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  · change ‖Vu.DefectAlternateNumeratorJet.l m (-(m*h)) (x 0) (x 1) (x 2)-k*D Vu.DefectActualPhysicalLinearCoordinates.a Vu.DefectActualPhysicalLinearCoordinates.b‖≤_
    rw [hQ,←mul_sub,norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) hnormk).trans (hat a b (by decide))
#print axioms coefficient
#print axioms actual
end Vu.DefectActualDeletedPhysicalResponse
