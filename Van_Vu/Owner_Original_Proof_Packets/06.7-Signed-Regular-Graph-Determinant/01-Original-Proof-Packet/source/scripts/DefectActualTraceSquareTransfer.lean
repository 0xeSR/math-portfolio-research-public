import scripts.DefectActualTraceLipschitz
/-! Convert a true mean square for the conditional determinant into the
normalized Stieltjes mean square at the exact Kesten root. The finite
constant-mode correction is only O(N^-2), never O(N^-1). -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualEdgeResolventMoments Vu.DefectActualWeightedCross
 Vu.DefectActualMesoscopicCompression Vu.DefectActualTraceRootCoercivity Vu.DefectActualTraceLipschitz
 Vu.DefectActualLiteralSourceCaps Vu.DefectActualHYMarkedDeletion Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualSourceRescaling Vu.DefectTransportCoefficient
namespace Vu.DefectActualTraceSquareTransfer
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem scalar (k x u v:ℝ) (hx:0≤x) (_hu:0≤u) (_hv:0≤v) (hk:0<k) (h:k/2*x≤u+v):x^2≤8/k^2*(u^2+v^2):=by
  have hh:=pow_le_pow_left₀ (by positivity : 0≤k/2*x) h 2
  have ht:k^2*x^2≤8*(u^2+v^2):=by nlinarith only [hh,sq_nonneg (u-v)]
  apply (le_of_mul_le_mul_left (a:=k^2) _ (pow_pos hk 2))
  exact ht.trans_eq (by field_simp [hk.ne'])
theorem actual [Nonempty (Graph N d)] (η a C:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η) (hηd:η≤d) (l:ℕ) (Ω:Graph N d→Prop)
    (hP:∀G,Ω G→ RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)):
    let e:=error a C d N l (param d η)/factor d;let k:=Vu.DefectUniformGraphTransportLedger.kappa d η
    let corr:=4*(3+4*(1+e))/(N:ℝ)
    0≤e→‖curv d η‖*e≤k/2→
    (𝔼 G:Graph N d,(if Ω G then ‖signal G η-center d η‖^2 else 0))≤
       8/k^2*((𝔼 G:Graph N d,(if Ω G then ‖D N d η (signal G η)-1‖^2 else 0))+corr^2):=by
  intro e k corr he hc
  have hk:0<k:=kappa_pos d η hd hη.le
  have cc:0≤corr:=by dsimp only [corr];positivity
  have hrow(G:Graph N d):(if Ω G then ‖signal G η-center d η‖^2 else 0)≤
      8/k^2*((if Ω G then ‖D N d η (signal G η)-1‖^2 else 0)+corr^2):=by
    by_cases h:Ω G
    · have hs:‖signal G η-center d η‖≤e:=literal_source G η a C l hd hη (hP _ h)
      have hm:=center_norm d η hd hη
      have hw:‖signal G η‖≤1+e:=by
        have hh:=norm_add_le (signal G η-center d η) (center d η);rw [sub_add_cancel] at hh;linarith
      have ha:=edge_bound d η (signal G η) (by omega) hη hηd
      have hbr:‖1-2*edge d η (signal G η)+2*signal G η‖≤3+4*(1+e):=by
        apply (norm_add_le ..).trans;apply (add_le_add_right (norm_sub_le ..) _).trans
        simp only [norm_one,norm_mul,Complex.norm_ofNat];linarith
      have hRR:=Rcap N d η hN (by omega)
      have hr:4*‖R0 (N:=N) (d:=d) η‖*‖1-2*edge d η (signal G η)+2*signal G η‖≤corr:=by
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hRR (by norm_num : 0≤(4:ℝ))) hbr (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [corr];ring)
      have hphys:=coercive N d η hd hη (signal G η) ((mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans hc)
      simp only [if_pos h]
      apply scalar k _ _ corr (norm_nonneg _) (norm_nonneg _) cc hk
      exact hphys.trans (add_le_add_left hr _)
    · simp only [if_neg h,zero_add];positivity
  have hw:=Finset.expect_le_expect (s:=Finset.univ) (fun G _=>hrow G)
  simpa only [←Finset.mul_expect,Finset.expect_add_distrib,Fintype.expect_const] using hw
#print axioms scalar
#print axioms actual
end Vu.DefectActualTraceSquareTransfer
