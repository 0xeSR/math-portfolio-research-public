import scripts.DefectActualMesoscopicUnconditionalL2
import scripts.DefectActualMesoscopicPowerBudget
/-! Optimal squared branch-test bound down to physical height 1.
No restriction dependent on the sample or on the evaluation height.
The arbitrary finite log-moment order absorbs the entire polylog window. -/
noncomputable section
open Filter Set MeasureTheory GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Analysis
open scoped Classical Topology
open Vu.DefectCanonicalSourceSpectrum Vu.DefectActualMesoscopicGraphStationarity Vu.DefectActualMesoscopicGrowingBudget
open Vu.DefectActualMesoscopicGeometryGrowth
namespace Vu.DefectActualMesoscopicPolylogTest
theorem actual {m:ℕ}(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,0<N n)(hl:Tendsto N atTop atTop)
 [∀n,Nonempty (RegularGraph (N n) (m+2))](B:ℕ):
 ∃C:ℝ,0<C ∧∀ᶠ n in atTop,∀t:ℝ,1≤t→t≤Real.log (N n:ℝ)^B→
 (∫g,A₀ (localGraph g) (t/(N n:ℝ))^2 ∂regularGraphLaw (N n) (m+2))≤C/t^2:=by
 obtain ⟨β,γ,a,hβ,hγ,ha,H⟩:=Vu.DefectActualMesoscopicUnconditionalL2.actual hm N hn hl
 let q:=B*2
 obtain ⟨C,hC,h⟩:=H q
 let k:=K m
 have hk:1<(k:ℝ):=by dsimp [k,K];push_cast;nlinarith only [(show 0≤(m:ℝ) by positivity),sq_nonneg (m:ℝ)]
 have ev(p:ℕ)(s:ℝ)(hs:0<s):∀ᶠ n in atTop,Real.log (N n:ℝ)^p≤(N n:ℝ)^s:=by
   simpa only [one_mul,Real.rpow_natCast] using hl.eventually (LocalLaw.eventually_const_mul_log_rpow_le 1 (p:ℝ) s hs)
 refine ⟨C*(2+(2/a)^q),by positivity,?_⟩
 filter_upwards [h,ev B γ hγ,ev q β hβ,ev q 1 zero_lt_one,hl.eventually (Vu.DefectActualMesoscopicPowerBudget.small_degree (k:ℝ) hk),hl.eventually (LocalLaw.eventually_log_ge_nat 2)] with n H₀ hγ₀ hβ₀ hsize hdeg hℓ
 intro t ht htop
 let x:ℝ:=N n;let l:=Real.log x;let η:=t/x;let L:=a*(logarithmicCap (N n):ℝ)
 have hx:1≤x:=by dsimp [x];exact_mod_cast hn n
 have hx':0<x:=zero_lt_one.trans_le hx
 have hta:0<t:=zero_lt_one.trans_le ht
 have hl':0<l:=by dsimp [l,x];linarith only [hℓ]
 have hp:0<η:=div_pos hta hx'
 have hts:t^2≤l^q:=by simpa only [q,pow_mul] using pow_le_pow_left₀ hta.le htop 2
 have hts':t^2≤x:=hts.trans (by simpa only [Real.rpow_one] using hsize)
 have htx:t≤x:=by nlinarith only [hts',mul_nonneg hta.le (sub_nonneg.mpr ht)]
 have hη₁:η≤1:=(div_le_one hx').mpr htx
 have hdg:(deg m x:ℝ)≤x:=by
   have hh:(deg m x:ℝ)^2≤x:=hdeg.trans ((Real.rpow_le_rpow_of_exponent_le hx (show (1/8:ℝ)≤1 by norm_num)).trans_eq (Real.rpow_one x))
   by_cases h':(deg m x:ℝ)≤1
   · exact h'.trans hx
   · nlinarith only [hh,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h')) (Nat.cast_nonneg (deg m x))]
 have degcap:(deg m x:ℝ)*η^2≤1:=by
   apply (mul_le_mul_of_nonneg_right hdg (sq_nonneg η)).trans
   rw [show x*η^2=t^2/x by dsimp [η];field_simp;ring];exact (div_le_one hx').mpr hts'
 have htη:x*η=t:=by dsimp [η];field_simp
 have H₁:=H₀ η hp hη₁ (ht.trans htη.ge) (htη.le.trans (htop.trans hγ₀)) degcap
 change (∫g,A₀ (localGraph g) η^2 ∂regularGraphLaw (N n) (m+2))≤C*(1/(x*η)^2+x^(-β)+1/L^q) at H₁
 rw [htη] at H₁
 have hβ':x^(-β)≤1/t^2:=by
   rw [Real.rpow_neg hx'.le,one_div]
   exact (inv_le_inv₀ (Real.rpow_pos_of_pos hx' _) (sq_pos_of_pos hta)).mpr (hts.trans hβ₀)
 have hf:l<(logarithmicCap (N n):ℝ)+1:=Nat.lt_floor_add_one _
 have hfloor:l≤2*(logarithmicCap (N n):ℝ):=by change 2≤l at hℓ;linarith only [hf,hℓ]
 have hL:0<L:=mul_pos ha (by linarith only [hfloor,hl'])
 have hlL:l≤(2/a)*L:=hfloor.trans_eq (by dsimp [L];field_simp;ring)
 have hpow:t^2≤(2/a)^q*L^q:=hts.trans ((pow_le_pow_left₀ hl'.le hlL q).trans_eq (mul_pow _ _ q))
 have hc:1/L^q≤(2/a)^q/t^2:=by
   rw [div_le_div_iff₀ (pow_pos hL q) (sq_pos_of_pos hta),one_mul]
   exact hpow
 apply H₁.trans;apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left hβ' _) hc) hC.le).trans_eq;ring
#print axioms actual
end Vu.DefectActualMesoscopicPolylogTest
