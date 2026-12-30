import scripts.DefectActualMesoscopicDisplacement
import scripts.DefectActualCenteredGrowingEndpoint
/-! Displacement with an explicitly size-dependent LOWER height; it
does not substitute Y_N into a fixed-Y convergence theorem. The exact
finite FTC and common-good-event integral are each applied at N. -/
noncomputable section
open Filter Set MeasureTheory
open scoped BigOperators Classical Topology
open Vu.DefectActualMesoscopicDisplacement Vu.DefectActualMicroscopicTransfer
open Vu.DefectUniformGraphEndpoint Vu.DefectUniformGraphTransportLedger
namespace Vu.DefectActualMesoscopicMovingIntegral
theorem actual(N:ℕ→ℕ)(d B:ℕ)(Y:ℕ→ℝ)(C:ℝ)(hC:0≤C)
 [∀n,Nonempty (RegularGraph (N n) d)](hd:3≤d)(hN:∀n,1<N n)(hi:Tendsto N atTop atTop)
 (good:(n:ℕ)→RegularGraph (N n) d→Prop)
 (hbad:Tendsto (fun n=>(regularGraphLaw (N n) d).real {g|¬good n g}) atTop (𝓝 0))
 (hband:∀ᶠ n in atTop,1≤Y n/densityZero d ∧ Y n/densityZero d≤(Real.log (N n:ℝ))^B)
 (hmom:∀ᶠ n in atTop,∀t∈Icc (Y n/densityZero d) ((Real.log (N n:ℝ))^B),
 (∫g,if good n g then |scalarDeviation g t| else 0 ∂regularGraphLaw (N n) d)≤C/t):
 ∀δ>0,Tendsto (fun n=>(regularGraphLaw (N n) d).real {g|δ< |microscopicCenteredNormalized (N n) d (Y n) g-smoothNormalized (N n) d B g|}) atTop (𝓝 0):=by
 intro δ hδ
 have hnreal:Tendsto (fun n=>(N n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hi
 have hln:=Real.tendsto_log_atTop.comp hnreal
 have H:Tendsto (fun x:ℝ=>Real.log x/Real.sqrt x) atTop (𝓝 0):=by simpa [Real.sqrt_eq_rpow] using (isLittleO_log_rpow_atTop (by norm_num:0<(1/2:ℝ))).tendsto_div_nhds_zero
 have H':Tendsto (fun n=>(C*(B:ℝ)/δ)*(Real.log (Real.log (N n:ℝ))/Real.sqrt (Real.log (N n:ℝ)))) atTop (𝓝 0):=by
   simpa using ((H.comp hln).const_mul (C*(B:ℝ)/δ))
 apply Metric.tendsto_nhds.2;intro ε hε
 filter_upwards [hband,hmom,H'.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity)),hbad.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))] with n hband' hn he hb
 let a:=Y n/densityZero d;let b:=(Real.log (N n:ℝ))^B;let s:=Real.sqrt (Real.log (N n:ℝ))
 have ha:0<a:=zero_lt_one.trans_le hband'.1
 have hba:a≤b:=hband'.2
 have hY:0<Y n:=by have hh:0<Y n/densityZero d:=ha;have hpos:=densityZero_pos d hd;exact (div_pos_iff_of_pos_right hpos).mp hh
 have hN':(1:ℝ)<N n:=by exact_mod_cast hN n
 have hs:0<s:=Real.sqrt_pos.mpr (Real.log_pos hN')
 have hI:ContinuousOn (fun t:ℝ=>C/t) (Icc a b):=continuousOn_const.div continuousOn_id (fun t ht=>(ha.trans_le ht.1).ne')
 have hp:=common_good_integral_probability (regularGraphLaw (N n) d) (good n) (fun g t=>scalarDeviation g t) a b δ s hba hδ hs
   (fun g=>scalarDeviation_continuousOn g hd (Nat.zero_lt_one.trans (hN n)) a b ha) _ (hI.intervalIntegrable_of_Icc hba) hn
 have hle:(∫t in a..b,C/t)/(δ*s)≤(C*(B:ℝ)/δ)*(Real.log (Real.log (N n:ℝ))/Real.sqrt (Real.log (N n:ℝ))):=by
   have H₁:(∫t in a..b,C/t)=C*(Real.log b-Real.log a):=by
     simp only [div_eq_mul_inv];rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ha (ha.trans_le hba),Real.log_div (ha.trans_le hba).ne' ha.ne']
   rw [H₁];have la:0≤Real.log a:=Real.log_nonneg hband'.1
   apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self (Real.log b) la) hC) (mul_pos hδ hs).le).trans_eq
   dsimp [b,s];rw [Real.log_pow];ring
 have heq:{g:RegularGraph (N n) d|δ< |microscopicCenteredNormalized (N n) d (Y n) g-smoothNormalized (N n) d B g|}={g|δ< |(∫t in a..b,scalarDeviation g t)/s|}:=by
   ext g;rw [Set.mem_setOf_eq,Set.mem_setOf_eq,abs_sub_comm,meso_micro_exact_integral g B (Y n) hd (Nat.zero_lt_one.trans (hN n)) hY hba]
 rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg,heq]
 exact hp.trans_lt (by linarith only [hle,he,hb])
#print axioms actual
end Vu.DefectActualMesoscopicMovingIntegral
