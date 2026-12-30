import scripts.DefectProvedMcKayStart
import scripts.DefectActualOrderedTransportAssembly
import scripts.DefectCompactHeightTransport
noncomputable section
open Filter MeasureTheory
open scoped Topology Classical
open Vu.DefectUniformGraphEndpoint Vu.DefectUniformGraphTransportLedger Vu.DefectGeometryConditionedBand
open Vu.DefectActualOrderedTransportAssembly
namespace Vu.DefectActualCompactCoarseTransfer
theorem actual(N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)[hh:∀n,Nonempty (RegularGraph (N n) d)]
 (bound:∀h H:ℝ,0<h→h≤H→∀u:ℝ,∃K:ℝ,∀ᶠ n in atTop,∀η∈Set.Icc h H,‖deriv (conditionedChar (N n) d (geo (N n) d) u) η‖≤K/Real.sqrt (Real.log (N n:ℝ))):
 ∀h:ℝ,0<h→∀u:ℝ,Tendsto (fun n=>charAtHeight (N n) d u h) atTop (𝓝 1):=by
 intro h hp u
 let H:=h+(d:ℝ)+Vu.DefectHighHeightStart.R d+1
 have hR:0≤Vu.DefectHighHeightStart.R d:=Nat.cast_nonneg _
 have h'':0≤(d:ℝ):=Nat.cast_nonneg _
 have hn':∀n,0<N n:=fun n=>Nat.zero_lt_one.trans (hn n)
 have hH:h≤H:=by dsimp only [H];linarith
 let s:=fun n=>Real.sqrt (Real.log (N n:ℝ))
 have hs:Tendsto s atTop atTop:=by
   have hroot:Tendsto Real.sqrt atTop atTop:=by change Tendsto (fun x:ℝ=>Real.sqrt x) atTop atTop;simpa only [Real.sqrt_eq_rpow] using tendsto_rpow_atTop (show 0<(1/2:ℝ) by norm_num)
   exact hroot.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hi))
 letI:∀n,Nonempty (GeneralizedBulk.Graph.RegularGraph (N n) d):=hh
 have hstart:Tendsto (fun n=>charAtHeight (N n) d u H) atTop (𝓝 1):=Vu.DefectProvedMcKayStart.actual_high_mckay_char_limit N d hd hn' hi H u (hp.trans_le hH) (by dsimp only [H];linarith) (by dsimp only [H];linarith) s (hs.eventually_gt_atTop 0) hs
 let φ:=fun n=>conditionedChar (N n) d (geo (N n) d) u
 let b:=fun n=>badFraction (geo (N n) d)
 have hb:Tendsto b atTop (𝓝 0):=(Vu.DefectActualGeometryMass.actual_bad d (1/2) hd (by norm_num) (by norm_num)).comp hi
 have he(n:ℕ)(y:ℝ):‖charAtHeight (N n) d u y-φ n y‖≤2*b n:=conditionedChar_difference (N n) d (geo (N n) d) u y
 have hhi:Tendsto (fun n=>φ n H) atTop (𝓝 1):=tendsto_of_small_difference _ _ b 1 hb hstart (fun n=>by rw [norm_sub_rev];exact he n H)
 obtain ⟨K,hK⟩:=bound h H hp hH u
 have h₀:Tendsto (fun n=>K/s n) atTop (𝓝 0):=by simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp hs).const_mul K
 have hlo:=Vu.DefectCompactHeightTransport.compact_height_transfer h H hH φ (fun n=>K/s n)
   (Eventually.of_forall (fun n η hη=>(conditionedChar_deriv (N n) d (geo (N n) d) u η hd (hp.trans_le hη.1)).differentiableAt)) hK h₀ hhi
 exact tendsto_of_small_difference _ _ b 1 hb hlo (fun n=>he n h)
#print axioms actual
end Vu.DefectActualCompactCoarseTransfer
