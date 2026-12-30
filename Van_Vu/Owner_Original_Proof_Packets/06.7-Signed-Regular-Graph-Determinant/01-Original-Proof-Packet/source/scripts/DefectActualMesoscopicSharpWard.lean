import scripts.DefectActualMesoscopicFullWardEvent
import scripts.DefectActualMesoscopicPowerBudget
/-! Sharp physical graph variance uniformly down to N η = 1.
All error terms are genuine powers of N. -/
noncomputable section
open Filter MeasureTheory Set GeneralizedBulk GeneralizedBulk.Graph
open scoped BigOperators Classical
open GeneralizedBulk.External GeneralizedBulk.External.RegularSpectralData
open Vu.DefectActualMesoscopicOuterFilter
open Vu.DefectActualMesoscopicAllRadiusGeometry Vu.DefectActualMesoscopicGeometryGrowth
open Vu.DefectActualMesoscopicGrowingBudget Vu.DefectActualMesoscopicPowerBudget
namespace Vu.DefectActualMesoscopicSharpWard
variable {N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω]
set_option maxHeartbeats 900000 in
theorem actual {m:ℕ}(D:RegularSpectralData (m+2) N Ω)(P:Measure Ω)[IsProbabilityMeasure P]
 (hU:∀n,Measure.map (D.spectralRegularGraph n) P=regularGraphLaw (N n) (m+2))(hm:0 < m):
 ∃β χ A T:ℝ,0<β ∧0<χ ∧0<A ∧0<T ∧∃G:ℕ→Set Ω,(∀n,MeasurableSet (G n)) ∧
 ∀ᶠ n in atTop,P.real (G n)ᶜ≤T*(N n:ℝ)^(-β) ∧∀ω∈G n,∀η:ℝ,0<η→η≤1→1≤(N n:ℝ)*η→∀i j:Fin 4,
 (∫s,‖D.resolvent n ω (spectralParameter 0 η) (D.proposalEndpoints n ω s i) (D.proposalEndpoints n ω s j)-D.proposalMean n ω (spectralParameter 0 η) i j‖^2 ∂uniformOrientedProposals (N n) (m+2))≤
 8*(D.scalarResolvent n ω (spectralParameter 0 η)).im/((N n:ℝ)*η)+A*(N n:ℝ)^(-χ):=by
 let k:ℝ:=K m;let M:=fun n=>deg m (N n:ℝ);let l:ℝ:=(m+3:ℕ)
 have hk:1<k:=by dsimp [k,K];push_cast;nlinarith only [(show (0:ℝ)≤(m:ℝ) by positivity),sq_nonneg (m:ℝ)]
 obtain ⟨a,β,χ,A,T,ha,hal,hβ,hχ,hA,hT,G,hG,h⟩:=Vu.DefectActualMesoscopicFullWardEvent.actual D P hU hm M
 let ρ:=decay l a;have hρ₁:ρ<1:=(rate l a ha hal).2
 have hρ:0<ρ:=by
   unfold ρ decay;apply sub_pos.mpr;apply (div_lt_one (sq_pos_of_pos (ha.trans hal))).mpr
   nlinarith only [mul_pos (sub_pos.mpr hal) (add_pos ha (ha.trans hal))]
 let γ:ℝ:= -Real.log ρ/(100*Real.log k)
 have hγ:0<γ:=div_pos (neg_pos.mpr (Real.log_neg hρ hρ₁)) (mul_pos (by norm_num) (Real.log_pos hk))
 let β':ℝ:=min β (3/10)
 let χ':ℝ:=min χ (min (1/4) (2*γ))
 let U:ℝ:=64+128*k^24;let V:ℝ:=(2*(ρ⁻¹/a))^2
 have hU':0≤U:=by dsimp [U];positivity
 have hV:0≤V:=sq_nonneg _
 refine ⟨β',χ',4*(U+A+V),T+4*k^60,lt_min hβ (by norm_num),lt_min hχ (lt_min (by norm_num) (by positivity)),by positivity,by positivity,G,hG,?_⟩
 filter_upwards [h,D.size_tendsto.eventually (small_degree k hk)] with n hn hM
 let x:ℝ:=N n;have hx:1≤x:=by dsimp [x];exact_mod_cast (show 1≤N n by exact D.size_pos n)
 have hx':0<x:=zero_lt_one.trans_le hx
 have hR:=Vu.DefectActualMesoscopicGrowingBudget.actual m x hx
 have hgeo:=geom x k hx (zero_lt_one.trans hk).le (M n) (regularBallBound (m+2) (2*M n+1)) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hM hR.2
 have hfail:=event x k hx' (cost m (2*M n+1)) hR.1
 have hatt:=atten x ρ a k hk hρ hρ₁ hx' ha
 have bigger(p s:ℝ)(le:s≤p):x^(-p)≤x^(-s):=Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg le)
 constructor
 · apply hn.1.trans
   have hh: T*x^(-β)≤T*x^(-β'):=mul_le_mul_of_nonneg_left (bigger _ _ (min_le_left _ _)) hT.le
   have hj:4*k^60*x^(-(3/10:ℝ))≤4*k^60*x^(-β'):=mul_le_mul_of_nonneg_left (bigger _ _ (min_le_right _ _)) (by positivity)
   change _≤(T+4*k^60)*x^(-β');linarith only [hh,hfail,hj]
 · intro ω hω η hη hη₁ hs i j
   apply (hn.2 ω hω η hη hη₁ hs i j).trans
   have h₁:U*x^(-(1/4:ℝ))≤U*x^(-χ'):=mul_le_mul_of_nonneg_left (bigger _ _ ((min_le_right _ _).trans (min_le_left _ _))) hU'
   have h₂:A*x^(-χ)≤A*x^(-χ'):=mul_le_mul_of_nonneg_left (bigger _ _ (min_le_left _ _)) hA.le
   have h₃:V*x^(-(2*γ))≤V*x^(-χ'):=mul_le_mul_of_nonneg_left (bigger _ _ ((min_le_right _ _).trans (min_le_right _ _))) hV
   change 32*(M n:ℝ)^2*_≤U*x^(-(1/4:ℝ)) at hgeo
   change (2*(ρ^(M n)/a))^2≤V*x^(-(2*γ)) at hatt
   change 4*(32*(M n:ℝ)^2*(2*x^(1/2:ℝ)/x+4*_/x)+(2*_/ (x*η)+A*x^(-χ))+(2*(ρ^(M n)/a))^2)≤8*_/(x*η)+4*(U+A+V)*x^(-χ')
   have ht:=add_le_add (add_le_add (hgeo.trans h₁) (add_le_add_left h₂ (2*(D.scalarResolvent n ω (spectralParameter 0 η)).im/(x*η)))) (hatt.trans h₃)
   apply (mul_le_mul_of_nonneg_left ht (show 0≤(4:ℝ) by norm_num)).trans_eq;ring
#print axioms actual
end Vu.DefectActualMesoscopicSharpWard
