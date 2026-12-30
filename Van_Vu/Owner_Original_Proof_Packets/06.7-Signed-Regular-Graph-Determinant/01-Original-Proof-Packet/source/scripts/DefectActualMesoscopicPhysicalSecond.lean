import scripts.DefectActualMesoscopicMarkMeanBudget
import scripts.DefectActualMesoscopicSecondTester
/-! Complete conditional second tester for the original random graph
and its two sampled edges. The only stochastic arguments to this finite
pointwise graph inequality are the true pair entry and slope variances. -/
noncomputable section
open Filter
open scoped BigOperators Classical ComplexConjugate
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualMesoscopicCompression Vu.DefectActualMesoscopicPhysicalEnergy
open Vu.DefectActualMesoscopicDerivativeEnergy Vu.DefectActualMesoscopicRejection Vu.DefectActualMesoscopicRemovableTest
open Vu.DefectActualMesoscopicScalarResponse Vu.DefectActualMesoscopicQuotientTaylor
open Vu.DefectActualMesoscopicCenteredQuotients Vu.DefectActualMesoscopicCenterBudget
open Vu.DefectActualMesoscopicRatioSlope Vu.DefectActualMesoscopicTrueResponse
open Vu.DefectActualEdgeResolventMoments Vu.DefectActualMesoscopicConditionalBias
namespace Vu.DefectActualMesoscopicPhysicalSecond
variable {N d:ℕ}
def rhs(G:Graph N d)(η:ℝ)(s:Pair G):ℂ:=
 (resp N d η (finish G η s)-resp N d η (start G η))*g (Dtrue G η s)
def H(G:Graph N d)(η:ℝ):ℂ:=
 2*Bar (X G η)*Bar (speed (X G) η)-Bar (Y G η)*Bar (speed (Z G) η)-Bar (Z G η)*Bar (speed (Y G) η)
theorem hcap(G:Graph N d)(η:ℝ)(hn:0<N)(hd:3≤d)(hη:0<η)(hη₁:η≤1):‖H G η‖≤4*M (signal G η)^2:=by
 have h:=Vu.DefectActualMesoscopicMarkMeanBudget.actual G η hn hd hη hη₁;let m:=M (signal G η)
 have x:=h (X G) (by simp);have y:=h (Y G) (by simp);have z:=h (Z G) (by simp)
 have h₀:0≤ m:=by unfold m M;positivity
 unfold H;apply (norm_sub_le _ _).trans;apply (add_le_add_right (norm_sub_le _ _) _).trans;simp only [norm_mul,Complex.norm_ofNat]
 have hx:=mul_le_mul x.1 x.2 (norm_nonneg _) h₀;have hy:=mul_le_mul y.1 z.2 (norm_nonneg _) h₀;have hz:=mul_le_mul z.1 y.2 (norm_nonneg _) h₀
 nlinarith only [hx,hy,hz]
theorem actual(G:Graph N d)(η:ℝ)(hn:0<N)(hd:3≤d)(hη:0<η)(hη₁:η≤1)(v b:ℝ)
 (hv:∀i j:Fin 4,(𝔼 s:Pair G,‖cen (ent G η i j) s‖^2)≤v)
 (hb:∀i j:Fin 4,(𝔼 s:Pair G,‖Vu.DefectActualMesoscopicPhysicalSlope.physical G η i j s‖^2)≤b):
 let μ:=signal G η;let q:=D N d η μ;let m:=M μ;let t:=(N:ℝ)*η
 let err:=4*cost₁ m (48*v) (16*b) ((2*(d:ℝ)+4)/N)
 ‖Bar (rhs G η)‖≤(48+1920*m^2)*(4/t)^2+(3200*m^3*‖g q‖+576*m*err)/t:=by
 letI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];exact mul_pos hn (by omega))
 intro μ q m t err
 have h₀:0≤ m:=by dsimp [m,M];positivity
 have ht:0<t:=mul_pos (Nat.cast_pos.mpr hn) hη
 have mc:=Vu.DefectActualMesoscopicMarkMeanBudget.actual G η hn hd hη hη₁
 obtain ⟨L,K,h1,c1,h2,c2⟩:=both (Pair G)
 have hh:=Vu.DefectActualMesoscopicRatioSlope.bound G η hn (by omega) hη v b m h₀ hv hb mc h1 c1
 have hh':=Vu.DefectActualMesoscopicRatioSlope.bound G η hn (by omega) hη v b m h₀ hv hb mc (cj h2) (Cavg _ c2)
 let B:=speed (Dtrue G) η
 change ‖Bar (fun s=>h₁ (Dtrue G η s)*B s)-h₁ q*H G η‖≤err at hh
 change ‖Bar (fun s=>star (h₂ (Dtrue G η s))*B s)-star (h₂ q)*H G η‖≤err at hh'
 have hc:‖Bar (fun s=>h₂ (Dtrue G η s)*star (B s))-h₂ q*star (H G η)‖≤err:=by
   rw [←norm_star];simp only [star_sub,star_mul',star_star,Bar,←star_avg] at *;simpa only [star_mul',star_star] using hh'
 let k:=Vu.DefectActualMesoscopicScalarResponse.slope N d η μ
 have hR(s:Pair G):R G η s=(Complex.I/(t:ℂ))*B s:=by
   unfold R B speed t;push_cast;field_simp [(Nat.cast_ne_zero.mpr hn.ne':(N:ℂ)≠0),Complex.ofReal_ne_zero.mpr hη.ne'];ring
 have hr(s:Pair G):‖rhs G η s-(P q k*(Complex.I/(t:ℂ))*(h₁ (Dtrue G η s)*B s)+Q q k*star (Complex.I/(t:ℂ))*(h₂ (Dtrue G η s)*star (B s)))‖≤
   (6*‖curv d η‖+30*‖k‖^2)*(4/t)^2:=by
   have h:=Vu.DefectActualMesoscopicTrueResponse.actual G η s hn hη
   change ‖rhs G η s-(P q k*h₁ (Dtrue G η s)*R G η s+Q q k*h₂ (Dtrue G η s)*star (R G η s))‖≤_ at h
   rw [hR,star_mul'] at h;convert h using 2;ring
 have hs:=Vu.DefectActualMesoscopicSecondTester.actual q k (H G η) (Dtrue G η) B (rhs G η) _ err t ht hr hh hc
 have hB:=center hn hd hη.le hη₁ μ
 have hk:‖k‖≤8*m:=hB.2.2.1
 have hcap':‖H G η‖≤4*m^2:=hcap G η hn hd hη hη₁
 have he:0≤err:=(norm_nonneg _).trans hh
 apply hs.trans;apply add_le_add
 · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
   nlinarith only [hB.2.2.2,pow_le_pow_left₀ (norm_nonneg _) hk 2]
 · apply div_le_div_of_nonneg_right _ ht.le
   have h:=mul_le_mul (mul_le_mul_of_nonneg_right hk (norm_nonneg (g q))) hcap' (norm_nonneg _) (by positivity)
   nlinarith only [h,mul_le_mul_of_nonneg_right hk he]
#print axioms hcap
#print axioms actual
end Vu.DefectActualMesoscopicPhysicalSecond
