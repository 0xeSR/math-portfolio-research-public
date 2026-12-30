import scripts.DefectActualMesoscopicScalarResponse
import scripts.DefectActualMesoscopicRejection
import scripts.DefectActualMesoscopicRatioDerivative
import scripts.DefectActualTraceRankShift
/-! Actual bounded second tester: after multiplication by g, the two
Wirtinger linear terms become the two true ratio derivatives with
removable inverse factors. The exact rank-two switch contributes an
unconditional t^{-2} Taylor remainder. -/
noncomputable section
open scoped Classical BigOperators ComplexConjugate
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualMesoscopicCompression
open Vu.DefectActualMesoscopicScalarResponse Vu.DefectActualMesoscopicRemovableTest
open Vu.DefectActualMesoscopicRejection Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualMesoscopicTrueResponse
variable {N d:ℕ}
abbrev τ (N d:ℕ):=switchEquiv N d (fun _=>True)
def start(G:Graph N d)(η:ℝ):ℂ:=signal G η
def finish(G:Graph N d)(η:ℝ)(s:Pair G):ℂ:=signal (graphOf (τ N d (prop G s))) η
def R(G:Graph N d)(η:ℝ)(s:Pair G):ℂ:=Complex.I*deriv (fun t=>Dtrue G t s) η/(N:ℂ)
theorem start_eq(G:Graph N d)(η:ℝ)(s:Pair G):signal (graphOf (prop G s)) η=start G η:=rfl
theorem lin(G:Graph N d)(η:ℝ)(s:Pair G)(hn:0<N)(hη:0<η)(p q:ℂ):
 let δ:=finish G η s-start G η;let w:=Dtrue G η s
 (p*δ+q*star δ)*g w=p*h₁ w*R G η s+q*h₂ w*star (R G η s):=by
 intro δ w
 have h:=Vu.DefectActualMesoscopicRatioDerivative.removed (τ N d) graphOf η (prop G s) hn hη
 change g w*δ=h₁ w*R G η s ∧g w*star δ=h₂ w*star (R G η s) at h
 linear_combination p*h.1+q*h.2
theorem actual(G:Graph N d)(η:ℝ)(s:Pair G)(hn:0<N)(hη:0<η):
 let μ:=start G η;let ν:=finish G η s;let w:=Dtrue G η s
 let q:=D N d η μ;let k:=Vu.DefectActualMesoscopicScalarResponse.slope N d η μ
 ‖(resp N d η ν-resp N d η μ)*g w-(P q k*h₁ w*R G η s+Q q k*h₂ w*star (R G η s))‖≤
 (6*‖curv d η‖+30*‖k‖^2)*(4/((N:ℝ)*η))^2:=by
 intro μ ν w q k;let δ:=ν-μ
 have hμ:μ+δ=ν:=by dsimp [δ];ring
 have h:=rem N d η μ δ
 change ‖resp N d η (μ+δ)-resp N d η μ-(P q k*δ+Q q k*star δ)‖≤(6*‖curv d η‖+30*‖k‖^2)*‖δ‖^2 at h
 rw [hμ] at h
 have hδ:‖δ‖≤4/((N:ℝ)*η):=by
   simpa only [δ,ν,μ,start,finish,norm_sub_rev] using Vu.DefectActualTraceRankShift.actual (prop G s) (fun _=>True) η hη
 rw [←lin G η s hn hη (P q k) (Q q k)];change ‖(resp N d η ν-resp N d η μ)*g w-(P q k*δ+Q q k*star δ)*g w‖≤_
 rw [←sub_mul,norm_mul]
 have hb:=mul_le_mul h (bounded w) (norm_nonneg _) (by positivity)
 simpa only [mul_one] using hb.trans (by rw [mul_one];apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hδ 2);positivity)
#print axioms lin
#print axioms actual
end Vu.DefectActualMesoscopicTrueResponse
