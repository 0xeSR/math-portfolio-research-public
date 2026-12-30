import scripts.DefectActualMesoscopicRatioSlope
import scripts.DefectActualMesoscopicCenterBudget
/-! Conditional means of all raw physical marked coordinates and their
actual scaled derivatives are bounded by 6(1+|m|); no extra source
estimate and no cap on any individual marked proposal is required. -/
noncomputable section
open Filter Set
open scoped BigOperators Classical Topology
open Vu.DefectActualMesoscopicCompression Vu.DefectActualWeightedCross Vu.DefectActualEdgeResolventMoments
open Vu.DefectActualMesoscopicMeanSlope Vu.DefectActualMesoscopicCenterBudget
open Vu.DefectActualMesoscopicDerivativeEnergy Vu.DefectActualMesoscopicRatioSlope
namespace Vu.DefectActualMesoscopicMarkMeanBudget
variable {N d:ℕ}
theorem meanspeed {S:Type*}[Fintype S](F:ℝ→S→ℂ)(η:ℝ)(h:∀s,DifferentiableAt ℝ (fun t=>F t s) η):
 Bar (speed F η)=(η:ℂ)*deriv (fun t=>Bar (F t)) η:=by
 unfold Bar speed;rw [(avg F η h).deriv,←Finset.mul_expect]
theorem Ader(G:Graph N d)(η:ℝ)(hn:0<N)(hd:3≤d)(hη:0<η)(hη₁:η≤1):
 ‖(η:ℂ)*deriv (fun t=>A N d t (signal G t)) η‖≤M (signal G η):=by
 let μ:=signal G η;let μ':=(η:ℂ)*deriv (signal G) η
 let r':=(η:ℂ)*deriv (R0 (N:=N) (d:=d)) η
 have hm:=scalar G η hη;have hp:=pole (N:=N) (d:=d) η hη hη₁ hn (by omega)
 have ht:=Complex.ofRealCLM.hasDerivAt (x:=η)
 have hη':HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 η:=by simpa using ht
 have h:=(((((hη'.mul_const Complex.I).mul hm.1.hasDerivAt).const_add 1).div_const (d:ℂ)).const_mul 2)
 have hh:=(h.const_sub (1:ℂ)).add (hp.1.hasDerivAt.const_mul 2)
 have he:(η:ℂ)*deriv (fun t=>A N d t (signal G t)) η= -2*Complex.I*((η:ℂ)*μ+(η:ℂ)*μ')/(d:ℂ)+2*r':=by
   unfold A;rw [hh.deriv];dsimp [μ,μ',r'];ring
 have hD:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
 have hμ:‖μ'‖≤‖μ‖:=hm.2.trans (Complex.im_le_norm _)
 rw [he];apply (norm_add_le _ _).trans
 simp only [norm_div,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_ofNat,Complex.norm_natCast]
 have hb:=norm_add_le ((η:ℂ)*μ) ((η:ℂ)*μ')
 simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη] at hb
 have hdiv:=div_le_self (show 0≤2*‖(η:ℂ)*μ+(η:ℂ)*μ'‖ by positivity) hD
 have hr:‖r'‖≤1:=hp.2
 unfold M;change _≤6*(1+‖μ‖)
 nlinarith only [hb,hμ,hr,hdiv,mul_le_mul_of_nonneg_right hη₁ (norm_nonneg μ),mul_le_mul_of_nonneg_right hη₁ (norm_nonneg μ'),norm_nonneg μ]
theorem Jder(G:Graph N d)(η:ℝ)(hn:0<N)(hd:3≤d)(hη:0<η)(hη₁:η≤1):
 ‖(η:ℂ)*deriv (fun t=>J N d t (signal G t)) η‖≤M (signal G η):=by
 have hm:=scalar G η hη;have hp:=pole (N:=N) (d:=d) η hη hη₁ hn (by omega)
 have hh:=(hm.1.hasDerivAt.sub hp.1.hasDerivAt).const_mul (2:ℂ)
 have he:(η:ℂ)*deriv (fun t=>J N d t (signal G t)) η=2*((η:ℂ)*deriv (signal G) η-(η:ℂ)*deriv (R0 (N:=N) (d:=d)) η):=by unfold J;rw [hh.deriv];ring
 rw [he,norm_mul,Complex.norm_ofNat];have h:=norm_sub_le ((η:ℂ)*deriv (signal G) η) ((η:ℂ)*deriv (R0 (N:=N) (d:=d)) η)
 unfold M;linarith only [h,hm.2.trans (Complex.im_le_norm _),hp.2,norm_nonneg (signal G η)]
theorem actual(G:Graph N d)(η:ℝ)(hn:0<N)(hd:3≤d)(hη:0<η)(hη₁:η≤1):
 ∀F∈({X G,Y G,Z G}:Set (ℝ→Pair G→ℂ)),‖Bar (F η)‖≤M (signal G η) ∧‖Bar (speed F η)‖≤M (signal G η):=by
 have hd':0<d:=by omega
 have hs(t)(ht:0<t):=means G t hn hd' ht
 have hc:=center hn hd hη.le hη₁ (signal G η)
 have H(s:Pair G):=Vu.DefectActualMesoscopicRatioSlope.diff G η hη s
 have eX:(fun t=>Bar (X G t))=ᶠ[𝓝 η] (fun t=>A N d t (signal G t)):=by filter_upwards [lt_mem_nhds hη] with t ht;exact (hs t ht).1
 have eY:(fun t=>Bar (Y G t))=ᶠ[𝓝 η] (fun t=>J N d t (signal G t)):=by filter_upwards [lt_mem_nhds hη] with t ht;exact (hs t ht).2.1
 have eZ:(fun t=>Bar (Z G t))=ᶠ[𝓝 η] (fun t=>J N d t (signal G t)):=by filter_upwards [lt_mem_nhds hη] with t ht;exact (hs t ht).2.2
 intro F hF;rcases hF with (rfl|rfl|hF)
 · rw [meanspeed (X G) η (fun s=>(H s).1),eX.deriv_eq,show Bar (X G η)=A N d η (signal G η) from eX.self_of_nhds];exact ⟨hc.1,Ader G η hn hd hη hη₁⟩
 · rw [meanspeed (Y G) η (fun s=>(H s).2.1),eY.deriv_eq,show Bar (Y G η)=J N d η (signal G η) from eY.self_of_nhds];exact ⟨hc.2.1,Jder G η hn hd hη hη₁⟩
 · have e:F=Z G:=Set.mem_singleton_iff.mp hF;subst F
   rw [meanspeed (Z G) η (fun s=>(H s).2.2),eZ.deriv_eq,show Bar (Z G η)=J N d η (signal G η) from eZ.self_of_nhds];exact ⟨hc.2.1,Jder G η hn hd hη hη₁⟩
#print axioms actual
end Vu.DefectActualMesoscopicMarkMeanBudget
