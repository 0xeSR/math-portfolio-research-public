import scripts.DefectActualCompactPhysicalSecond
import scripts.DefectActualMesoscopicUpperSeed
/-! Finite determinant-ratio bounds for the literal ordinary switch when
the genuine regularized adjacency resolvent is bounded entrywise. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualWeightedCross
open Vu.DefectActualConditionalSwitchDrift Vu.DefectActualMesoscopicCompression Vu.DefectActualMesoscopicRejection
open Vu.DefectMesoscopicQuadraticCenter
namespace Vu.DefectActualSignedSwitchCap
variable {N d:ℕ}
def safe (G:Graph N d)(η B:ℝ):Prop:=∀i j:Fin N,‖resolvent G η i j‖≤B
def upper(B:ℝ):ℝ:=(1+4*B)^2+(4*B)^2
theorem one_le(B:ℝ)(hB:0≤B):1≤upper B:=by unfold upper;nlinarith only [hB,sq_nonneg B]
theorem entries(G:Graph N d)(η B:ℝ)(H:safe G η B)(s:Pair G):
 ‖X G η s‖≤1+4*B ∧ ‖Y G η s‖≤4*B ∧ ‖Z G η s‖≤4*B:=by
 have pp(e:OrientedEdge G):‖p G η e‖≤B:=H e.1 e.2.val
 have uu(e:OrientedEdge G):‖u G η e‖≤B:=H e.1 e.1
 have vv(e:OrientedEdge G):‖v G η e‖≤B:=H e.2.val e.2.val
 have cc(i j:Bool):‖C G η i j s.1 s.2‖≤B:=H _ _
 have a:=norm_sub_le (1:ℂ) (p G η s.1);rw [norm_one] at a
 have b:=norm_sub_le (1-p G η s.1) (p G η s.2)
 have c:=norm_add_le (1-p G η s.1-p G η s.2) (C G η false true s.1 s.2)
 have e:=norm_add_le (1-p G η s.1-p G η s.2+C G η false true s.1 s.2) (C G η true false s.1 s.2)
 have y:=norm_sub_le (u G η s.1+u G η s.2) (2*C G η false false s.1 s.2)
 have z:=norm_sub_le (v G η s.1+v G η s.2) (2*C G η true true s.1 s.2)
 rw [norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num] at y z
 refine ⟨?_,?_,?_⟩
 · unfold X;linarith only [a,b,c,e,pp s.1,pp s.2,cc false true,cc true false]
 · unfold Y;linarith only [y,norm_add_le (u G η s.1) (u G η s.2),uu s.1,uu s.2,cc false false]
 · unfold Z;linarith only [z,norm_add_le (v G η s.1) (v G η s.2),vv s.1,vv s.2,cc true true]
def T (N d:ℕ):Proposal N d≃Proposal N d:=switchEquiv N d (fun _=>True)
theorem ratiocap(s:Proposal N d)(η B:ℝ)(hη:0<η)(hB:0≤B)(H:safe (graphOf s) η B):
 ‖graphRatio (T N d) graphOf η s‖≤upper B:=by
 by_cases ha:Admissible s
 · rw [show graphRatio (T N d) graphOf η s=_ from ratio s (fun _=>True) η hη ha (by trivial)]
   obtain ⟨hx,hy,hz⟩:=entries (graphOf s) η B H (proposalEquiv N d s).2
   unfold detₛ;apply (norm_sub_le ..).trans;rw [norm_pow,norm_mul]
   exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2) ((mul_le_mul hy hz (norm_nonneg _) (by positivity : 0≤4*B)).trans_eq (sq _).symm)
 · have hr:graphRatio (T N d) graphOf η s=1:=by
     apply graphRatio_reject _ _ _ hη;change graphOf (restrictedFlip rawFlip (fun _=>True) s)=graphOf s;simp [restrictedFlip,rawFlip,ha]
   rw [hr,norm_one];exact one_le B hB
theorem logcap(s:Proposal N d)(η B:ℝ)(hη:0<η)(hB:0≤B)(h:safe (graphOf s) η B)(h':safe (graphOf (T N d s)) η B):
 |Real.log ‖graphRatio (T N d) graphOf η s‖|≤Real.log (upper B):=by
 have hr:=ratiocap s η B hη hB h
 have hs:=ratiocap (T N d s) η B hη hB h'
 have hi:Function.Involutive (T N d):=restrictedFlip_involutive rawFlip (rawFlip_involutive N d) (fun _=>True)
 rw [graphRatio_reverse _ hi,norm_inv] at hs
 have hp:=norm_pos_iff.mpr (graphRatio_nonzero (T N d) graphOf η hη s)
 have h₁:=Real.log_le_log hp hr
 have h₂:=Real.log_le_log (inv_pos.mpr hp) hs
 rw [Real.log_inv] at h₂;exact abs_le.mpr ⟨by linarith only [h₂],h₁⟩
#print axioms ratiocap
#print axioms logcap
end Vu.DefectActualSignedSwitchCap
