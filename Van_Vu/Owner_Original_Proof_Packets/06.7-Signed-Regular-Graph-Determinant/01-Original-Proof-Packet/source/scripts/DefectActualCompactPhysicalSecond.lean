import scripts.DefectActualCompactPhysicalBias
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualMesoscopicCompression Vu.DefectActualMesoscopicRejection Vu.DefectActualRegularSwitchLaw
open Vu.DefectActualSimpleSwitchRatio Vu.DefectActualCompactPhysicalEnergy Vu.DefectActualCompactPhysicalBias
open Vu.DefectActualCompactReversalRoot Vu.DefectMesoscopicQuadraticCenter
namespace Vu.DefectActualCompactPhysicalSecond
variable {N d:ℕ}
theorem actual(G:Vu.DefectUniformGraphEndpoint.RegularGraph N d)(η h:ℝ)(hd:3≤d)(hs:0<h)(hη:h≤η):
 (𝔼 s:Pair G,‖Dtrue G η s-1‖^2)≤12*(M h)^2*energyAt G η:=by
 have hp:=hs.trans_le hη
 have hu:=refBounds d η h hd hs hp
 have hr:=refs d η hd hp
 rw [energyAt,hr.2,Finset.mul_expect]
 apply Finset.expect_le_expect;intro s _
 by_cases H:Admissible (prop G s)
 · have hh:=ratio (prop G s) (fun _=>True) η hp H (by trivial)
   have he:Dtrue G η s=detₛ (X G η s) (Y G η s) (Z G η s):=by simpa only [Dtrue,Vu.DefectActualMesoscopicRejection.prop,Equiv.apply_symm_apply] using hh
   rw [he,←hu.1]
   exact diff _ _ _ _ _ _ (M h) hu.2.2.2.1 (bounds G η h hs hη s).1 (hu.2.1.trans (by linarith only [hu.2.2.2.2])) (bounds G η h hs hη s).2 (hu.2.2.1.trans hu.2.2.2.2)
 · have he:Dtrue G η s=1:=by apply graphRatio_reject _ _ _ hp;change graphOf (restrictedFlip rawFlip (fun _=>True) (prop G s))=graphOf (prop G s);simp [restrictedFlip,rawFlip,H]
   rw [he,sub_self,norm_zero,zero_pow (by decide:2≠0)]
   unfold energy;positivity
#print axioms actual
end Vu.DefectActualCompactPhysicalSecond
