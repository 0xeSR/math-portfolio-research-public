import scripts.DefectActualMesoscopicConditionalBias
import scripts.DefectActualMesoscopicSharpWard
/-! The entire independently sampled true-edge compression energy is a
fixed finite combination of the checked pair variances, without a supremum cutoff. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualEdgeResolventMoments
open Vu.DefectActualWeightedCross Vu.DefectActualConditionalSwitchDrift Vu.DefectMesoscopicQuadraticCenter
open Vu.DefectActualMesoscopicCompression
namespace Vu.DefectActualMesoscopicPhysicalEnergy
variable {N d:ℕ}
def sites (G:Graph N d)(s:Pair G):Fin 4→Fin N:=![s.1.1,s.1.2.val,s.2.1,s.2.2.val]
def ent (G:Graph N d)(η:ℝ)(i j:Fin 4)(s:Pair G):ℂ:=(shifted G η)⁻¹ (sites G s i) (sites G s j)
def cen {S:Type*}[Fintype S](f:S→ℂ)(s:S):ℂ:=f s-𝔼 t,f t
theorem coord(G:Graph N d)(η:ℝ)(s:Pair G):
 X G η s=1-ent G η 0 1 s-ent G η 2 3 s+ent G η 0 3 s+ent G η 1 2 s ∧
 Y G η s=ent G η 0 0 s+ent G η 2 2 s-2*ent G η 0 2 s ∧
 Z G η s=ent G η 1 1 s+ent G η 3 3 s-2*ent G η 1 3 s:=by
 exact ⟨rfl,rfl,rfl⟩
theorem four(a b c d:ℂ):‖a+b+c+d‖^2≤4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2):=by
 have h:=Vu.DefectActualMesoscopicFilteredVariance.four a (-Complex.I*b) c d
 have he:Complex.I*(-Complex.I*b)=b:=by rw [←mul_assoc,mul_neg,←sq,Complex.I_sq];ring
 simpa only [he,norm_mul,norm_neg,Complex.norm_I,one_mul] using h
theorem energy₄ {S:Type*}[Fintype S][Nonempty S](f g h k:S→ℂ)(v:ℝ)
 (hf:(𝔼 s,‖f s‖^2)≤v)(hg:(𝔼 s,‖g s‖^2)≤v)(hh:(𝔼 s,‖h s‖^2)≤v)(hk:(𝔼 s,‖k s‖^2)≤v):
 (𝔼 s,‖f s+g s+h s+k s‖^2)≤16*v:=by
 apply (Finset.expect_le_expect (s:=Finset.univ) (fun s _=>four (f s) (g s) (h s) (k s))).trans
 rw [←Finset.mul_expect];simp only [Finset.expect_add_distrib];linarith only [hf,hg,hh,hk]
set_option maxHeartbeats 1000000 in
theorem actual(G:Graph N d)(η v₀:ℝ)(hN:0<N)(hd:0<d)(hη:0<η)
 (hv:∀i j:Fin 4,(𝔼 s:Pair G,‖cen (ent G η i j) s‖^2)≤v₀):
 (𝔼 s:Pair G,energy (X G η s) (Y G η s) (Z G η s) (A N d η (signal G η)) (J N d η (signal G η)) (J N d η (signal G η)))≤48*v₀:=by
 letI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
 let z:=fun i j=>cen (ent G η i j)
 have hn(i j:Fin 4):(𝔼 s:Pair G,‖-z i j s‖^2)≤v₀:=by simpa only [norm_neg] using hv i j
 have hX:=energy₄ (fun s=>-z 0 1 s) (fun s=>-z 2 3 s) (z 0 3) (z 1 2) v₀ (hn _ _) (hn _ _) (hv _ _) (hv _ _)
 have hY:=energy₄ (z 0 0) (z 2 2) (fun s=>-z 0 2 s) (fun s=>-z 0 2 s) v₀ (hv _ _) (hv _ _) (hn _ _) (hn _ _)
 have hZ:=energy₄ (z 1 1) (z 3 3) (fun s=>-z 1 3 s) (fun s=>-z 1 3 s) v₀ (hv _ _) (hv _ _) (hn _ _) (hn _ _)
 have hm:=means G η hN hd hη
 have hx(s:Pair G):X G η s-A N d η (signal G η)= -z 0 1 s+-z 2 3 s+z 0 3 s+z 1 2 s:=by
   rw [←hm.1];simp_rw [(coord G η _).1];simp only [z,cen,Finset.expect_add_distrib,Finset.expect_sub_distrib,Fintype.expect_const];ring
 have hy(s:Pair G):Y G η s-J N d η (signal G η)=z 0 0 s+z 2 2 s+-z 0 2 s+-z 0 2 s:=by
   rw [←hm.2.1];simp_rw [(coord G η _).2.1];simp only [z,cen,Finset.expect_add_distrib,Finset.expect_sub_distrib,←Finset.mul_expect];ring
 have hz(s:Pair G):Z G η s-J N d η (signal G η)=z 1 1 s+z 3 3 s+-z 1 3 s+-z 1 3 s:=by
   rw [←hm.2.2];simp_rw [(coord G η _).2.2];simp only [z,cen,Finset.expect_add_distrib,Finset.expect_sub_distrib,←Finset.mul_expect];ring
 simp only [energy,hx,hy,hz,Finset.expect_add_distrib]
 linarith only [hX,hY,hZ]
#print axioms coord
#print axioms actual
end Vu.DefectActualMesoscopicPhysicalEnergy
