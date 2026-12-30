import scripts.DefectActualTwoEdgeUnpuncture
import scripts.DefectActualRightColumn
/-! The actual all-bonds-deleted resolvent entry at distinct marks is
now compared in L² directly to the original, unpunctured graph's
tree-transformed observable used in the covariance calculation. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion Vu.DefectActualFixedRemoteMoment
  Vu.DefectActualFixedRemoteJet Vu.DefectActualRemoteRemainderMoment Vu.DefectActualRemoteProfileMoment
  Vu.DefectActualTwoEdgeUnpuncture Vu.DefectActualCrossRows Vu.DefectActualTransformedCovariance
namespace Vu.DefectActualPhysicalCrossMean
variable {N d n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def score (G:Graph N d) (T:Set (Fin N)) (η t:ℝ) (B:sample G n→Prop) (u v:Fin n) (i k:Bool) (e:sample G n):ℝ:=
  if hk:kept G T e then if B e then let f:=keptSite G T e hk
    ‖green (principal G T-edges f) ((η:ℂ)*Complex.I) (f (u,i)) (f (v,k))-transformed G η t i k (e u) (e v)‖^2 else 0 else 0
theorem actual (G:Graph N d) (hd:0<d) (hN:0<N) (T:Set (Fin N)) (η:ℝ) (hη:0<η) (mr m:ℂ)
    (t εr ε:ℝ) (hmr:mr≠0) (hεr:0≤εr)
    (root:∀u v:T,‖green (G.val.adjMatrix ℂ) ((η:ℂ)*Complex.I) u.val v.val-(if u=v then mr else 0)‖≤εr)
    (smallRoot:(Fintype.card T:ℝ)*(‖mr⁻¹‖*εr)≤1/2)
    (hh:‖(t:ℂ)*Complex.I‖≤1) (ht:((t:ℂ)*Complex.I)*(1+m*((t:ℂ)*Complex.I))=m) (hε:0≤ε)
    (small:8*(Fintype.card (I n):ℝ)*ε≤1)
    (B:sample G n→Prop) (u v:Fin n) (hu:u≠v) (i k:Bool)
    (he:∀e,kept G T e→B e→∀a b,‖masked G T η e a b-K₀ m ((t:ℂ)*Complex.I) a b‖≤ε):
    (𝔼 e:sample G n,score G T η t B u v i k e)≤
      2*(coeff n*(Fintype.card (I n):ℝ)^2*ε^2*scale G T η mr εr)+32*loss T mr εr η:=by
  let h:ℂ:=(t:ℂ)*Complex.I
  let z:ℂ:=(η:ℂ)*Complex.I
  let D:=fun (e:sample G n)=>transformed G η t i k (e u) (e v)-deleted G T η h u v i k e
  have hpt(e:sample G n):score G T η t B u v i k e≤
      2*fixedScore G T η m h ε B (u,i) (v,k) e+2*‖D e‖^2:=by
    by_cases hk:kept G T e
    · by_cases hb:B e
      · let f:=keptSite G T e hk
        have hc:B e ∧ ∀a b,‖masked G T η e a b-K₀ m h a b‖≤ε:=⟨hb,he e hk hb⟩
        have hm:deleted G T η h u v i k e=rowTransform h i k (fun a b=>green (principal G T) z (f (u,a)) (f (v,b))):=by
          unfold deleted;rw [←kept_box G T η e hk];simp only [box_entry];rfl
        let X:=green (principal G T-edges f) z (f (u,i)) (f (v,k))
        let U:=deleted G T η h u v i k e
        let V:=transformed G η t i k (e u) (e v)
        have hs:‖X-U‖^2=fixedRem (principal G T) z f h (u,i) (v,k):=by
          dsimp only [U,X];rw [hm];exact finite_residual _ _ _ _ _ _ hu _ _
        simp only [score,fixedScore,dif_pos hk,if_pos hb,if_pos hc]
        have hw:=Vu.DefectActualPuncturedCrossMoment.square_add (X-U) (X-V)
        have ha:(X-U)-(X-V)=V-U:=by abel
        rw [ha,hs] at hw;exact hw
      · have hn:¬(B e ∧ ∀a b,‖masked G T η e a b-K₀ m h a b‖≤ε):=fun h=>hb h.1
        simp only [score,fixedScore,dif_pos hk,if_neg hb,if_neg hn,mul_zero,zero_add]
        positivity
    · simp only [score,fixedScore,dif_neg hk,mul_zero,zero_add];positivity
  have hw:=Finset.expect_le_expect (s:=Finset.univ) (fun e _=>hpt e)
  rw [Finset.expect_add_distrib,←Finset.mul_expect,←Finset.mul_expect] at hw
  have hF:=Vu.DefectActualFixedRemoteMoment.actual G hd hN n T η hη mr m h εr ε hmr hεr root smallRoot hh ht hε small B (u,i) (v,k)
  have hP:=Vu.DefectActualTwoEdgeUnpuncture.actual G hd hN T η hη mr hmr εr hεr root smallRoot t hh u v hu i k
  exact hw.trans ((add_le_add (mul_le_mul_of_nonneg_left hF (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ)≤2))).trans_eq (by ring))
#print axioms actual
end Vu.DefectActualPhysicalCrossMean
