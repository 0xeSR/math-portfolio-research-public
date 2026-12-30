import scripts.DefectActualCrossRows
/-! For distinct remote coordinates, remove the root puncture from the
*transformed* derivative, in a genuine annealed L² comparison. Its cost
is O(1/(Nη)²); no independence of both ends of a single edge is used. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSpectralLog Vu.DefectActualRemoteProfileMoment
  Vu.DefectActualCrossRows Vu.DefectActualWeightedCross Vu.DefectActualConditionalSwitchDrift
  Vu.DefectActualTransformedCovariance
namespace Vu.DefectActualTwoEdgeUnpuncture
variable {N d n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def deleted (G:Graph N d) (T:Set (Fin N)) (η:ℝ) (h:ℂ) (u v:Fin n) (i k:Bool) (e:sample G n):ℂ:=
  rowTransform h i k (fun a b=>masked G T η e (u,a) (v,b))
def loss (T:Set (Fin N)) (m:ℂ) (ε η:ℝ):ℝ:=
  (Fintype.card (T×T):ℝ)^2*(2*(Fintype.card T:ℝ)*‖m⁻¹‖)^2*((‖m‖+ε)/η)^2/(N:ℝ)/(N:ℝ)
theorem original (G:Graph N d) (η t:ℝ) (i k:Bool) (e f:OrientedEdge G):
    rowTransform ((t:ℂ)*Complex.I) i k (fun a b=>green (G.val.adjMatrix ℂ) ((η:ℂ)*Complex.I)
      (Vu.DefectOrientedCovariance.endpoint a e.1 e.2.val) (Vu.DefectOrientedCovariance.endpoint b f.1 f.2.val))=
       transformed G η t i k e f:=rfl
theorem actual (G:Graph N d) (hd:0<d) (hN:0<N) (T:Set (Fin N)) (η:ℝ) (hη:0<η) (m:ℂ) (hm:m≠0)
    (ε:ℝ) (hε:0≤ε) (root:∀u v:T,‖green (G.val.adjMatrix ℂ) ((η:ℂ)*Complex.I) u.val v.val-(if u=v then m else 0)‖≤ε)
    (small:(Fintype.card T:ℝ)*(‖m⁻¹‖*ε)≤1/2) (t:ℝ) (ht:‖(t:ℂ)*Complex.I‖≤1)
    (u v:Fin n) (hu:u≠v) (i k:Bool):
    (𝔼 e:sample G n,‖transformed G η t i k (e u) (e v)-deleted G T η ((t:ℂ)*Complex.I) u v i k e‖^2)≤16*loss T m ε η:=by
  let z:=(η:ℂ)*Complex.I
  let h:ℂ:=(t:ℂ)*Complex.I
  let R:=green (G.val.adjMatrix ℂ) z
  let A:=fun (e:sample G n) (a b:Bool)=> R (Vu.DefectActualRemoteProfileMoment.site G e (u,a)) (Vu.DefectActualRemoteProfileMoment.site G e (v,b))
  let B:=fun (e:sample G n) (a b:Bool)=>masked G T η e (u,a) (v,b)
  have hz:z.im=η:=by simp [z,Complex.mul_im]
  haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  have hrow(a b:Bool):(𝔼 e:sample G n,‖A e a b-B e a b‖^2)≤loss T m ε η:=by
    let F:=fun (x y:OrientedEdge G)=>‖R (Vu.DefectOrientedCovariance.endpoint a x.1 x.2.val) (Vu.DefectOrientedCovariance.endpoint b y.1 y.2.val)-
      maskedDeletedGreen (G.val.adjMatrix ℂ) T z (Vu.DefectOrientedCovariance.endpoint a x.1 x.2.val) (Vu.DefectOrientedCovariance.endpoint b y.1 y.2.val)‖^2
    change (𝔼 e:sample G n,F (e u) (e v))≤_
    rw [Vu.DefectActualAnchorSeparation.pair_expect u v (Ne.symm hu) F]
    have hw:=Vu.DefectActualRootInverseCap.actual_root_puncture G hd T z m (hz.symm ▸ hη) hm ε hε root small a b
    dsimp only at hw
    rw [hz] at hw;exact hw
  have per(e:sample G n):‖transformed G η t i k (e u) (e v)-deleted G T η h u v i k e‖^2≤4*∑a,∑b,‖A e a b-B e a b‖^2:=by
    rw [←original];change ‖rowTransform h i k (A e)-rowTransform h i k (B e)‖^2≤_
    rw [row_linear];exact row_norm h ht i k _
  have hw:=Finset.expect_le_expect (s:=Finset.univ) (fun e _=>per e)
  rw [←Finset.mul_expect] at hw
  simp only [Finset.expect_sum_comm] at hw
  have hh:=Finset.sum_le_sum (s:=Finset.univ) (fun a _=>Finset.sum_le_sum (s:=Finset.univ) (fun b _=>hrow a b))
  exact hw.trans ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤4)).trans_eq (by simp [Fintype.sum_bool]; ring))
#print axioms original
#print axioms actual
end Vu.DefectActualTwoEdgeUnpuncture
