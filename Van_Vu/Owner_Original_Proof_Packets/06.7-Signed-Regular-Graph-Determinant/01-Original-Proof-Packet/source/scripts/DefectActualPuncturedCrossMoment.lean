import scripts.DefectActualRootInverseCap
/-! A true root-deleted cross entry sampled at two distinct independent
remote marks has the sharp Ward-scale second moment. This is the energy
input in the many-block jet; no independence after acceptance is used. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEdgeWard Vu.DefectActualRootInverseCap Vu.DefectActualRegularSwitchLaw
  Vu.DefectActualEdgeResolventMoments
  Vu.DefectActualSpectralLog Vu.DefectOrientedCovariance
namespace Vu.DefectActualPuncturedCrossMoment
variable {N d:ℕ}
theorem square_add (a b:ℂ):‖b‖^2≤2*‖a‖^2+2*‖a-b‖^2:=by
  have h:=norm_add_le a (b-a);rw [add_sub_cancel] at h
  rw [norm_sub_rev] at h
  have hx:=pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖-‖a-b‖)]
theorem actual (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (hd:0<d) (T:Set (Fin N))
    (η:ℝ) (hη:0<η) (m:ℂ) (hm:m≠0) (ε:ℝ) (hε:0≤ε)
    (he:∀u v:T,‖green (G.val.adjMatrix ℂ) ((η:ℂ)*Complex.I) u.val v.val-(if u=v then m else 0)‖≤ε)
    (hs:(Fintype.card T:ℝ)*(‖m⁻¹‖*ε)≤1/2) (i j:Bool):
    let H:=G.val.adjMatrix ℂ
    let z:=(η:ℂ)*Complex.I
    (𝔼 e:OrientedEdge G,𝔼 f:OrientedEdge G,
       ‖maskedDeletedGreen H T z (endpoint i e.1 e.2.val) (endpoint j f.1 f.2.val)‖^2)≤
       2*(signal G η).im/((N:ℝ)*η)+
       2*((Fintype.card (T×T):ℝ)^2*(2*(Fintype.card T:ℝ)*‖m⁻¹‖)^2*((‖m‖+ε)/η)^2/(N:ℝ)/(N:ℝ)):=by
  dsimp only
  let H:=G.val.adjMatrix ℂ
  let z:=(η:ℂ)*Complex.I
  let K:=fun (e f:OrientedEdge G)=>green H z (endpoint i e.1 e.2.val) (endpoint j f.1 f.2.val)
  let Q:=fun (e f:OrientedEdge G)=>maskedDeletedGreen H T z (endpoint i e.1 e.2.val) (endpoint j f.1 f.2.val)
  have h0:(𝔼 e:OrientedEdge G,𝔼 f:OrientedEdge G,‖K e f‖^2)=(signal G η).im/((N:ℝ)*η):=by
    simpa only [Complex.normSq_eq_norm_sq] using actual_cross_ward G hd η hη i j
  have hz:z.im=η:=by simp [z,Complex.mul_im]
  have hcorr:=actual_root_puncture G hd T z m (hz.symm ▸ hη) hm ε hε he hs i j
  dsimp only at hcorr
  rw [hz] at hcorr
  have hh := Finset.expect_le_expect (s:=Finset.univ) (fun (e:OrientedEdge G) _=>
    Finset.expect_le_expect (s:=Finset.univ) (fun (f:OrientedEdge G) _=>square_add (K e f) (Q e f)))
  simp only [Finset.expect_add_distrib,←Finset.mul_expect] at hh
  rw [h0] at hh
  exact hh.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hcorr (by norm_num : (0:ℝ)≤2)) _).trans_eq (by ring))
#print axioms actual
end Vu.DefectActualPuncturedCrossMoment
