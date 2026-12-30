import scripts.DefectActualRemoteRemainderMoment
import scripts.DefectActualRootStarDiagonal
/-! For a fixed old neighbor column kept in the actual physical root
minor, average first over the original iid remote-edge marks, restricted
afterwards to retained sites. The Ward scale costs the *minor diagonal*
at that neighbor, already controlled by its distance-two Schur law. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectUniformGraphEndpoint Vu.DefectOrientedCovariance
  Vu.DefectActualEdgeWard Vu.DefectActualRemoteRemainderMoment Vu.DefectActualRemoteProfileMoment
  Vu.DefectActualPairedEntryCap Vu.DefectActualSpectralLog Vu.DefectActualAnchorSeparation
namespace Vu.DefectActualNeighborLegWard
variable {N d n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def keptLeg (G:Graph N d) (T:Set (Fin N)) (z:ℂ) (y:(Tᶜ:Set (Fin N))) (x:Fin N):ℝ:=
  if hx:x∉T then ‖green (principal G T) z ⟨x,hx⟩ y‖^2 else 0
theorem actual_edge (G:Graph N d) (hd:0<d) (T:Set (Fin N)) (z:ℂ) (hz:0<z.im) (y:(Tᶜ:Set (Fin N))) (i:Bool):
    (𝔼 e:OrientedEdge G,keptLeg G T z y (endpoint i e.1 e.2.val))=
      (green (principal G T) z y y).im/z.im/(N:ℝ):=by
  rw [one_endpoint_real G hd]
  congr 1
  rw [←Fintype.sum_subtype_add_sum_subtype (fun x:Fin N=>x∉T) (keptLeg G T z y)]
  have h0:(∑ v:{x:Fin N // ¬x∉T},keptLeg G T z y v.val)=0:=by
    apply Finset.sum_eq_zero;intro v _;simp only [keptLeg,dif_neg v.property]
  rw [h0,add_zero]
  have hh:(∑ v:{x:Fin N // x∉T},keptLeg G T z y v.val)=∑ v:(Tᶜ:Set (Fin N)),‖green (principal G T) z v y‖^2:=by
    apply Finset.sum_congr rfl;intro v _;simp only [keptLeg,dif_pos v.property];rfl
  rw [hh];exact ward_identity_column (principal G T) ((shifted_adjacency_hermitian G).submatrix _) z hz y
theorem coordinate {A B:Type*} [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B] (i:A) (F:B→ℝ):
    (𝔼 e:A→B,F (e i))=𝔼 u:B,F u:=by
  let E:=Equiv.funSplitAt i B
  rw [Fintype.expect_equiv E (fun e=>F (e i)) (fun u=>F u.1) (fun _=>rfl),prod_expect]
  simp only [Fintype.expect_const]
theorem actual_column (G:Graph N d) (hd:0<d) (hN:0<N) (T:Set (Fin N)) (z:ℂ) (hz:0<z.im)
    (y:(Tᶜ:Set (Fin N))) (B:sample G n→Prop):
    (𝔼 e:sample G n,if he:kept G T e then if B e then
        ∑ i:I n,‖green (principal G T) z (keptSite G T e he i) y‖^2 else 0 else 0)≤
      (Fintype.card (I n):ℝ)*((green (principal G T) z y y).im/z.im/(N:ℝ)):=by
  haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  have hnon (e:sample G n):0≤∑i:I n,keptLeg G T z y (site G e i):=by
    apply Finset.sum_nonneg;intro i _;unfold keptLeg;split <;> positivity
  calc
    _ ≤ 𝔼 e:sample G n,∑i:I n,keptLeg G T z y (site G e i):=by
      apply Finset.expect_le_expect;intro e _
      by_cases he:kept G T e
      · by_cases hb:B e
        · simp only [dif_pos he,if_pos hb];apply le_of_eq;apply Finset.sum_congr rfl
          intro i _;simp only [keptLeg,dif_pos (he i),keptSite]
        · simpa only [dif_pos he,if_neg hb] using hnon e
      · simpa only [dif_neg he] using hnon e
    _ = _:=by
      simp only [Finset.expect_sum_comm]
      have h(i:I n):(𝔼 e:sample G n,keptLeg G T z y (site G e i))=
          (green (principal G T) z y y).im/z.im/(N:ℝ):=
        (coordinate i.1 (fun e:OrientedEdge G=>keptLeg G T z y (endpoint i.2 e.1 e.2.val))).trans (actual_edge G hd T z hz y i.2)
      simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
#print axioms actual_edge
#print axioms actual_column
end Vu.DefectActualNeighborLegWard
