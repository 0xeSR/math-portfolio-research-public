import scripts.DefectActualRemoteCutColumn
import scripts.DefectActualPuncturedOwnLaw
/-! For a fixed original graph and fixed deleted roots the entire remote
part of the actual post-cut column costs one punctured own-edge score plus
the annealed cross-profile energy. The full chart event is arbitrary;
its projection to a single sampled edge is used only as a majorant. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualVariableRemoteBlocks Vu.DefectActualRegularSwitchLaw Vu.DefectActualSpectralLog
  Vu.DefectActualRemoteRemainderMoment Vu.DefectActualRemoteProfileMoment
namespace Vu.DefectActualRemoteCutMean
variable {N d n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def score (G:Graph N d) (T:Set (Fin N)) (η:ℝ) (B:sample G n→Prop) (k:Fin n) (e:sample G n):ℝ:=
  if hk:kept G T e then if B e then
    let f:=keptSite G T e hk
    ∑p:Fin n,‖green (principal G T-edges f) ((η:ℂ)*Complex.I) (f (p,false)) (f (k,true))‖^2 else 0 else 0
def projection (G:Graph N d) (T:Set (Fin N)) (B:sample G n→Prop) (k:Fin n) (u:OrientedEdge G):Prop:=
  ∃e:sample G n,e k=u ∧ kept G T e ∧ B e
theorem actual (G:Graph N d) (hd:0<d) (hN:0<N) (T:Set (Fin N)) (η:ℝ) (hη:0<η) (mr m h:ℂ)
    (εr ε:ℝ) (hmr:mr≠0) (hεr:0≤εr)
    (root:∀u v:T,‖green (G.val.adjMatrix ℂ) ((η:ℂ)*Complex.I) u.val v.val-(if u=v then mr else 0)‖≤εr)
    (smallRoot:(Fintype.card T:ℝ)*(‖mr⁻¹‖*εr)≤1/2)
    (hh:‖h‖≤1) (ht:h*(1+m*h)=m) (hε:0≤ε) (small:8*(Fintype.card (I n):ℝ)*ε≤1)
    (B:sample G n→Prop) (k:Fin n)
    (he:∀e,(hk:kept G T e)→B e→∀a b,‖masked G T η e a b-K₀ m h a b‖≤ε):
    (𝔼 e:sample G n,score G T η B k e)≤
       2*(𝔼 u:OrientedEdge G,Vu.DefectActualPuncturedOwnLaw.cutScore G T η (projection G T B k) u)+
       (n:ℝ)*162*(Fintype.card (I n):ℝ)^12*scale G T η mr εr:=by
  let z:=(η:ℂ)*Complex.I
  let W:=Vu.DefectActualPuncturedOwnLaw.cutScore G T η (projection G T B k)
  let A:ℝ:=(n:ℝ)*162*(Fintype.card (I n):ℝ)^10
  have hn:0≤A:=by dsimp [A];positivity
  have hW(u:OrientedEdge G):0≤W u:=by unfold W Vu.DefectActualPuncturedOwnLaw.cutScore;split <;> first | exact le_rfl | (split <;> positivity)
  have hrow(e:sample G n):score G T η B k e≤2*W (e k)+A*energy (masked G T η e):=by
    have hpos:0≤2*W (e k)+A*energy (masked G T η e):=add_nonneg (mul_nonneg (by norm_num) (hW _))
      (mul_nonneg hn (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))))
    by_cases hk:kept G T e
    · by_cases hB:B e
      · let f:=keptSite G T e hk
        have heq:=kept_box G T η e hk
        have hm(a b:I n):‖green (principal G T) z (f a) (f b)-K₀ m h a b‖≤ε:=by
          have u:=he e hk hB a b;rw [←heq,box_entry] at u;exact u
        have hH:(principal G T).IsHermitian:=(shifted_adjacency_hermitian G).submatrix _
        have hw:=Vu.DefectActualRemoteCutColumn.physical (principal G T) hH z (by simpa [z,Complex.mul_im] using hη) f m h ε hh ht hε small hm k
        have hkeep:Vu.DefectActualSameMateMean.keep T (e k):=fun p=>hk (k,p.2)
        have hE:projection G T B k (e k):=⟨e,rfl,hk,hB⟩
        have hsingle:oneCut (principal G T) z f k false true=
            green (principal G T-edges (Vu.DefectActualSameMateMean.keptF T (e k) hkeep)) z
            (Vu.DefectActualSameMateMean.keptF T (e k) hkeep (0,false))
            (Vu.DefectActualSameMateMean.keptF T (e k) hkeep (0,true)):=by
          unfold oneCut chunk Vu.DefectActualVariableRemoteBlocks.row;rw [box_entry];rfl
        simp only [score,dif_pos hk,if_pos hB,W,Vu.DefectActualPuncturedOwnLaw.cutScore,dif_pos hkeep,if_pos hE]
        change (∑p,‖green (principal G T-edges f) z (f (p,false)) (f (k,true))‖^2)≤_
        rw [←hsingle]
        rw [←heq]
        exact hw
      · simpa only [score,dif_pos hk,if_neg hB] using hpos
    · simpa only [score,dif_neg hk] using hpos
  have hw:=Finset.expect_le_expect (s:=Finset.univ) (fun e _=>hrow e)
  rw [Finset.expect_add_distrib,←Finset.mul_expect,←Finset.mul_expect] at hw
  haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  rw [Vu.DefectActualNeighborLegWard.coordinate k W] at hw
  exact hw.trans (add_le_add_left ((mul_le_mul_of_nonneg_left (actual_energy G hd hN n T η hη mr hmr εr hεr root smallRoot) hn).trans_eq (by dsimp [A];ring)) _)
#print axioms actual
end Vu.DefectActualRemoteCutMean
