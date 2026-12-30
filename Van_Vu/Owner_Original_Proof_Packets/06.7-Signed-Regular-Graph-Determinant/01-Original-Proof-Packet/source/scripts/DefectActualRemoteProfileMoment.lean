import scripts.DefectActualVariableRemoteBlocks
import scripts.DefectActualPuncturedCrossMoment
import scripts.DefectActualAnchorSeparation
/-! Cross-profile energy for n independent actual oriented remote-edge
marks on a fixed old graph and old root set. The two ends of any one edge
are never treated as independent. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualVariableRemoteBlocks
  Vu.DefectActualRegularSwitchLaw Vu.DefectActualSpectralLog Vu.DefectOrientedCovariance
  Vu.DefectActualEdgeResolventMoments Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualRemoteProfileMoment
variable {N d n:ℕ}
abbrev sample (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (n:ℕ):=Fin n→OrientedEdge G
def site (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (e:sample G n) (i:I n):Fin N:=
  endpoint i.2 (e i.1).1 (e i.1).2.val
def masked (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (T:Set (Fin N)) (η:ℝ) (e:sample G n):M (I n):=
  fun i j=>maskedDeletedGreen (G.val.adjMatrix ℂ) T ((η:ℂ)*Complex.I) (site G e i) (site G e j)
def energy (A:M (I n)):ℝ:=∑a,∑b,‖(A-cutBase A) a b‖^2
def scale (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (T:Set (Fin N)) (η:ℝ) (m:ℂ) (ε:ℝ):ℝ:=
  2*(signal G η).im/((N:ℝ)*η)+
       2*((Fintype.card (T×T):ℝ)^2*(2*(Fintype.card T:ℝ)*‖m⁻¹‖)^2*((‖m‖+ε)/η)^2/(N:ℝ)/(N:ℝ))
theorem actual_energy (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (hd:0<d) (hN:0<N) (n:ℕ) (T:Set (Fin N))
    (η:ℝ) (hη:0<η) (m:ℂ) (hm:m≠0) (ε:ℝ) (hε:0≤ε)
    (he:∀u v:T,‖green (G.val.adjMatrix ℂ) ((η:ℂ)*Complex.I) u.val v.val-(if u=v then m else 0)‖≤ε)
    (hs:(Fintype.card T:ℝ)*(‖m⁻¹‖*ε)≤1/2):
    (𝔼 e:sample G n,energy (masked G T η e))≤(Fintype.card (I n):ℝ)^2*scale G T η m ε:=by
  let W:=scale G T η m ε
  haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
  have hrow:=Vu.DefectActualPuncturedCrossMoment.actual G hd T η hη m hm ε hε he hs
  have hw:0≤W:=(Finset.expect_nonneg (fun _ _=>Finset.expect_nonneg (fun _ _=>sq_nonneg _))).trans (hrow false false)
  have hpair (i j:I n):
      (𝔼 e:sample G n,‖(masked G T η e-cutBase (masked G T η e)) i j‖^2)≤W:=by
    rcases i with ⟨u,a⟩;rcases j with ⟨v,b⟩
    by_cases eq:u=v
    · subst v;simp [cutBase,Vu.DefectActualVariableRemoteBlocks.diag,Vu.DefectActualVariableRemoteBlocks.row,hw]
    · let F:=fun (x y:OrientedEdge G)=>‖maskedDeletedGreen (G.val.adjMatrix ℂ) T ((η:ℂ)*Complex.I)
        (endpoint a x.1 x.2.val) (endpoint b y.1 y.2.val)‖^2
      have h:=Vu.DefectActualAnchorSeparation.pair_expect u v (Ne.symm eq) F
      simpa only [Matrix.sub_apply,cutBase,Vu.DefectActualVariableRemoteBlocks.diag,eq,if_false,
        sub_zero,masked,site,F] using h.le.trans (hrow a b)
  unfold energy
  simp only [Finset.expect_sum_comm]
  exact (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hpair i j))).trans_eq
    (by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,W];ring)
#print axioms actual_energy
end Vu.DefectActualRemoteProfileMoment
