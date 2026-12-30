import scripts.DefectActualRemoteCutMean
import scripts.DefectActualWholeCutLeg
/-! Exact annealed square norm of a physical *right* insertion column:
old neighbors plus all remote b-terminals. The two ends of any one
edge may be perfectly correlated, and no independence survives or is
required after restricting the full chart event. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualRegularSwitchLaw Vu.DefectActualSpectralLog Vu.DefectActualRemoteRemainderMoment
  Vu.DefectActualRemoteProfileMoment
namespace Vu.DefectActualRightColumn
variable {N d n:ℕ} {V:Type*} [Fintype V] [DecidableEq V]
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
omit [Fintype V] in
theorem edges_symmetric (f:I n→V):(edges f).transpose=edges f:=by
  have hJ:((Vu.DefectActualPairedEntryCap.J:M (I n))).transpose=Vu.DefectActualPairedEntryCap.J:=by
    ext a b;by_cases he:Vu.DefectActualPairedEntryCap.swap a=b
    · have hr:Vu.DefectActualPairedEntryCap.swap b=a:=by rw [←he,swap_swap]
      simp [Matrix.transpose_apply,Vu.DefectActualPairedEntryCap.J,he,hr]
    · have hr:Vu.DefectActualPairedEntryCap.swap b≠a:=fun eq=>he ((swap_eq_iff b a).mp eq).symm
      simp [Matrix.transpose_apply,Vu.DefectActualPairedEntryCap.J,he,hr]
  simp only [edges,Matrix.transpose_mul,Matrix.transpose_transpose,hJ,Matrix.mul_assoc]
theorem cut_symmetric (G:Graph N d) (T:Set (Fin N)) (f:I n→(Tᶜ:Set (Fin N))) (z:ℂ)
    (x y:(Tᶜ:Set (Fin N))):green (principal G T-edges f) z x y=green (principal G T-edges f) z y x:=by
  have hs:(principal G T).transpose=principal G T:=by
    ext i k;exact congrArg (fun M:Matrix (Fin N) (Fin N) ℂ=>M i.val k.val) (G.val.transpose_adjMatrix (α:=ℂ))
  have hw:=green_transpose (principal G T-edges f) z
  rw [Matrix.transpose_sub,hs,edges_symmetric] at hw
  exact congrArg (fun M:Matrix (Tᶜ:Set (Fin N)) (Tᶜ:Set (Fin N)) ℂ=>M y x) hw

def score (G:Graph N d) (T:Set (Fin N)) (η:ℝ) (Y:Fin n→(Tᶜ:Set (Fin N))) (B:sample G n→Prop)
    (k:Fin n) (e:sample G n):ℝ:=
  if hk:kept G T e then if B e then
    let f:=keptSite G T e hk
    let Q:=green (principal G T-edges f) ((η:ℂ)*Complex.I)
    (∑p,Qnorm Q (Y p) (f (k,true)))+∑p,Qnorm Q (f (p,false)) (f (k,true)) else 0 else 0
where Qnorm (Q:M (Tᶜ:Set (Fin N))) (u v:(Tᶜ:Set (Fin N))):ℝ:=‖Q u v‖^2

theorem actual (G:Graph N d) (hd:0<d) (hN:0<N) (T:Set (Fin N)) (η:ℝ) (hη:0<η) (mr m h:ℂ)
    (εr ε:ℝ) (hmr:mr≠0) (hεr:0≤εr)
    (root:∀u v:T,‖green (G.val.adjMatrix ℂ) ((η:ℂ)*Complex.I) u.val v.val-(if u=v then mr else 0)‖≤εr)
    (smallRoot:(Fintype.card T:ℝ)*(‖mr⁻¹‖*εr)≤1/2)
    (hh:‖h‖≤1) (ht:h*(1+m*h)=m) (hε:0≤ε) (small:8*(Fintype.card (I n):ℝ)*ε≤1)
    (Y:Fin n→(Tᶜ:Set (Fin N))) (B:sample G n→Prop) (k:Fin n)
    (he:∀e,kept G T e→B e→∀a b,‖masked G T η e a b-K₀ m h a b‖≤ε):
    (𝔼 e:sample G n,score G T η Y B k e)≤
      (∑p:Fin n,9*(Fintype.card (I n):ℝ)^2*((green (principal G T) ((η:ℂ)*Complex.I) (Y p) (Y p)).im/η/(N:ℝ)))+
       (2*(𝔼 u:OrientedEdge G,Vu.DefectActualPuncturedOwnLaw.cutScore G T η (Vu.DefectActualRemoteCutMean.projection G T B k) u)+
       (n:ℝ)*162*(Fintype.card (I n):ℝ)^12*scale G T η mr εr):=by
  let z:=(η:ℂ)*Complex.I
  have hz:z.im=η:=by simp [z,Complex.mul_im]
  have legs(p:Fin n): (𝔼 e:sample G n,Vu.DefectActualWholeCutLeg.score G T z (Y p) B (k,true) e)≤
      9*(Fintype.card (I n):ℝ)^2*((green (principal G T) z (Y p) (Y p)).im/η/(N:ℝ)):=by
    have hv:=Vu.DefectActualWholeCutLeg.actual G hd hN T z m h (hz.symm ▸ hη) (Y p) ε hh ht hε small B
      (fun e hk hb a b=>by have hu:=he e hk hb a b;rw [←kept_box G T η e hk,box_entry] at hu;exact hu) (k,true)
    rwa [hz] at hv
  have part(e:sample G n):score G T η Y B k e=
    (∑p,Vu.DefectActualWholeCutLeg.score G T z (Y p) B (k,true) e)+Vu.DefectActualRemoteCutMean.score G T η B k e:=by
    by_cases hk:kept G T e
    · by_cases hB:B e
      · simp only [score,score.Qnorm,Vu.DefectActualWholeCutLeg.score,Vu.DefectActualRemoteCutMean.score,dif_pos hk,if_pos hB]
        congr 1
        apply Finset.sum_congr rfl;intro p _
        rw [cut_symmetric G T (keptSite G T e hk) z (Y p) _]
      · simp [score,Vu.DefectActualWholeCutLeg.score,Vu.DefectActualRemoteCutMean.score,hk,hB]
    · simp [score,Vu.DefectActualWholeCutLeg.score,Vu.DefectActualRemoteCutMean.score,hk]
  simp only [part,Finset.expect_add_distrib,Finset.expect_sum_comm]
  exact add_le_add (Finset.sum_le_sum (fun p _=>legs p))
    (Vu.DefectActualRemoteCutMean.actual G hd hN T η hη mr m h εr ε hmr hεr root smallRoot hh ht hε small B k he)
#print axioms edges_symmetric
#print axioms cut_symmetric
#print axioms actual
end Vu.DefectActualRightColumn
