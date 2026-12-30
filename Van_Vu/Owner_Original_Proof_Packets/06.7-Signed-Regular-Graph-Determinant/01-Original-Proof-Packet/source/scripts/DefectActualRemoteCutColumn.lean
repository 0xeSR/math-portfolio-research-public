import scripts.DefectActualFixedRemoteRows
import scripts.DefectActualPuncturedCrossMoment
/-! Energy of the physical b-column after simultaneously deleting all remote
bonds. Only the genuine one-bond mate entry fails to receive an immediate
off-block Ward gain. The bound is deterministic before averaging. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualVariableBlockJet Vu.DefectActualVariableRemoteBlocks Vu.DefectActualRemoteJetEnergy
namespace Vu.DefectActualRemoteCutColumn
variable {n:ℕ} {V:Type*} [Fintype V] [DecidableEq V]
local notation "J₀" => Vu.DefectActualPairedEntryCap.J

theorem difference_energy (D K D₀ K₁:M (I n)) (hD:D=K+K*J₀*D) (h₀:D₀=K₁+K₁*J₀*D₀)
    (hbound:∀a b,‖D a b‖≤2) (hbase:∀a b,‖D₀ a b‖≤2) (i j:I n):
    ‖(D-D₀) i j‖^2≤81*(Fintype.card (I n):ℝ)^10*(∑a,∑b,‖(K-K₁) a b‖^2):=by
  let c:ℝ:=Fintype.card (I n)
  have hL:mass (L D₀ J₀)≤c^2*3:=(mass_bounds D₀ hbase).1
  have hR:mass (R D J₀)≤c^2*3:=(mass_bounds D hbound).2
  let E:=K-K₁
  have hb:‖(D-D₀) i j‖≤(9*c^4)*mass E:=by
    rw [difference D K D₀ K₁ J₀ hD h₀]
    refine (Vu.DefectActualFixedRemoteRows.triple_entry _ _ _ i j).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hL (mass_nonneg E)) hR (mass_nonneg _)
      (mul_nonneg (by positivity) (mass_nonneg E))).trans_eq (by ring)
  have hh:=pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (mass_square E) (sq_nonneg (9*c^4))).trans_eq (by dsimp [c,E];ring))

theorem physical (H:M V) (hH:H.IsHermitian) (z:ℂ) (hz:0<z.im) (f:I n→V)
    (m h:ℂ) (ε:ℝ) (hh:‖h‖≤1) (ht:h*(1+m*h)=m) (hε:0≤ε)
    (hs:8*(Fintype.card (I n):ℝ)*ε≤1)
    (he:∀a b,‖green H z (f a) (f b)-K₀ m h a b‖≤ε) (k:Fin n):
    let K:=box f (green H z)
    (∑p:Fin n,‖green (H-edges f) z (f (p,false)) (f (k,true))‖^2)≤
       2*‖oneCut H z f k false true‖^2+
       (n:ℝ)*162*(Fintype.card (I n):ℝ)^10*(∑a,∑b,‖(K-cutBase K) a b‖^2):=by
  intro K
  let D:=box f (green (H-edges f) z)
  let D₀:=diag (oneCut H z f)
  let E:=K-cutBase K
  let c:ℝ:=Fintype.card (I n)
  let W:=∑a,∑b,‖E a b‖^2
  have hD:=actual_equation H hH z hz f
  have h₀:=block_equation H hH z hz f
  have he':∀a b,‖K a b-K₀ m h a b‖≤ε:=by simpa only [K,box_entry] using he
  have h1:=cap_of_stability D K m h ε hh ht hε hs hD he'
  have h2:=cap_of_stability D₀ (cutBase K) m h ε hh ht hε hs h₀ (fun a b=>(split_old K m h ε he' a b).1)
  have per(p:Fin n):‖D (p,false) (k,true)‖^2≤2*‖D₀ (p,false) (k,true)‖^2+2*(81*c^10*W):=by
    have hx:=Vu.DefectActualPuncturedCrossMoment.square_add (D₀ (p,false) (k,true)) (D (p,false) (k,true))
    rw [norm_sub_rev] at hx
    exact hx.trans (add_le_add_left (mul_le_mul_of_nonneg_left (difference_energy D K D₀ (cutBase K) hD h₀ h1 h2 (p,false) (k,true)) (by norm_num : (0:ℝ)≤2)) _)
  have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>per i)
  have hbase:(∑p:Fin n,2*‖D₀ (p,false) (k,true)‖^2)=2*‖oneCut H z f k false true‖^2:=by
    rw [Finset.sum_eq_single k]
    · simp [D₀,Vu.DefectActualVariableRemoteBlocks.diag]
    · intro i _ hi; simp [D₀,Vu.DefectActualVariableRemoteBlocks.diag,hi]
    · simp
  rw [Finset.sum_add_distrib,hbase,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  simpa only [D,box_entry] using hsum.trans_eq (show 2*‖oneCut H z f k false true‖^2+(n:ℝ)*(2*(81*c^10*W))=_ by dsimp only [c,W,E];ring)
#print axioms difference_energy
#print axioms physical
end Vu.DefectActualRemoteCutColumn
