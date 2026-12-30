import scripts.DefectActualExteriorCutCaps
import scripts.DefectActualInsertedEdgeMass
/-! The actual b/n matching reinserted after deleting b/a has a
uniformly stable diagonal model. This combines the cut remote block,
the pre-cut neighbor block, and both small physical cross legs. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualExteriorCutCaps Vu.DefectActualReinsertionWard
namespace Vu.DefectActualInsertionBlock
variable {V:Type*} [Fintype V] [DecidableEq V] {n:ℕ}
def matching (f:I n→V) (u:Fin n→V) (i:I n):V:=if i.2 then u i.1 else f (i.1,false)
def cap (n:ℕ) (δ D:ℝ):ℝ:=D+(1+2*(Fintype.card (I n):ℝ))*δ+δ+(Fintype.card (I n):ℝ)*(1+2*(Fintype.card (I n):ℝ))*δ^2
theorem true_block (H:M V) (hH:H.IsHermitian) (z:ℂ) (hz:0<z.im) (f:I n→V) (u:Fin n→V)
    (h:ℂ) (δ D:ℝ) (hδ:0≤δ) (hD:0≤D) (hb:∀s t,‖green (H-edges f) z (f s) (f t)‖≤2)
    (ho:∀i k,‖green (H-edges f) z (f i) (f k)-(if i=k then h else 0)‖≤D)
    (hn:∀p q,‖green H z (u p) (u q)-(if p=q then h else 0)‖≤δ)
    (hnf:∀p k,‖green H z (u p) (f k)‖≤δ) (hfn:∀k p,‖green H z (f k) (u p)‖≤δ):
    (∀i k,‖green (H-edges f) z (matching f u i) (matching f u k)-(if i=k then h else 0)‖≤cap n δ D) ∧
      (∀i k,‖green (H-edges f) z (f (i,true)) (matching f u k)‖≤cap n δ D):=by
  let c:ℝ:=Fintype.card (I n)
  have hc:0≤c:=Nat.cast_nonneg _
  have hm:0≤(1+2*c)*δ:=by positivity
  have ht:0≤c*(1+2*c)*δ^2:=by positivity
  have b1:D≤cap n δ D:=by unfold cap;change _≤D+(1+2*c)*δ+δ+c*(1+2*c)*δ^2;linarith only [hm,ht,hδ]
  have b2:(1+2*c)*δ≤cap n δ D:=by unfold cap;change _≤D+(1+2*c)*δ+δ+c*(1+2*c)*δ^2;linarith only [hD,ht,hδ]
  have b3:δ+c*(1+2*c)*δ^2≤cap n δ D:=by unfold cap;change _≤D+(1+2*c)*δ+δ+c*(1+2*c)*δ^2;linarith only [hD,hm]
  have hcut(p q:Fin n) (k:I n):=cuts H hH z hz f (u p) (u q) k δ hδ hb (hnf p) (fun s=>hfn s q)
  constructor
  · rintro ⟨i,b⟩ ⟨k,t⟩;cases b <;> cases t
    · exact (ho (i,false) (k,false)).trans b1
    · simp only [matching,Bool.false_eq_true,if_false,if_true,Prod.mk.injEq,and_false,reduceCtorEq,sub_zero]
      exact (hcut k k (i,false)).2.1.trans b2
    · simp only [matching,Bool.false_eq_true,if_false,if_true,Prod.mk.injEq,and_false,reduceCtorEq,sub_zero]
      exact (hcut i i (k,false)).1.trans b2
    · simp only [matching,if_true,Prod.mk.injEq,and_true]
      have hp:=dist_triangle (green (H-edges f) z (u i) (u k)) (green H z (u i) (u k)) (if i=k then h else 0)
      simp only [dist_eq_norm] at hp
      exact (hp.trans (add_le_add (hcut i k (i,false)).2.2 (hn i k))).trans ((add_comm _ _).le.trans b3)
  · intro i k;rcases k with ⟨s,b⟩;cases b
    · simpa only [matching,Bool.false_eq_true,if_false,Prod.mk.injEq,and_false,reduceCtorEq,sub_zero] using (ho (i,true) (s,false)).trans b1
    · exact (hcut s s (i,true)).2.1.trans b2
#print axioms true_block
end Vu.DefectActualInsertionBlock
