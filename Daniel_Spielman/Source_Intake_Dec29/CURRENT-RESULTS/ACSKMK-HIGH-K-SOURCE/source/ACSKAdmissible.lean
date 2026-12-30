import ACSKSourceInput
import ACSKTracked
namespace ACSKGraph
open ACSK Finset
noncomputable section
variable {T:Type*} [Fintype T] [DecidableEq T]

def leafActive {P:ℕ} (S:Finset (Fin P)) : T⊕Fin P→Prop
  | .inl _ => True
  | .inr j => j∉S

lemma leafMin {P:ℕ} (G:Graph T) (h:T) (k:ℕ) (S:Finset (Fin P)) (i:Fin P) (hi:i∉S)
    (hm:∀ x:T,2<degree G x) (x:T⊕Fin P) (hx:leafActive S x) :
    degree (leafGraph G h k S) (.inr i)≤degree (leafGraph G h k S) x := by
  have hd (b:Fin P) (hb:b∉S) : degree (leafGraph G h k S) (.inr b)=1 := by
    unfold degree;rw [leaf_neigh _ _ _ _ _ hb];simp
  rw [hd i hi]
  cases x with
  | inl a =>
    exact (show 1≤degree G a by have := hm a;omega).trans (lifted_core_degree G h k S a)
  | inr b =>
    rw [hd b hx]

def LegalPrefix {N q k:ℕ} (hN:q+4*k<N) (M:ℝ) (D:ℕ) : Prop :=
  (∀ (S:Finset (Fin (padding N q k))) (i:Fin (padding N q k)),i∉S →
    ∀ x:V N 0 ⊕ Fin (padding N q k),leafActive S x →
     degree (leafGraph (origG hN M D) (hub hN) k S) (.inr i)≤degree (leafGraph (origG hN M D) (hub hN) k S) x) ∧
  (∀ y:V N 0,degree (origG (P:=0) hN M D) .u≤degree (origG hN M D) y) ∧
  ∀ (z:List (ACSK.Group (V N 0) × List (V N 0))×ℝ),z∈starRecord k (uGS N q k 0 hN M) →
    (∀ y:V N 0,y≠.u → degree (rewPostU hN M D z.1) .v≤degree (rewPostU hN M D z.1) y) ∧
    ∀ (w:List (ACSK.Group (V N 0) × List (V N 0))×ℝ),w∈starRecord k (vGS hN M z.1) →
      ∀ y:V N 0,y≠.u → y≠.v → degree (postV hN M D z.1 w.1) (bridgeV hN)≤degree (postV hN M D z.1 w.1) y

theorem legalPrefixProof {N q k:ℕ} (hN:q+4*k<N) (M:ℝ) (hM:0<M) (hk:3≤k) (h2:2*q<k) (hbig:100*k<N) :
    LegalPrefix hN M (N/4) := by
  obtain ⟨h0,hu,hvw⟩:=coreMinThree hN M hM hk h2 hbig
  exact ⟨fun S i hi x hx => leafMin _ _ _ S i hi h0 x hx,hu,hvw⟩

theorem admissible_next {T:Type*} [Fintype T] [DecidableEq T] (G:Graph T) (d:T) (S:Finset T)
    (n:ℕ) (hn:n+1<S.card) :
    minAt G S d∈S ∧ (∀b∈S,degree G (minAt G S d)≤degree G b) ∧
    n<(S.erase (minAt G S d)).card := by
  have he:=minAt_spec G S d (Finset.card_pos.mp (by omega))
  exact ⟨he.1,he.2,by rw [Finset.card_erase_of_mem he.1];omega⟩

#print axioms legalPrefixProof
#print axioms admissible_next
end
end ACSKGraph
