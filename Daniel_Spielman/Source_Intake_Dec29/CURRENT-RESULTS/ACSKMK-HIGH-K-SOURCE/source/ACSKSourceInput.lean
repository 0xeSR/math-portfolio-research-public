import ACSKFullEndpoint
import ACSKLeafLift
namespace ACSKGraph
open ACSK Finset
noncomputable section
local instance (p:Prop) : Decidable p := Classical.propDecidable p

abbrev hub {N q k:ℕ} (hN:q+4*k<N) := V.h (P:=0) (⟨0,by omega⟩ : Fin N)
abbrev padInput {N q k:ℕ} (hN:q+4*k<N) (M:ℝ) (D:ℕ) :=
  leafGraph (P:=padding N q k) (origG hN M D) (hub hN) k ∅
abbrev padSupp {N q k:ℕ} (hN:q+4*k<N) (D:ℕ) :=
  leafSupport (P:=padding N q k) (rewSupport hN D) (hub hN)

theorem coreInputSpec {N q k P:ℕ} (hN:q+4*k<N) (M:ℝ) (hM:0<M) (D:ℕ) (hk:0<k) (x y:V N P) :
 (if (rewSupport hN D).Adj x y then 0<(origG hN M D).weight x y ∧ (origG hN M D).count x y=k
  else (origG hN M D).weight x y=0 ∧ (origG hN M D).count x y=0) := by
  split_ifs with hh
  · have hm : s(x,y) ∈ (rewSupport hN D).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hh
    rw [rew_edgeFinset] at hm
    obtain ⟨ee,he,hee⟩:=Finset.mem_image.mp hm
    obtain ⟨e,_,rfl⟩:=Finset.mem_image.mp he
    have hs:=rew_input_edge hN M D e x y hee
    exact ⟨hs.1 ▸ weight_pos N q k P M hM hk e,hs.2⟩
  · apply rew_input_nonedge
    intro e he;exact hh (rew_adj_edge hN D e x y he)

theorem padInputSpec {N q k:ℕ} (hN:q+4*k<N) (M:ℝ) (hM:0<M) (D:ℕ) (hk:0<k) (x y:V N 0⊕Fin (padding N q k)) :
 (if (padSupp hN D).Adj x y then 0<(padInput hN M D).weight x y ∧ (padInput hN M D).count x y=k
  else (padInput hN M D).weight x y=0 ∧ (padInput hN M D).count x y=0) := by
  cases x with
  | inl a => cases y with
    | inl b => simpa only [padSupp,leafSupport,padInput,leafGraph] using coreInputSpec hN M hM D hk a b
    | inr b => by_cases hh:a=hub hN <;> simp [padSupp,leafSupport,padInput,leafGraph,hh]
  | inr i => cases y with
    | inl b => by_cases hh:b=hub hN <;> simp [padSupp,leafSupport,padInput,leafGraph,hh]
    | inr b => simp [padSupp,leafSupport,padInput,leafGraph]

theorem padded_card {N q k:ℕ} (hN:q+4*k<N) (D:ℕ) (hlarge:4*k+q+2≤N) :
  (padSupp hN D).edgeFinset.card=N^2 := by
  calc
    _=N*(N-1)+N := by
      change (leafSupport (P:=padding N q k) (rewSupport hN D) (hub hN)).edgeFinset.card=_
      rw [leaf_edge_card,rew_edgeFinset,Finset.card_image_of_injective _ (rew_involutive D).injective,edges_card,padding]
      omega
    _=N^2 := by cases N <;> simp [pow_two,Nat.mul_succ]

theorem padded_connected {N q k:ℕ} (hN:q+4*k<N) (D:ℕ) (hk:0<k) (hD:1≤D) :
  (padSupp hN D).Connected := leafSupport_connected _ _ (rew_connected hN hk D hD)

theorem coreMinThree {N q k:ℕ} (hN:q+4*k<N) (M:ℝ) (hM:0<M) (hk:3≤k) (h2:2*q<k)
    (hbig:100*k<N) :
  (∀ x:V N 0,2<degree (origG (P:=0) hN M (N/4)) x) ∧
  (∀ y:V N 0, degree (origG (P:=0) hN M (N/4)) .u ≤ degree (origG (P:=0) hN M (N/4)) y) ∧
  ∀(z:List (ACSK.Group (V N 0) × List (V N 0))×ℝ),z∈starRecord k (uGS N q k 0 hN M) →
    (∀ y:V N 0, y≠.u → degree (rewPostU hN M (N/4) z.1) .v ≤ degree (rewPostU hN M (N/4) z.1) y) ∧
    ∀ (w:List (ACSK.Group (V N 0) × List (V N 0))×ℝ),w∈starRecord k (vGS hN M z.1) →
      ∀ y:V N 0, y≠.u → y≠.v → degree (postV hN M (N/4) z.1 w.1) (bridgeV hN) ≤ degree (postV hN M (N/4) z.1 w.1) y := by
  have dd (a b:ℕ) (h:a<b) : a≤2*b := by omega
  let D:=N/4
  have ha (y:V N 0) : ∀t,y≠.pad t := fun t=>Fin.elim0 t
  have hu (y:V N 0) : degree (origG (P:=0) hN M D) .u≤degree (origG (P:=0) hN M D) y := by
    by_contra! hy
    have he:=first_nonleaf_forced hN M hM D (by omega) h2 (by dsimp [D];omega)
      (by dsimp [D];omega) (by omega) y (ha y) (dd _ _ hy)
    rw [he] at hy;omega
  have hdU : degree (origG (P:=0) hN M D) .u=q+k+1 := by
    rw [degree_eq_of_row _ (initialGraph N q k 0 hN M) .u (by funext x;simp [origG,rewGraph,(rew_fix_u D x).1,(rew_fix_u D x).2]),origin_deg_eq hN M hM (by omega),degree_u]
  refine ⟨fun x=>lt_of_lt_of_le (by rw [hdU];omega) (hu x),hu,?_⟩
  intro z hz;constructor
  · intro y hye;by_contra! hy
    have he:=second_nonleaf_forced hN M hM D (by omega) (by dsimp [D];omega) (by dsimp [D];omega) (by omega) hz y hye (ha y) (dd _ _ hy)
    rw [he] at hy;omega
  · intro w hw y hyu hyv;by_contra! hy
    have he:=third_forced hN M hM D (by omega) (by dsimp [D];omega) hz hw y hyu hyv (ha y) (dd _ _ hy)
    rw [he] at hy;omega

#print axioms padInputSpec
#print axioms padded_card
#print axioms coreMinThree
end
end ACSKGraph
