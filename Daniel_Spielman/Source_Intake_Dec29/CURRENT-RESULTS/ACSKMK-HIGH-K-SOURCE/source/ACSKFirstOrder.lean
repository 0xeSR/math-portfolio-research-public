import ACSKForce
namespace ACSKGraph
open ACSK Finset
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

lemma initial_neigh_iff {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM:0<M) (hk:0<k) (x y : V N P) :
    0<(initialGraph N q k P hN M).weight x y ↔ (supportGraph N q k P hN).Adj x y := by
  constructor
  · intro h
    by_cases he:∃e:E N q k P,endpoint N q k P hN e=s(x,y)
    · obtain ⟨e,he⟩:=he;exact adj_of_edge _ _ _ _ _ e x y he
    · have hh := pairWeight_nonedge N q k P hN M x y (by simpa using he)
      change 0<pairWeight N q k P hN M x y at h
      linarith
  · intro h
    have hm : s(x,y)∈(supportGraph N q k P hN).edgeSet := h
    rw [support_edges] at hm
    obtain ⟨e,_,he⟩:=Finset.mem_image.mp hm
    rw [(source_initial_graph_exact _ _ _ _ _ _ e x y he).1]
    exact weight_pos _ _ _ _ _ hM hk e

lemma origin_deg_eq {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM:0<M) (hk:0<k) (x : V N P) :
    degree (initialGraph N q k P hN M) x=incident N q k P hN x := by
  rw [←actual_degree,←SimpleGraph.card_neighborFinset_eq_degree]
  unfold degree
  apply congrArg Finset.card
  ext y
  simp only [List.mem_toFinset,neigh_mem,SimpleGraph.mem_neighborFinset]
  exact initial_neigh_iff hN M hM hk x y

lemma degree_eq_of_row {T : Type*} [Fintype T] [DecidableEq T] (A B : Graph T) (p:T) (h:A.weight p=B.weight p) :
    degree A p=degree B p := by simp [degree,neigh,h]

theorem first_nonleaf_forced {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM:0<M) (D:ℕ)
    (hk:0<k) (h2:2*q<k) (hD:D<N) (hl:2*(q+k+1)<D) (hl':2*(q+k+1)<N-2)
    (y : V N P) (hp : ∀t,y≠.pad t)
    (hy : degree (rewGraph D (initialGraph N q k P hN M)) y ≤
      2*degree (rewGraph D (initialGraph N q k P hN M)) .u) : y=.u := by
  let G := rewGraph D (initialGraph N q k P hN M)
  have hr : dominatesCore G G := fun _ _ _ _ _ _=>le_rfl
  have hdU : degree G .u=q+k+1 := by
    rw [degree_eq_of_row G (initialGraph N q k P hN M) .u (by funext x;simp [G,rewGraph,(rew_fix_u D x).1,(rew_fix_u D x).2]),origin_deg_eq hN M hM hk,degree_u]
  have hdV : degree G .v=3*k+2 := by
    rw [degree_eq_of_row G (initialGraph N q k P hN M) .v (by funext x;simp [G,rewGraph,(rew_fix_v D x).1,(rew_fix_v D x).2]),origin_deg_eq hN M hM hk,degree_v]
  change degree G y≤2*degree G .u at hy
  rw [hdU] at hy
  obtain ⟨hH,hJ⟩:=ordinary_high hN M hM D G hr
  cases y with
  | u => rfl
  | v => rw [hdV] at hy;omega
  | h i => have := hH i;omega
  | j i =>
    by_cases hi : i.val=0
    · have he : V.j (P:=P) i=bridgeV hN := congrArg V.j (Fin.ext hi)
      rw [he] at hy;have hh:=bridge_degree_lowbound hN M hM D hD G hr;omega
    · have := hJ i hi;omega
  | pad t => exact False.elim (hp t rfl)

theorem second_nonleaf_forced {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM:0<M) (D:ℕ)
    (hk:0<k) (hD:D<N) (hl:2*(q+4*k+2)<D) (hl':2*(q+4*k+2)<N-2)
    {z : List (ACSK.Group (V N P) × List (V N P)) × ℝ} (hz:z∈starRecord k (uGS N q k P hN M))
    (y : V N P) (hu:y≠.u) (hp : ∀t,y≠.pad t)
    (hy : degree (rewPostU hN M D z.1) y ≤2*degree (rewPostU hN M D z.1) .v) : y=.v := by
  let G := rewPostU hN M D z.1
  have hdV : degree G .v≤q+4*k+2 := by
    rw [degree_eq_of_row G (postU hN M z.1) .v (funext (fun x=>(rew_v_row hN M D z.1 x).1))]
    exact (Finset.card_le_card (v_neigh_subset hN M hz)).trans (vAllowed_card _)
  have hd := postU_dominates hN M D hk hz
  obtain ⟨hH,hJ⟩:=ordinary_high hN M hM D G hd
  change degree G y≤2*degree G .v at hy
  cases y with
  | u => contradiction
  | v => rfl
  | h i => have := hH i;omega
  | j i =>
    by_cases hi : i.val=0
    · have he : V.j (P:=P) i=bridgeV hN := congrArg V.j (Fin.ext hi)
      rw [he] at hy;have hh:=bridge_degree_lowbound hN M hM D hD G hd;omega
    · have := hJ i hi;omega
  | pad t => exact False.elim (hp t rfl)

#print axioms first_nonleaf_forced
#print axioms second_nonleaf_forced
end
end ACSKGraph
