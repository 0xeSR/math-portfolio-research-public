import R201Witness
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R201Plateau
open R201BFS R201Witness
variable {V : Type}

theorem plateau_persists (E : V → V → Prop) (seed : V → Prop) (r : Nat)
    (h : ∀ v, ball E seed (r+1) v → ball E seed r v) :
    ∀ k v, ball E seed (r+k) v ↔ ball E seed r v := by
  intro k
  induction k with
  | zero => intro v; rfl
  | succ k ih =>
    intro v
    constructor
    · intro hv
      change ball E seed (r+k) v ∨ ∃ u, ball E seed (r+k) u ∧ E u v at hv
      rcases hv with hv | ⟨u,hu,he⟩
      · exact (ih v).mp hv
      · exact h v (Or.inr ⟨u,(ih u).mp hu,he⟩)
    · exact ball_mono E seed r (r+(k+1)) (by omega) v

theorem plateau_closed (E : V → V → Prop) (seed : V → Prop) (r : Nat)
    (h : ∀ v, ball E seed (r+1) v → ball E seed r v) :
    ∀ u v, ball E seed r u → E u v → ball E seed r v := by
  intro u v hu he
  exact h v (Or.inr ⟨u,hu,he⟩)

theorem ball_size_le_n (n : Nat) (E : Fin n → Fin n → Prop) (seed : Fin n → Prop) (r : Nat) :
    (ballList n E seed r).length ≤ n := by
  unfold ballList
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem ball_size_strict (n : Nat) (E : Fin n → Fin n → Prop) (seed : Fin n → Prop) (r : Nat)
    (v : Fin n) (hv : ball E seed (r+1) v) (hn : ¬ball E seed r v) :
    (ballList n E seed r).length < (ballList n E seed (r+1)).length := by
  have hnod : (v :: ballList n E seed r).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro h; exact hn ((ball_mem n E seed r v).mp h)
    · unfold ballList
      exact List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have hsub : ∀ x, x ∈ v :: ballList n E seed r → x ∈ ballList n E seed (r+1) := by
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · subst x; exact (ball_mem n E seed (r+1) v).mpr hv
    · exact (ball_mem n E seed (r+1) x).mpr (ball_step E seed r x ((ball_mem n E seed r x).mp h))
  have h := List.Nodup.length_le_of_subset hnod hsub
  simp at h
  omega

theorem strict_growth_until_later_new (n : Nat) (E : Fin n → Fin n → Prop)
    (seed : Fin n → Prop) (r : Nat)
    (h : ∃ v, ball E seed (r+1) v ∧ ¬ball E seed r v) :
    ∀ k, k≤r → ∃ v, ball E seed (k+1) v ∧ ¬ball E seed k v := by
  intro k hk
  classical
  by_cases hnew : ∃ v, ball E seed (k+1) v ∧ ¬ball E seed k v
  · exact hnew
  exfalso
  obtain ⟨v,hv,hnot⟩ := h
  have he : ∀ u, ball E seed (k+1) u → ball E seed k u := by
    intro u hu
    by_cases hb : ball E seed k u
    · exact hb
    · exact False.elim (hnew ⟨u,hu,hb⟩)
  have eq : k+(r+1-k)=r+1 := by omega
  rw [←eq] at hv
  have hkv := (plateau_persists E seed k he (r+1-k) v).mp hv
  exact hnot (ball_mono E seed k r hk v hkv)

theorem growth_size_lower (n : Nat) (E : Fin n → Fin n → Prop) (seed : Fin n → Prop)
    (r : Nat) (h : ∀ k, k<r → ∃ v, ball E seed (k+1) v ∧ ¬ball E seed k v) :
    (ballList n E seed 0).length + r ≤ (ballList n E seed r).length := by
  induction r with
  | zero => omega
  | succ r ih =>
    obtain ⟨v,hv,hn⟩ := h r (by omega)
    have hprev := ih (fun k hk => h k (by omega))
    have hg := ball_size_strict n E seed r v hv hn
    omega

theorem radius_n_stabilizes (n : Nat) (E : Fin n → Fin n → Prop) (seed : Fin n → Prop):
    ∀ v, ball E seed (n+1) v → ball E seed n v := by
  intro v hv
  classical
  by_cases hb : ball E seed n v
  · exact hb
  exfalso
  have h := strict_growth_until_later_new n E seed n ⟨v,hv,hb⟩
  have hg := growth_size_lower n E seed (n+1) (fun k hk => h k (by omega))
  have hl := ball_size_le_n n E seed (n+1)
  omega

theorem radius_n_is_component_union (n : Nat) (E : Fin n → Fin n → Prop) (seed : Fin n → Prop)
    (v : Fin n) :
    ball E seed n v ↔ ∃ r, ball E seed r v := by
  constructor
  · exact fun h => ⟨n,h⟩
  · intro ⟨r,hr⟩
    by_cases hle : r≤n
    · exact ball_mono E seed r n hle v hr
    · have eq : n+(r-n)=r := by omega
      rw [←eq] at hr
      exact (plateau_persists E seed n (radius_n_stabilizes n E seed) (r-n) v).mp hr

#print axioms plateau_persists
#print axioms plateau_closed
#print axioms ball_size_le_n
#print axioms ball_size_strict
#print axioms strict_growth_until_later_new
#print axioms growth_size_lower
#print axioms radius_n_stabilizes
#print axioms radius_n_is_component_union
end R201Plateau

