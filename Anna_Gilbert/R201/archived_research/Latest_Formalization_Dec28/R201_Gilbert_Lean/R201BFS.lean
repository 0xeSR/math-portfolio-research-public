import Std
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R201BFS
variable {V : Type}

def ball (E : V → V → Prop) (seed : V → Prop) : Nat → V → Prop
  | 0 => seed
  | r+1 => fun v => ball E seed r v ∨ ∃ u, ball E seed r u ∧ E u v

def shell (E : V → V → Prop) (seed : V → Prop) : Nat → V → Prop
  | 0 => ball E seed 0
  | r+1 => fun v => ball E seed (r+1) v ∧ ¬ ball E seed r v

theorem ball_step (E : V → V → Prop) (seed : V → Prop) (r : Nat) (v : V) :
    ball E seed r v → ball E seed (r+1) v := by intro h; exact Or.inl h

theorem ball_mono (E : V → V → Prop) (seed : V → Prop) (k r : Nat) (hkr : k≤r) (v : V) :
    ball E seed k v → ball E seed r v := by
  induction r with
  | zero =>
    have hk : k=0 := by omega
    subst k
    exact id
  | succ r ih =>
    intro h
    by_cases hk : k=r+1
    · simpa [hk] using h
    · exact ball_step E seed r v (ih (by omega) h)

theorem subgraph_ball (E F : V → V → Prop) (seed : V → Prop)
    (sub : ∀ u v, F u v → E u v) : ∀ r v, ball F seed r v → ball E seed r v := by
  intro r
  induction r with
  | zero => intro v h; exact h
  | succ r ih =>
    intro v h
    rcases h with h | ⟨u,hu,he⟩
    · exact Or.inl (ih v h)
    · exact Or.inr ⟨u,ih u hu,sub u v he⟩

theorem balls_preserved_by_agreement (E F : V → V → Prop) (seed : V → Prop) (R : Nat)
    (agree : ∀ u, ball E seed R u → ∀ v, E u v ↔ F u v) :
    ∀ k, k≤R+1 → ∀ v, ball E seed k v ↔ ball F seed k v := by
  intro k
  induction k with
  | zero => intro _ v; rfl
  | succ k ih =>
    intro hk v
    have hle : k≤R := by omega
    have hprev : ∀ u, ball E seed k u ↔ ball F seed k u := ih (by omega)
    constructor
    · intro h
      rcases h with h | ⟨u,hu,he⟩
      · exact Or.inl ((hprev v).mp h)
      · have hR := ball_mono E seed k R hle u hu
        exact Or.inr ⟨u,(hprev u).mp hu,(agree u hR v).mp he⟩
    · intro h
      rcases h with h | ⟨u,hu,he⟩
      · exact Or.inl ((hprev v).mpr h)
      · have hu' := (hprev u).mpr hu
        have hR := ball_mono E seed k R hle u hu'
        exact Or.inr ⟨u,hu',(agree u hR v).mpr he⟩

theorem shell_in_ball (E : V → V → Prop) (seed : V → Prop) (r : Nat) (v : V) :
    shell E seed r v → ball E seed r v := by
  cases r with
  | zero => exact id
  | succ r => exact And.left

def FrontEligible (E : V → V → Prop) (seed : V → Prop) (r : Nat) (u v : V) : Prop :=
  (shell E seed r u ∧ ¬ ball E seed r v) ∨
  (shell E seed r v ∧ ¬ ball E seed r u)

theorem front_outside_earlier (E : V → V → Prop) (seed : V → Prop) (r : Nat) (u v : V)
    (h : FrontEligible E seed (r+1) u v) : ¬ ball E seed r u := by
  rcases h with h | h
  · exact h.1.2
  · intro hu
    exact h.2 (ball_step E seed r u hu)

theorem front_flip_invariance (E F : V → V → Prop) (seed : V → Prop) (r : Nat)
    (agree : ∀ u v, ¬ FrontEligible E seed r u v → (E u v ↔ F u v)) :
    (∀ k, k≤r → ∀ v, ball E seed k v ↔ ball F seed k v) ∧
    (∀ v, shell E seed r v ↔ shell F seed r v) ∧
    (∀ u v, FrontEligible E seed r u v ↔ FrontEligible F seed r u v) := by
  cases r with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · intro k hk v
      have h : k=0 := by omega
      subst k; rfl
    · intro v; rfl
    · intro u v; rfl
  | succ r =>
    have hb : ∀ k, k≤r+1 → ∀ v, ball E seed k v ↔ ball F seed k v := by
      apply balls_preserved_by_agreement E F seed r
      intro u hu v
      apply agree
      intro he
      exact front_outside_earlier E seed r u v he hu
    have hs : ∀ v, shell E seed (r+1) v ↔ shell F seed (r+1) v := by
      intro v
      change (ball E seed (r+1) v ∧ ¬ ball E seed r v) ↔ (ball F seed (r+1) v ∧ ¬ ball F seed r v)
      rw [hb (r+1) (by omega) v,hb r (by omega) v]
    refine ⟨hb,hs,?_⟩
    intro u v
    unfold FrontEligible
    rw [hs u,hs v,hb (r+1) (by omega) u,hb (r+1) (by omega) v]

def DisjointBalls (E : V → V → Prop) (a b : V → Prop) (r s : Nat) : Prop :=
  ∀ v, ball E a r v → ¬ ball E b s v

def MeetEligible (E : V → V → Prop) (a b : V → Prop) (r s : Nat) (u v : V) : Prop :=
  DisjointBalls E a b r s ∧
    ((shell E a r u ∧ shell E b s v) ∨ (shell E a r v ∧ shell E b s u))

theorem meet_outside_left_earlier (E : V → V → Prop) (a b : V → Prop) (r s : Nat) (u v : V)
    (h : MeetEligible E a b (r+1) s u v) : ¬ ball E a r u := by
  rcases h.2 with hh | hh
  · exact hh.1.2
  · intro hu
    exact h.1 u (ball_step E a r u hu) (shell_in_ball E b s u hh.2)

theorem meet_outside_right_earlier (E : V → V → Prop) (a b : V → Prop) (r s : Nat) (u v : V)
    (h : MeetEligible E a b r (s+1) u v) : ¬ ball E b s u := by
  rcases h.2 with hh | hh
  · intro hu
    exact h.1 u (shell_in_ball E a r u hh.1) (ball_step E b s u hu)
  · exact hh.2.2

theorem meet_left_balls (E F : V → V → Prop) (a b : V → Prop) (r s : Nat)
    (agree : ∀ u v, ¬ MeetEligible E a b r s u v → (E u v ↔ F u v)) :
    ∀ k, k≤r → ∀ v, ball E a k v ↔ ball F a k v := by
  cases r with
  | zero =>
    intro k hk v
    have h : k=0 := by omega
    subst k; rfl
  | succ r =>
    apply balls_preserved_by_agreement E F a r
    intro u hu v
    apply agree
    intro he
    exact meet_outside_left_earlier E a b r s u v he hu

theorem meet_right_balls (E F : V → V → Prop) (a b : V → Prop) (r s : Nat)
    (agree : ∀ u v, ¬ MeetEligible E a b r s u v → (E u v ↔ F u v)) :
    ∀ k, k≤s → ∀ v, ball E b k v ↔ ball F b k v := by
  cases s with
  | zero =>
    intro k hk v
    have h : k=0 := by omega
    subst k; rfl
  | succ s =>
    apply balls_preserved_by_agreement E F b s
    intro u hu v
    apply agree
    intro he
    exact meet_outside_right_earlier E a b r s u v he hu

theorem shell_transport (E F : V → V → Prop) (seed : V → Prop) (r : Nat)
    (hb : ∀ k, k≤r → ∀ v, ball E seed k v ↔ ball F seed k v) :
    ∀ v, shell E seed r v ↔ shell F seed r v := by
  intro v
  cases r with
  | zero => exact hb 0 (by omega) v
  | succ r =>
    change (ball E seed (r+1) v ∧ ¬ ball E seed r v) ↔ (ball F seed (r+1) v ∧ ¬ ball F seed r v)
    rw [hb (r+1) (by omega) v,hb r (by omega) v]

theorem meeting_flip_invariance (E F : V → V → Prop) (a b : V → Prop) (r s : Nat)
    (agree : ∀ u v, ¬ MeetEligible E a b r s u v → (E u v ↔ F u v)) :
    ∀ u v, MeetEligible E a b r s u v ↔ MeetEligible F a b r s u v := by
  have ha := meet_left_balls E F a b r s agree
  have hb := meet_right_balls E F a b r s agree
  have hsa := shell_transport E F a r ha
  have hsb := shell_transport E F b s hb
  have hdis : DisjointBalls E a b r s ↔ DisjointBalls F a b r s := by
    unfold DisjointBalls
    constructor
    · intro h x hx hy
      exact h x ((ha r (by omega) x).mpr hx) ((hb s (by omega) x).mpr hy)
    · intro h x hx hy
      exact h x ((ha r (by omega) x).mp hx) ((hb s (by omega) x).mp hy)
  intro u v
  unfold MeetEligible
  rw [hdis,hsa u,hsa v,hsb u,hsb v]

theorem new_vertex_parent (E : V → V → Prop) (seed : V → Prop) (r : Nat) (v : V)
    (h : ball E seed (r+1) v) (hn : ¬ball E seed r v) :
    ∃ u, ball E seed r u ∧ E u v := by
  rcases h with h | h
  · exact False.elim (hn h)
  · exact h

theorem retained_parents_preserve (E F : V → V → Prop) (seed : V → Prop) (R : Nat)
    (sub : ∀ u v, F u v → E u v)
    (retain : ∀ k, k<R → ∀ v, ball E seed (k+1) v → ¬ball E seed k v →
      ∃ u, ball E seed k u ∧ F u v) :
    ∀ k, k≤R → ∀ v, ball E seed k v ↔ ball F seed k v := by
  intro k
  induction k with
  | zero => intro _ v; rfl
  | succ k ih =>
    intro hk v
    constructor
    · intro hv
      by_cases hold : ball E seed k v
      · exact Or.inl ((ih (by omega) v).mp hold)
      · obtain ⟨u,hu,he⟩ := retain k (by omega) v hv hold
        exact Or.inr ⟨u,(ih (by omega) u).mp hu,he⟩
    · exact subgraph_ball E F seed sub (k+1) v

theorem front_absence (E : V → V → Prop) (seed : V → Prop) (r : Nat) (u v : V)
    (hu : ball E seed r u) (hv : ¬ball E seed (r+1) v) : ¬ E u v := by
  intro he
  exact hv (Or.inr ⟨u,hu,he⟩)

def reach (E : V → V → Prop) (x : V) (r : Nat) (y : V) : Prop :=
  ball E (fun z => z=x) r y

theorem reach_refl (E : V → V → Prop) (x : V) : reach E x 0 x := rfl

theorem reach_edge (E : V → V → Prop) (x y : V) (he : E x y) : reach E x 1 y :=
  Or.inr ⟨x,rfl,he⟩

theorem reach_comp (E : V → V → Prop) (x y z : V) (r s : Nat)
    (hxy : reach E x r y) (hyz : reach E y s z) : reach E x (r+s) z := by
  induction s generalizing z with
  | zero =>
    have hz : z=y := hyz
    subst z
    simpa using hxy
  | succ s ih =>
    rcases hyz with h | ⟨u,hu,he⟩
    · exact ball_step E (fun w=>w=x) (r+s) z (ih z h)
    · exact Or.inr ⟨u,ih u hu,he⟩

theorem reach_symm (E : V → V → Prop) (symm : ∀ u v, E u v → E v u)
    (x y : V) (r : Nat) (h : reach E x r y) : reach E y r x := by
  induction r generalizing y with
  | zero => have he : y=x := h; subst y; exact reach_refl E x
  | succ r ih =>
    rcases h with h | ⟨u,hu,he⟩
    · exact ball_step E (fun w=>w=y) r x (ih y h)
    · have h1 := reach_edge E y u (symm u y he)
      have h2 := ih u hu
      have hc := reach_comp E y u x 1 r h1 h2
      simpa [Nat.add_comm] using hc

theorem meeting_path_bound (E : V → V → Prop) (symm : ∀ u v, E u v → E v u)
    (x y u v : V) (r s : Nat) (hu : reach E x r u) (hv : reach E y s v) (he : E u v) :
    reach E x (r+s+1) y := by
  have h1 := reach_comp E x u v r 1 hu (reach_edge E u v he)
  have h2 := reach_comp E x v y (r+1) s h1 (reach_symm E symm y v s hv)
  simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h2

#print axioms ball_step
#print axioms ball_mono
#print axioms subgraph_ball
#print axioms balls_preserved_by_agreement
#print axioms shell_in_ball
#print axioms front_outside_earlier
#print axioms front_flip_invariance
#print axioms meet_outside_left_earlier
#print axioms meet_outside_right_earlier
#print axioms meet_left_balls
#print axioms meet_right_balls
#print axioms shell_transport
#print axioms meeting_flip_invariance
#print axioms new_vertex_parent
#print axioms retained_parents_preserve
#print axioms front_absence
#print axioms reach_refl
#print axioms reach_edge
#print axioms reach_comp
#print axioms reach_symm
#print axioms meeting_path_bound
end R201BFS

