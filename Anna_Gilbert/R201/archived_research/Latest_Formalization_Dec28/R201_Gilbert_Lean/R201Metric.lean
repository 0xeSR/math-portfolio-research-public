import R201Witness
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R201Metric
open R201BFS R201Witness
variable {V : Type}

def Connected (E : V → V → Prop) : Prop := ∀ x y, ∃ r, reach E x r y

theorem exists_distance_shell (E : V → V → Prop) (conn : Connected E) (x y : V) :
    ∃ k, shell E (fun z=>z=x) k y := by
  obtain ⟨r,hr⟩ := conn x y
  obtain ⟨k,hk,hs⟩ := first_shell E (fun z=>z=x) r y hr
  exact ⟨k,hs⟩

noncomputable def distance (E : V → V → Prop) (conn : Connected E) (x y : V) : Nat :=
  Classical.choose (exists_distance_shell E conn x y)

theorem distance_shell (E : V → V → Prop) (conn : Connected E) (x y : V) :
    shell E (fun z=>z=x) (distance E conn x y) y :=
  Classical.choose_spec (exists_distance_shell E conn x y)

theorem reach_iff_distance (E : V → V → Prop) (conn : Connected E) (x y : V) (r : Nat) :
    reach E x r y ↔ distance E conn x y ≤ r := by
  have hs := distance_shell E conn x y
  constructor
  · intro hr
    obtain ⟨k,hk,hs'⟩ := first_shell E (fun z=>z=x) r y hr
    have he := shell_unique E (fun z=>z=x) (distance E conn x y) k y hs hs'
    omega
  · intro h
    exact ball_mono E (fun z=>z=x) (distance E conn x y) r h y
      (shell_in_ball E (fun z=>z=x) _ y hs)

theorem distance_refl (E : V → V → Prop) (conn : Connected E) (x : V) :
    distance E conn x x = 0 := by
  have h := (reach_iff_distance E conn x x 0).mp (reach_refl E x)
  omega

theorem distance_eq_zero_iff (E : V → V → Prop) (conn : Connected E) (x y : V) :
    distance E conn x y = 0 ↔ x=y := by
  constructor
  · intro h
    have hr := (reach_iff_distance E conn x y 0).mpr (by omega)
    exact Eq.symm hr
  · intro h
    subst y
    exact distance_refl E conn x

theorem distance_symm (E : V → V → Prop) (conn : Connected E)
    (symm : ∀ u v, E u v → E v u) (x y : V) :
    distance E conn x y = distance E conn y x := by
  have hxy := (reach_iff_distance E conn x y (distance E conn x y)).mpr (Nat.le_refl _)
  have hyx := (reach_iff_distance E conn y x (distance E conn y x)).mpr (Nat.le_refl _)
  have h1 := (reach_iff_distance E conn y x _).mp (reach_symm E symm x y _ hxy)
  have h2 := (reach_iff_distance E conn x y _).mp (reach_symm E symm y x _ hyx)
  omega

theorem distance_triangle (E : V → V → Prop) (conn : Connected E) (x y z : V) :
    distance E conn x z ≤ distance E conn x y + distance E conn y z := by
  have hxy := (reach_iff_distance E conn x y _).mpr (Nat.le_refl _)
  have hyz := (reach_iff_distance E conn y z _).mpr (Nat.le_refl _)
  exact (reach_iff_distance E conn x z _).mp (reach_comp E x y z _ _ hxy hyz)

theorem distance_edge (E : V → V → Prop) (conn : Connected E) (x y : V) (h : E x y) :
    distance E conn x y ≤ 1 := (reach_iff_distance E conn x y 1).mp (reach_edge E x y h)

theorem distance_meeting (E : V → V → Prop) (conn : Connected E)
    (symm : ∀ u v, E u v → E v u) (x y u v : V) (r s : Nat)
    (hu : reach E x r u) (hv : reach E y s v) (he : E u v) :
    distance E conn x y ≤ r+s+1 :=
  (reach_iff_distance E conn x y _).mp (meeting_path_bound E symm x y u v r s hu hv he)

theorem reach_walk (E : V → V → Prop) (x y : V) (r : Nat) (hr : reach E x r y) :
    ∃ P : Nat → V, P 0=x ∧ P r=y ∧ ∀ k, k<r → P k=P (k+1) ∨ E (P k) (P (k+1)) := by
  induction r generalizing y with
  | zero =>
    have hy : y=x := hr
    subst y
    exact ⟨fun _=>x,rfl,rfl,by intro k hk; omega⟩
  | succ r ih =>
    rcases hr with hr | ⟨u,hu,he⟩
    · obtain ⟨P,h0,hr,hstep⟩ := ih y hr
      let Q : Nat → V := fun k => if k≤r then P k else y
      refine ⟨Q,?_,?_,?_⟩
      · simp [Q,h0]
      · simp [Q, show ¬r+1≤r by omega]
      · intro k hk
        by_cases hk' : k<r
        · have hk0 : k≤r := by omega
          have hk1 : k+1≤r := by omega
          simpa [Q,hk0,hk1] using hstep k hk'
        · have heq : k=r := by omega
          subst k
          exact Or.inl (by simp [Q,hr, show ¬r+1≤r by omega])
    · obtain ⟨P,h0,hr,hstep⟩ := ih u hu
      let Q : Nat → V := fun k => if k≤r then P k else y
      refine ⟨Q,?_,?_,?_⟩
      · simp [Q,h0]
      · simp [Q, show ¬r+1≤r by omega]
      · intro k hk
        by_cases hk' : k<r
        · have hk0 : k≤r := by omega
          have hk1 : k+1≤r := by omega
          simpa [Q,hk0,hk1] using hstep k hk'
        · have heq : k=r := by omega
          subst k
          exact Or.inr (by simpa [Q,hr, show ¬r+1≤r by omega] using he)

theorem shortest_walk (E : V → V → Prop) (conn : Connected E) (x y : V) :
    ∃ P : Nat → V, P 0=x ∧ P (distance E conn x y)=y ∧
      ∀ k, k<distance E conn x y → distance E conn (P k) (P (k+1))≤1 := by
  have hr := (reach_iff_distance E conn x y _).mpr (Nat.le_refl _)
  obtain ⟨P,h0,he,hstep⟩ := reach_walk E x y _ hr
  refine ⟨P,h0,he,?_⟩
  intro k hk
  rcases hstep k hk with h | h
  · rw [h,distance_refl]
    omega
  · exact distance_edge E conn _ _ h

#print axioms exists_distance_shell
#print axioms distance_shell
#print axioms reach_iff_distance
#print axioms distance_refl
#print axioms distance_eq_zero_iff
#print axioms distance_symm
#print axioms distance_triangle
#print axioms distance_edge
#print axioms distance_meeting
#print axioms reach_walk
#print axioms shortest_walk
end R201Metric

