import R201BFS
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R201Witness
open R201BFS
variable {V : Type}

theorem first_shell (E : V → V → Prop) (seed : V → Prop) (R : Nat) (v : V)
    (h : ball E seed R v) : ∃ k, k≤R ∧ shell E seed k v := by
  induction R with
  | zero => exact ⟨0,by omega,h⟩
  | succ R ih =>
    by_cases hp : ball E seed R v
    · obtain ⟨k,hk,hs⟩ := ih hp
      exact ⟨k,by omega,hs⟩
    · exact ⟨R+1,by omega,⟨h,hp⟩⟩

theorem shell_unique (E : V → V → Prop) (seed : V → Prop) (k l : Nat) (v : V)
    (hk : shell E seed k v) (hl : shell E seed l v) : k=l := by
  by_cases h : k<l
  · cases l with
    | zero => omega
    | succ l =>
      have hb := ball_mono E seed k l (by omega) v (shell_in_ball E seed k v hk)
      exact False.elim (hl.2 hb)
  · by_cases h' : l<k
    · cases k with
      | zero => omega
      | succ k =>
        have hb := ball_mono E seed l k (by omega) v (shell_in_ball E seed l v hl)
        exact False.elim (hk.2 hb)
    · omega

theorem parent_exists (E : V → V → Prop) (seed : V → Prop) (R : Nat) (v : V)
    (hv : ball E seed R v) (hn : ¬seed v) :
    ∃ u, ∃ k, k<R ∧ shell E seed (k+1) v ∧ ball E seed k u ∧ E u v := by
  obtain ⟨k,hk,hs⟩ := first_shell E seed R v hv
  cases k with
  | zero => exact False.elim (hn hs)
  | succ k =>
    obtain ⟨u,hu,he⟩ := new_vertex_parent E seed k v hs.1 hs.2
    exact ⟨u,k,by omega,hs,hu,he⟩

noncomputable def parent (E : V → V → Prop) (seed : V → Prop) (R : Nat) (v : V) : V := by
  classical
  exact if h : ball E seed R v ∧ ¬seed v then Classical.choose (parent_exists E seed R v h.1 h.2) else v

theorem parent_spec (E : V → V → Prop) (seed : V → Prop) (R : Nat) (v : V)
    (hv : ball E seed R v) (hn : ¬seed v) :
    ∃ k, k<R ∧ shell E seed (k+1) v ∧ ball E seed k (parent E seed R v) ∧ E (parent E seed R v) v := by
  classical
  unfold parent
  rw [dif_pos ⟨hv,hn⟩]
  exact Classical.choose_spec (parent_exists E seed R v hv hn)

theorem retains_chosen_parents (E F : V → V → Prop) (seed : V → Prop) (R : Nat)
    (sub : ∀ u v, F u v → E u v)
    (retain : ∀ v, ball E seed R v → ¬seed v → F (parent E seed R v) v) :
    ∀ k, k≤R → ∀ v, ball E seed k v ↔ ball F seed k v := by
  apply retained_parents_preserve E F seed R sub
  intro k hk v hv hn
  have hvR := ball_mono E seed (k+1) R (by omega) v hv
  have hseed : ¬seed v := by
    intro hs
    exact hn (ball_mono E seed 0 k (by omega) v hs)
  obtain ⟨l,hlR,hls,hu,he⟩ := parent_spec E seed R v hvR hseed
  have hs : shell E seed (k+1) v := ⟨hv,hn⟩
  have heq := shell_unique E seed (l+1) (k+1) v hls hs
  have heq' : l=k := by omega
  exact ⟨parent E seed R v,by simpa [heq'] using hu,retain v hvR hseed⟩

noncomputable def ballList (n : Nat) (E : Fin n → Fin n → Prop) (seed : Fin n → Prop) (R : Nat) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun v => decide (ball E seed R v))

noncomputable def newList (n : Nat) (E : Fin n → Fin n → Prop) (seed : Fin n → Prop) (R : Nat) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun v => decide (ball E seed R v ∧ ¬seed v))

noncomputable def witnessEdges (n : Nat) (E : Fin n → Fin n → Prop) (seed : Fin n → Prop) (R : Nat) : List (Fin n × Fin n) :=
  (newList n E seed R).map (fun v => (parent E seed R v,v))

theorem new_mem (n : Nat) (E : Fin n → Fin n → Prop) (seed : Fin n → Prop) (R : Nat) (v : Fin n) :
    v ∈ newList n E seed R ↔ ball E seed R v ∧ ¬seed v := by
  classical
  simp [newList,List.mem_finRange]

theorem ball_mem (n : Nat) (E : Fin n → Fin n → Prop) (seed : Fin n → Prop) (R : Nat) (v : Fin n) :
    v ∈ ballList n E seed R ↔ ball E seed R v := by
  classical
  simp [ballList,List.mem_finRange]

theorem witness_count_le_ball (n : Nat) (E : Fin n → Fin n → Prop) (seed : Fin n → Prop) (R : Nat) :
    (witnessEdges n E seed R).length ≤ (ballList n E seed R).length := by
  classical
  unfold witnessEdges
  rw [List.length_map]
  apply List.Nodup.length_le_of_subset
  · unfold newList
    exact List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  · intro v hv
    exact (ball_mem n E seed R v).mpr ((new_mem n E seed R v).mp hv).1

theorem every_witness_edge_present (n : Nat) (E : Fin n → Fin n → Prop) (seed : Fin n → Prop) (R : Nat) :
    ∀ uv ∈ witnessEdges n E seed R, E uv.1 uv.2 := by
  intro uv hm
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
  have hn := (new_mem n E seed R v).mp hv
  obtain ⟨k,hk,hs,hu,hedge⟩ := parent_spec E seed R v hn.1 hn.2
  rw [←he]
  exact hedge

theorem witness_retention_preserves_all_layers (n : Nat) (E F : Fin n → Fin n → Prop)
    (seed : Fin n → Prop) (R : Nat) (sub : ∀ u v, F u v → E u v)
    (retained : ∀ uv ∈ witnessEdges n E seed R, F uv.1 uv.2) :
    ∀ k, k≤R → ∀ v, ball E seed k v ↔ ball F seed k v := by
  apply retains_chosen_parents E F seed R sub
  intro v hv hn
  apply retained (parent E seed R v,v)
  exact List.mem_map.mpr ⟨v,(new_mem n E seed R v).mpr ⟨hv,hn⟩,rfl⟩

#print axioms first_shell
#print axioms shell_unique
#print axioms parent_exists
#print axioms parent_spec
#print axioms retains_chosen_parents
#print axioms new_mem
#print axioms ball_mem
#print axioms witness_count_le_ball
#print axioms every_witness_edge_present
#print axioms witness_retention_preserves_all_layers
end R201Witness

