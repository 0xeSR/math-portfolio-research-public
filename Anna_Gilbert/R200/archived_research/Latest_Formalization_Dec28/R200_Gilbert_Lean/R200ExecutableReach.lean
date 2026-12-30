import R200Principal
open GilbertDemand
namespace R200Executable
variable {N M P:Nat}(G:DAG N M P)

inductive Path (F:List (Fin M)):Fin N→Fin N→Nat→Prop where
  | nil (v:Fin N):Path F v v 0
  | cons (a:Fin M)(ha:a∉F){v:Fin N}{k:Nat}(p:Path F (G.dst a) v k):
      Path F (G.src a) v (k+1)

theorem Path.append {F:List (Fin M)}{u v w:Fin N}{k l:Nat}
    (p:Path G F u v k)(q:Path G F v w l):Path G F u w (k+l) := by
  induction p with
  | nil v=>simpa using q
  | @cons a ha v k p ih=>
    have h:=Path.cons a ha (ih q)
    rw [show k+1+l=k+l+1 by omega]
    exact h

theorem Path.toReach {F:List (Fin M)}{u v:Fin N}{k:Nat}(p:Path G F u v k):
    Reach G F u v := by
  induction p with
  | nil v=>exact .nil v
  | cons a ha p ih=>exact .cat (.step a ha) ih

theorem reach_to_path {F:List (Fin M)}{u v:Fin N}(p:Reach G F u v):
    ∃k,Path G F u v k := by
  induction p with
  | nil v=>exact ⟨0,.nil v⟩
  | step a ha=>exact ⟨1,.cons a ha (.nil _)⟩
  | cat p q hp hq=>
    obtain ⟨k,hk⟩:=hp
    obtain ⟨l,hl⟩:=hq
    exact ⟨k+l,Path.append G hk hl⟩

theorem path_length_rank {F:List (Fin M)}{u v:Fin N}{k:Nat}(p:Path G F u v k):
    u.val+k≤v.val := by
  induction p with
  | nil v=>omega
  | cons a ha p ih=>have hf:=G.forward a;omega

/-- Executable bounded-depth directed reachability using the literal finite
arc list. This is only a correctness proof, not a running-time claim. -/
def reachBool (F:List (Fin M))(v:Fin N):Nat→Fin N→Bool
  | 0,u=>decide (u=v)
  | k+1,u=>decide (u=v) ||
      (List.finRange M).any (fun a=>decide (G.src a=u ∧ a∉F) && reachBool F v k (G.dst a))

theorem reachBool_spec (F:List (Fin M))(v:Fin N)(k:Nat)(u:Fin N):
    reachBool G F v k u=true ↔ ∃l≤k,Path G F u v l := by
  induction k generalizing u with
  | zero=>
    constructor
    · intro h
      have he:u=v:=of_decide_eq_true h
      subst v
      exact ⟨0,Nat.le_refl _,.nil _⟩
    · rintro ⟨l,hl,hp⟩
      have he:l=0:=by omega
      subst l
      cases hp
      simp [reachBool]
  | succ k ih=>
    constructor
    · intro h
      simp only [reachBool,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
        Bool.and_eq_true] at h
      rcases h with he|⟨a,_,⟨hs,ha⟩,hr⟩
      · subst v;exact ⟨0,by omega,.nil _⟩
      · obtain ⟨l,hl,hp⟩:=(ih _).mp hr
        have hpath:=Path.cons a ha hp
        rw [hs] at hpath
        exact ⟨l+1,by omega,hpath⟩
    · rintro ⟨l,hl,hp⟩
      cases hp with
      | nil=>simp [reachBool]
      | @cons a ha v l hp=>
        have hr:reachBool G F v k (G.dst a)=true := (ih _).mpr ⟨l,by omega,hp⟩
        simp only [reachBool,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.and_eq_true]
        exact Or.inr ⟨a,List.mem_finRange _,⟨rfl,ha⟩,hr⟩

def reachDec (F:List (Fin M))(u v:Fin N):Bool:=reachBool G F v N u

theorem reachDec_correct (F:List (Fin M))(u v:Fin N):
    reachDec G F u v=true ↔ Reach G F u v := by
  unfold reachDec
  rw [reachBool_spec]
  constructor
  · rintro ⟨l,_,hp⟩;exact Path.toReach G hp
  · intro h
    obtain ⟨l,hp⟩:=reach_to_path G h
    have hb:=path_length_rank G hp
    exact ⟨l,by have:=v.isLt;omega,hp⟩

#print axioms reachDec_correct
end R200Executable
