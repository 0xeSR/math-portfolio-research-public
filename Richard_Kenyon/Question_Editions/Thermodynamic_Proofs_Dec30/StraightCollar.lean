import Std
namespace StraightCollar
/-- Abstract accounting for deletion of equal triples, with c marked central
    symbols and p exterior symbols. Each deletion can use at most one marked
    symbol; the geometric alternating-word invariant is a separate written lemma. -/
inductive ReducesToEmpty : Nat → Nat → Prop
  | empty : ReducesToEmpty 0 0
  | step {c p k : Nat} (hk : k ≤ 1) (hc : k ≤ c)
      (hp : 3-k ≤ p) (h : ReducesToEmpty (c-k) (p-(3-k))) :
      ReducesToEmpty c p

theorem necessary {c p : Nat} (h : ReducesToEmpty c p) : 2*c ≤ p := by
  induction h with
  | empty => decide
  | step hk hc hp h ih => omega

theorem noSublinearCollar {L H : Nat} (h : H < L) :
    ¬ ReducesToEmpty L (2*H) := by
  intro r
  have := necessary r
  omega
#print axioms noSublinearCollar
end StraightCollar
