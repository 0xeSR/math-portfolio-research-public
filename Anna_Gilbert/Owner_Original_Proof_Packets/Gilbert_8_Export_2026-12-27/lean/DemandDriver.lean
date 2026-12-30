import Disconnected
import DemandCost
import SupportWalk
/-! A uniform reduction for algorithms on integer matrices. The oracle
receives only the labelled matrix, with zero for absent edges. -/
namespace Gilbert.DemandDriver
open Gilbert.DemandGraph Gilbert.DemandMatrix Gilbert.DemandCost Gilbert.MulticutTransfer
open Gilbert.Cut Gilbert.MetricBridge Finset SimpleGraph Real

abbrev Oracle := ∀ V : Type, Finset (V × V × ℤ) → Finset (Sym2 V) × ℕ

def Supports {X : Type} (H : SimpleGraph X) (w : Sym2 X → ℤ)
    (io : Bool) (S : Finset (Sym2 X)) : Prop :=
  ↑S ⊆ H.edgeSet ∧ SupportWalk.On H (fun e => (w e:ℝ)) S io

def Represents {X : Type} (M : Finset (X × X × ℤ)) (G : SimpleGraph X)
    (w : Sym2 X → ℤ) (B : ℕ) : Prop :=
  ∀ x y, ∃ v, (∀ t, (x,y,t) ∈ M ↔ v=t) ∧ (0 < v ↔ G.Adj x y) ∧
      (G.Adj x y → v = w s(x,y)) ∧ 0 ≤ v ∧ v ≤ (B:ℤ)

def Specification (ask : Oracle) (io : Bool) (C : ℝ) (q b d : ℕ) :=
  ∀ (X : Type) [Fintype X] (M : Finset (X × X × ℤ)) (G : SimpleGraph X)
    (w : Sym2 X → ℤ) (B : ℕ), Represents M G w B →
    (∀ x y, G.Adj x y → ∀ p : G.Walk x y, Q5.wt w p < w s(x,y) →
      w s(x,y) - Q5.wt w p = 1) →
    Supports G w io (ask X M).1 ∧
    (∀ T, Supports G w io T → ((ask X M).1.card:ℝ) ≤ C*(log (Fintype.card X))^q*T.card) ∧
    (ask X M).2 ≤ b*(Fintype.card X+B+1)^d

variable (D : Data) [DecidableRel D.base.Adj]

omit [DecidableRel D.base.Adj] in
lemma equivalence (io : Bool) (S : Finset (Sym2 (W D))) :
    Supports (graph D) (weight D) io S ↔ Feasible D io S := by
  constructor
  · rintro ⟨sub,l,p,c,h,i⟩
    let r := fun e => max 0 (l e)
    have eq : ∀ e ∈ (graph D).edgeSet, r e = l e :=
      fun e a => max_eq_right (p e a).le
    have cr : Consistent (graph D) r := by
      intro a b g z
      rw [eq _ g,Disconnected.same_walk l r eq z]
      exact c _ _ g z
    have fixed : ∀ e ∈ (graph D).edgeSet, e ∉ S → r e = money D e :=
      fun e a t => (eq _ a).trans (h e a t)
    unfold Feasible
    split
    · exact ⟨sub,r,fun _ => le_max_left _ _,fun e a =>
        (i (by assumption) e a).trans (eq _ a).ge,fixed,cr⟩
    · exact ⟨sub,r,fun _ => le_max_left _ _,fixed,cr⟩
  · intro u
    have both : ↑S ⊆ (graph D).edgeSet ∧ ∃ l : Sym2 (W D) → ℝ, (∀ e, 0 ≤ l e) ∧
        Consistent (graph D) l ∧ (∀ e ∈ (graph D).edgeSet, e ∉ S → l e = money D e) ∧
        (io = true → ∀ e ∈ (graph D).edgeSet, money D e ≤ l e) := by
      unfold Feasible at u
      split at u
      · obtain ⟨a,l,p,i,h,c⟩ := u; exact ⟨a,l,p,c,h,fun _ => i⟩
      · obtain ⟨a,l,p,h,c⟩ := u; exact ⟨a,l,p,c,h,fun k => (by contradiction)⟩
    obtain ⟨a,l,p,c,h,i⟩ := both
    obtain ⟨g,pm,r⟩ := extension _ _ p c
    refine ⟨a,fun e => max 1 (l e),fun _ _ => one_pos.trans_le (le_max_left _ _),
      restrict_pm _ _ _ (floor_metric univ g pm).1 ?_,?_,?_⟩
    · intro x y z; rw [floorOne,if_neg z.ne,r _ _ z]
    · intro e z ne
      change max 1 (l e) = money D e
      rw [h _ z ne]
      apply max_eq_right
      induction e using Sym2.ind with
      | _ x y =>
        unfold money
        exact_mod_cast positive D x y z
    · exact fun t e z => (i t e z).trans (le_max_right _ _)

def run (ask : Oracle) : Finset (Arc D) × ℕ :=
  let r := ask (W D) (matrix D)
  (extract D r.1, bill D r.1 + r.2)

def duration (b d n : ℕ) := costBound n + b*(n^5+(n+1)+1)^d

theorem transfer (hn : 2 ≤ D.n) (uniq : Function.Injective (fun i => (D.s i,D.t i)))
    {io : Bool} {ask : Oracle} {C : ℝ} {q b d : ℕ} (hc : 0 ≤ C)
    (ok : Specification ask io C q b d) :
    Multicut D (run D ask).1 ∧
    (∀ F, Multicut D F → ((run D ask).1.card:ℝ) ≤ C*5^q*(log D.n)^q*F.card) ∧
    (run D ask).2 ≤ duration b d D.n := by
  have rep : Represents (matrix D) (graph D) (weight D) (D.n+1) := by
    intro x y
    refine ⟨cell D x y,entry D x y,?_⟩
    simpa using value D x y
  obtain ⟨v,w,r⟩ := ok (W D) _ _ _ _ rep (fun _ _ _ p => unit_deficit D p)
  let S := (ask (W D) (matrix D)).1
  have f : Feasible D io S := (equivalence D io _).mp v
  obtain ⟨c,j⟩ := MulticutTransfer.transfer D hn uniq io S f C hc q
    (fun T h => w _ ((equivalence D io _).mpr h))
  have x : (run D ask).1 = DemandProjection.project D S := computed D f
  rw [x]
  refine ⟨c,j,Nat.add_le_add (price D hn uniq _) (r.trans ?_)⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.add_le_add_right (MulticutTransfer.size D hn uniq) _) _) _)

end Gilbert.DemandDriver
#print axioms Gilbert.DemandDriver.transfer
