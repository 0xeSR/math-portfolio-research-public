import RailCoordinates

namespace Gilbert.RailUpper
open Finset Gilbert.RailGraph Gilbert.RailGraph.V Gilbert.RailCoordinates
open scoped Classical

variable {n T : ℕ} {x : ℕ → ℕ} {f : ℕ → Bool}

lemma exact_length (pos : ∀ i < n+1, 1 ≤ x i) (h : ∀ b, part x f b (n+1) = T)
    (a b : V n) (e : Arc a b) :
    (s(a,b) ∉ univ.image (fun i : Idx n => s(pre i (f i),post i (f i))) →
      length T x f a b = val T x a b) ∧ val T x a b ≤ length T x f a b := by
  suffices length T x f a b = val T x a b ∨
      (s(a,b) ∈ univ.image (fun i : Idx n => s(pre i (f i),post i (f i))) ∧
      val T x a b ≤ length T x f a b) by
    rcases this with d|⟨d,k⟩
    · exact ⟨fun _ => d,d.ge⟩
    · exact ⟨fun m => (m d).elim,k⟩
  cases e with
  | short i b =>
    rw [(triangle i b (pos i i.isLt)).1]
    simp only [Gilbert.RailGraph.val,if_true,L]
    by_cases m : f i = b
    · right
      subst b
      exact ⟨mem_image_of_mem _ (mem_univ i),by simp⟩
    · left; simp [m]
  | left i b => exact Or.inl (triangle i b (pos i i.isLt)).2.1
  | right i b => exact Or.inl (triangle i b (pos i i.isLt)).2.2
  | long =>
    left
    simp only [length,point,Gilbert.RailGraph.val]
    apply along
    · ring
    · simp only [sub_self,abs_zero]; unfold W; positivity
  | entry b =>
    left
    simp only [length,point,Gilbert.RailGraph.val]
    apply along
    · simp [A,part]
    · cases b <;> simp [B,abs_le] <;> linarith
  | exit b =>
    left
    simp only [length,point,Gilbert.RailGraph.val,Fin.val_last]
    apply along
    · simp only [A,W,h,Nat.cast_add,Nat.cast_one]
      ring
    · cases b <;> cases k : f n <;> simp [C,k,abs_le] <;> (try constructor) <;> linarith [Nat.cast_nonneg (α:=ℝ) T]
  | first i =>
    left
    simp only [length,point,Gilbert.RailGraph.val]
    apply across
    · simp [B]; ring
    · exact (spread h i.isLt.le).trans (by linarith)
  | second i =>
    left
    simp only [length,point,Gilbert.RailGraph.val]
    apply across
    · cases k : f i <;> simp [C,k] <;> ring
    · rw [sub_sub_sub_cancel_right]
      exact spread h i.isLt
  | gap i j b k =>
    left
    have a : j ≠ i := by intro e; subst j; omega
    simp only [length,point,Gilbert.RailGraph.val,if_neg a,k]
    apply along
    · ring
    · cases b <;> cases l : f i <;> simp [C,B,l,abs_le] <;> constructor <;> linarith

theorem sufficiency (hT : 1 ≤ T) (hx : ∀ i < n+1, 1 ≤ x i)
    (io : Bool) (split : Split n T x) : Fits n T x io := by
  obtain ⟨f,h⟩ := split
  refine ⟨length T x f,univ.image (fun i : Idx n => s(pre i (f i),post i (f i))),
    metric (point T x f),card_image_le.trans (by simp),?_⟩
  intro a b e
  have k := exact_length hx h a b e
  exact ⟨k.1,fun _ => k.2,(pos hT x a b e).trans_le k.2⟩

end Gilbert.RailUpper
#print axioms Gilbert.RailUpper.sufficiency
