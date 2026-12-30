import Std
namespace DualRail

def sR (L : List α) (f : α → Rat) := (L.map f).sum
@[simp] theorem sR_nil (f : α → Rat) : sR [] f=0 := rfl
@[simp] theorem sR_cons (x : α) (L : List α) (f : α → Rat) : sR (x::L) f=f x+sR L f := rfl

theorem sR_congr (L : List α) (f g : α → Rat) (h : ∀ x ∈ L,f x=g x) : sR L f=sR L g := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [sR_cons,sR_cons,h a List.mem_cons_self,ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem sR_zero (L : List α) : sR L (fun _ => 0)=0 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih,Rat.zero_add]

theorem sR_delta {α : Type u} [DecidableEq α] (L : List α) (hn : L.Nodup) (a : α) (f : α → Rat) :
    sR L (fun x => if x=a then f x else 0)=if a ∈ L then f a else 0 := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have hn' := List.nodup_cons.mp hn
    rw [sR_cons,ih hn'.2]
    by_cases he : b=a
    · subst b; simp [hn'.1,Rat.add_zero]
    · simp [he,Ne.symm he,Rat.zero_add]

theorem sR_const (L : List α) (a : Rat) : sR L (fun _ => a)=(L.length:Rat)*a := by
  induction L with
  | nil => simp [Rat.zero_mul]
  | cons b L ih => simp only [sR_cons,ih,List.length_cons,Rat.natCast_add]; grind

theorem sR_mul (L : List α) (a : Rat) (f : α → Rat) : sR L (fun x => a*f x)=a*sR L f := by
  induction L with
  | nil => simp [Rat.mul_zero]
  | cons b L ih => simp [ih,Rat.mul_add]

def BellA (k : Nat) (v : Fin k → Fin k → Fin k → Rat) (r a b : Fin k) : Rat :=
  if r=a then (1/(k:Rat))*sR (List.finRange k) (fun z => v z z b) else 0
def BellB (k : Nat) (v : Fin k → Fin k → Fin k → Rat) (r a b : Fin k) : Rat :=
  if r=b then (1/(k:Rat))*sR (List.finRange k) (fun z => v z a z) else 0

theorem bellA_idempotent (k : Nat) (hk : k≠0) (v : Fin k → Fin k → Fin k → Rat) (r a b : Fin k) :
    BellA k (BellA k v) r a b = BellA k v r a b := by
  unfold BellA
  by_cases he : r=a
  · simp only [he,↓reduceIte]
    rw [sR_const,List.length_finRange]
    have hkn : (k:Rat)≠0 := fun h => hk (Rat.natCast_eq_zero_iff.mp h)
    have h := Rat.div_mul_cancel (a:=1) hkn
    grind
  · simp [he]

theorem bellB_idempotent (k : Nat) (hk : k≠0) (v : Fin k → Fin k → Fin k → Rat) (r a b : Fin k) :
    BellB k (BellB k v) r a b = BellB k v r a b := by
  unfold BellB
  by_cases he : r=b
  · simp only [he,↓reduceIte]
    rw [sR_const,List.length_finRange]
    have hkn : (k:Rat)≠0 := fun h => hk (Rat.natCast_eq_zero_iff.mp h)
    have h := Rat.div_mul_cancel (a:=1) hkn
    grind
  · simp [he]

theorem bellB_after_A (k : Nat) (v : Fin k → Fin k → Fin k → Rat) (r a b : Fin k) :
    BellB k (BellA k v) r a b = if r=b then (1/(k:Rat))*(1/(k:Rat))*sR (List.finRange k) (fun z => v z z a) else 0 := by
  unfold BellB BellA
  rw [sR_delta _ (List.nodup_finRange k)]
  simp [List.mem_finRange,Rat.mul_assoc]

theorem bellA_after_B (k : Nat) (v : Fin k → Fin k → Fin k → Rat) (r a b : Fin k) :
    BellA k (BellB k v) r a b = if r=a then (1/(k:Rat))*(1/(k:Rat))*sR (List.finRange k) (fun z => v z b z) else 0 := by
  unfold BellA BellB
  rw [sR_delta _ (List.nodup_finRange k)]
  simp [List.mem_finRange,Rat.mul_assoc]

-- Actual arbitrary-dimensional Bell-projector overlap: P Q P = P/K^2, entrywise on a three-party state vector.
theorem actual_Bell_overlap (k : Nat) (v : Fin k → Fin k → Fin k → Rat) (r a b : Fin k) :
    BellA k (BellB k (BellA k v)) r a b = (1/(k:Rat))*(1/(k:Rat))*BellA k v r a b := by
  unfold BellA
  -- unfolding the outer A also unfolds inner A, so restore its abstract form in a precise change.
  change (if r=a then (1/(k:Rat))*sR (List.finRange k) (fun z => BellB k (BellA k v) z z b) else 0) = _
  simp only [bellB_after_A]
  rw [sR_delta _ (List.nodup_finRange k)]
  by_cases he : r=a <;> simp [he,Rat.mul_zero,Rat.mul_assoc]

end DualRail
