import Mathlib
namespace Gilbert.BitTape
open Turing

abbrev Bits := List Bool

def digits (n : ℕ) : Bits := List.replicate n true ++ [false]
def pack (xs : List ℕ) := xs.flatMap digits

def read : Bits → ℕ → List ℕ
  | [], _ => []
  | true :: xs, k => read xs (k+1)
  | false :: xs, k => k :: read xs 0

lemma one (n k : ℕ) (s : Bits) :
    read (digits n ++ s) k = (k+n) :: read s 0 := by
  induction n generalizing k with
  | zero => simp [digits,read]
  | succ n ih =>
    rw [show digits (n+1) = true :: digits n by simp [digits,List.replicate_succ]]
    simp only [List.cons_append,read,ih]
    congr 1; omega

theorem invert (xs : List ℕ) : read (pack xs) 0 = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show pack (x::xs) = digits x ++ pack xs by simp [pack],one,ih,zero_add]

abbrev Config := List ℕ × Bits

def tick : Config → Config
  | ([],s) => ([],s)
  | (0::xs,s) => (xs,false::s)
  | ((n+1)::xs,s) => (n::xs,true::s)

lemma block (n : ℕ) (xs : List ℕ) (s : Bits) :
    tick^[n+1] (n::xs,s) = (xs,(digits n).reverse ++ s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,tick,ih]
    simp [digits,List.replicate_succ]

theorem writes (xs : List ℕ) (s : Bits) :
    tick^[(pack xs).length] (xs,s) = ([],(pack xs).reverse ++ s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons n xs ih =>
    rw [show pack (n::xs) = digits n ++ pack xs by simp [pack],List.length_append,
      show (digits n).length = n+1 by simp [digits],add_comm,Function.iterate_add_apply,
      block,ih,List.reverse_append,List.append_assoc]

lemma cost (xs : List ℕ) (B : ℕ) (h : ∀ x ∈ xs, x ≤ B) :
    (pack xs).length ≤ xs.length * (B+1) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [show pack (x::xs) = digits x ++ pack xs by simp [pack],List.length_append,
        show (digits x).length = x+1 by simp [digits],List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))
      (Nat.succ_le_succ (h x (by simp)))

structure Machine extends TM2ComputableAux Bool Bool where
  finite : ∀ i, Finite (tm.Γ i)

def Runs (M : Machine) (x y : Bits) (t : ℕ) :=
  Nonempty (TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
    (some (y.map M.outputAlphabet.invFun)) t)

lemma weaken {M : Machine} {x y : Bits} {s t : ℕ} (h : Runs M x y s) (u : s ≤ t) :
    Runs M x y t := by
  obtain ⟨r⟩ := h
  exact ⟨⟨r.toEvalsTo,r.steps_le_m.trans u⟩⟩

def entries {V : Type} (vs : List V) (cell : V → V → ℕ) :=
  (vs ×ˢ vs).map (fun e => cell e.1 e.2)

def data {V : Type} (k : ℕ) (vs : List V) (cell : V → V → ℕ) :=
  k :: vs.length :: entries vs cell

theorem matrix {V : Type} {k B : ℕ} (vs : List V) (cell : V → V → ℕ)
    (a : k ≤ B) (b : vs.length ≤ B) (c : ∀ x y, cell x y ≤ B) :
    let ns := data k vs cell
    (pack ns).length ≤ (B^2+2)*(B+1) ∧
    read (pack ns) 0 = ns ∧ tick^[(pack ns).length] (ns,[]) = ([],(pack ns).reverse) := by
  intro ns
  refine ⟨?_,invert _,by simpa using writes ns []⟩
  have l : ns.length ≤ B^2+2 := by
    simp only [ns,data,entries,List.length_cons,List.length_map,List.length_product,pow_two]
    exact Nat.add_le_add_right (Nat.mul_le_mul b b) 2
  apply le_trans _ (Nat.mul_le_mul_right _ l)
  apply cost
  intro x m
  simp only [ns,data,entries,List.mem_cons,List.mem_map] at m
  rcases m with rfl|rfl|⟨p,_,rfl⟩
  · exact a
  · exact b
  · exact c _ _

end Gilbert.BitTape
#print axioms Gilbert.BitTape.matrix
#print axioms Gilbert.BitTape.weaken
