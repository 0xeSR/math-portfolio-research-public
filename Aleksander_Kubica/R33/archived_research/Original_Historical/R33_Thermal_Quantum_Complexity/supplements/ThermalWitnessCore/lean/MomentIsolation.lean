import GibbsBand
import Mathlib.Algebra.BigOperators.Group.List.Basic
namespace ThermalWitness

theorem commute_left_word {R : Type*} [Ring R] (a : R) (w : List R)
    (h : ∀x∈w,x*a=a*x) : w.prod*a=a*w.prod := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hh := ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
    simp only [List.prod_cons]
    calc
      _ = x*(xs.prod*a) := by rw [mul_assoc]
      _ = _ := by rw [hh,←mul_assoc,hx,mul_assoc]

theorem isolated_centered_word_zero {R : Type*} [Ring R] (f : R→ℝ)
    (a : R) (pre post : List R) (h : ∀x∈pre,x*a=a*x)
    (ha : f a=0) (hfactor : f (a*(pre.prod*post.prod))=f a*f (pre.prod*post.prod)) :
    f ((pre++a::post).prod)=0 := by
  rw [List.prod_append,List.prod_cons,←mul_assoc,commute_left_word a pre h,mul_assoc,hfactor,ha,zero_mul]

#print axioms commute_left_word
#print axioms isolated_centered_word_zero
end ThermalWitness
