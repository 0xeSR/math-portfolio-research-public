import WeightedStability
open Polynomial FFCPolar
namespace FFCPolar
noncomputable section
lemma zero_slot_formula (n:ℕ)(z:ℂ)(p:ℂ[X]) :
  weighted n 0 z p=C (z/n)*p.derivative := by
  simp [weighted,div_eq_mul_inv,map_mul,mul_comm,mul_assoc,mul_left_comm]

lemma full_deriv_degree (n:ℕ)(p:ℂ[X])(hd:p.natDegree=n+1) : p.derivative.natDegree=n := by
  have up:=natDegree_derivative_le p
  rw [hd] at up
  apply le_antisymm (by omega)
  apply le_natDegree_of_ne_zero
  rw [coeff_derivative]
  apply mul_ne_zero
  · rw [←hd,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr;intro he;subst p;simp at hd
  · exact_mod_cast Nat.succ_ne_zero n

/-- Zero weights come first without affecting the target elementary coefficient
law. They execute derivatives, with precisely one degree lost at each step. -/
theorem zeros_positive_stable (m:ℕ)(bs:List ℝ)(hb:∀b∈bs,0<b)(z:ℂ)(hz:0<z.im)
    (p:ℂ[X])(hp:Stable p)(hd:p.natDegree=m+bs.length):
    Stable (wp ((List.replicate m 0)++bs.map (fun t:ℝ=>(t:ℂ))) z p) := by
  have hz0 : z≠0 := by intro he; rw [he] at hz;simp at hz
  induction m generalizing p with
  | zero =>
    rw [List.replicate_zero,List.nil_append]
    apply wp_positive_stable bs hb z hz p hp;omega
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,wp,List.length_append,List.length_replicate,
        List.length_map,zero_slot_formula]
    let n:=m+bs.length
    have hdeg : p.natDegree=n+1 := by dsimp [n];omega
    have hn : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
    have hq:=derivative_stable p hp (by omega)
    apply ih
    · intro y hy
      simpa only [eval_mul,eval_C] using mul_ne_zero (div_ne_zero hz0 hn) (hq y hy)
    · rw [natDegree_C_mul (div_ne_zero hz0 hn)]
      exact full_deriv_degree n p hdeg

#print axioms zeros_positive_stable
end
end FFCPolar
