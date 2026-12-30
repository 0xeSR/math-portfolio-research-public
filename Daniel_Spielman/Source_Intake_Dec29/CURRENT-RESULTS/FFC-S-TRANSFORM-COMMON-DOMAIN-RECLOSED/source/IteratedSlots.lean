import PolarPreserver
open Complex Polynomial Finset
namespace FFCPolar
noncomputable section

theorem slot_coeff (n j : ℕ) (u:ℂ) (p:ℂ[X]):
    (slot n u p).coeff j=(1-(j:ℂ)/n)*p.coeff j+
      u/n*((j:ℂ)+1)*p.coeff (j+1) := by
  cases j with
  | zero =>
    simp [slot,sub_mul,mul_sub,mul_assoc,coeff_derivative,div_eq_mul_inv]; ring
  | succ j =>
    simp [slot,sub_mul,mul_sub,mul_assoc,coeff_derivative,div_eq_mul_inv]; ring

theorem slot_degree (n:ℕ) (u:ℂ) (p:ℂ[X]) (hp:p.natDegree≤n+1):
    (slot (n+1) u p).natDegree≤n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [slot_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+1),mul_zero,add_zero]
  rcases Nat.eq_or_lt_of_le (show n+1≤j by omega) with eq|lt
  · subst j; have hn : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [div_self hn,sub_self,zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt lt),mul_zero]

def polarize : List ℂ → ℂ[X] → ℂ[X]
 | [], p => p
 | u :: us, p => polarize us (slot (us.length+1) u p)

theorem polarized_stable (us:List ℂ) (hs:∀u∈us,0<u.im)
    (p:ℂ[X]) (hp:Stable p) (hd:p.natDegree≤us.length): Stable (polarize us p) := by
  induction us generalizing p with
  | nil => exact hp
  | cons a us ih =>
    apply ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    · exact slot_stable (by omega) (hs a List.mem_cons_self) p hp (by simpa using hd)
    · exact slot_degree us.length a p (by simpa using hd)

theorem polarized_constant (us:List ℂ) (p:ℂ[X]) (hd:p.natDegree≤us.length) :
    (polarize us p).natDegree=0 := by
  induction us generalizing p with
  | nil => simpa [polarize] using hd
  | cons a us ih =>
    apply ih
    exact slot_degree us.length a p (by simpa using hd)

#print axioms polarized_stable
#print axioms polarized_constant
end
end FFCPolar
