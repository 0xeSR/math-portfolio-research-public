import IteratedSlots
open Complex Polynomial Finset
namespace FFCPolar
noncomputable section

/-- Cleared slot specialization, defined also for a zero root weight. -/
def weighted (n:ℕ) (b z:ℂ) (p:ℂ[X]) :=
    C b*p+C ((n:ℂ)⁻¹)*(C z-C b*X)*p.derivative

def wp : List ℂ → ℂ → ℂ[X] → ℂ[X]
 | [], _, p => p
 | b::bs, z, p => wp bs z (weighted (bs.length+1) b z p)

lemma weighted_add (n:ℕ)(b z:ℂ)(p q:ℂ[X]) :
    weighted n b z (p+q) = weighted n b z p+weighted n b z q := by
  simp only [weighted,derivative_add]; ring
lemma weighted_mul_C (n:ℕ)(b z c:ℂ)(p:ℂ[X]):
    weighted n b z (C c*p)=C c*weighted n b z p := by
  simp [weighted,derivative_mul];ring
lemma wp_add (bs:List ℂ)(z:ℂ)(p q:ℂ[X]):
    wp bs z (p+q)=wp bs z p+wp bs z q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih => simp only [wp,weighted_add,ih]
lemma wp_mul_C (bs:List ℂ)(z c:ℂ)(p:ℂ[X]) :
    wp bs z (C c*p)=C c*wp bs z p := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => simp [wp,weighted_mul_C,ih]

def el : List ℂ → ℕ → ℂ
 | [], 0 => 1
 | [], _+1 => 0
 | b::bs, 0 => el bs 0
 | b::bs, j+1 => el bs (j+1)+b*el bs j

@[simp] lemma el_zero (bs:List ℂ) : el bs 0=1 := by induction bs <;> simp_all [el]
lemma el_big (bs:List ℂ)(j:ℕ)(hj:bs.length<j): el bs j=0 := by
  induction bs generalizing j with
  | nil => cases j <;> simp_all [el]
  | cons b bs ih => cases j with
    | zero => omega
    | succ j => rw [el,ih _ (by simpa using Nat.lt_trans hj (Nat.lt_succ_self _)),ih _ (by simpa using hj)];ring

lemma weighted_pow (n j:ℕ)(b z:ℂ):
  weighted n b z ((X:ℂ[X])^(j+1)) =
   C (b*(1-((j:ℂ)+1)/n))*X^(j+1)+C (z*((j:ℂ)+1)/n)*X^j := by
  rw [weighted,derivative_X_pow_succ]
  simp only [Nat.cast_add,Nat.cast_one,map_mul,map_sub,map_add,map_one,div_eq_mul_inv,pow_succ];ring

lemma choose₁ (n j:ℕ) :
  (((n+1).choose (j+1):ℕ):ℂ)*(((n:ℂ)+1)-((j:ℂ)+1))=
    (n.choose (j+1):ℂ)*((n:ℂ)+1) := by
  by_cases hj : j+1≤n+1
  · have h := Nat.choose_mul_succ_eq n (j+1)
    have hcast : (n.choose (j+1):ℂ)*((n:ℂ)+1)=((n+1).choose (j+1):ℂ)*(((n+1-(j+1):ℕ):ℂ)) := by exact_mod_cast h
    rw [Nat.cast_sub hj] at hcast; push_cast at hcast;linear_combination -hcast
  · simp [Nat.choose_eq_zero_of_lt (show n<j+1 by omega),Nat.choose_eq_zero_of_lt (show n+1<j+1 by omega)]

lemma choose₂ (n j:ℕ) :
  (((n+1).choose (j+1):ℕ):ℂ)*((j:ℂ)+1)= (n.choose j:ℂ)*((n:ℂ)+1) := by
  have h:=Nat.succ_mul_choose_eq n j
  have hh : ((n:ℂ)+1)*(n.choose j:ℂ)=((n+1).choose (j+1):ℂ)*((j:ℂ)+1) := by exact_mod_cast h
  linear_combination -hh

/-- Linear functional on source monomials. The result uses only weights,
symmetric elementary coefficients and the supplied root variable. -/
theorem wp_pow (bs:List ℂ)(z:ℂ)(j:ℕ)(hj:j≤bs.length):
   (bs.length.choose j : ℂ) * (wp bs z (X^j)).eval 0 = z^j*el bs (bs.length-j) := by
  induction bs generalizing j with
  | nil => have : j=0 := by simpa using hj
           subst j;simp [wp,el]
  | cons b bs ih =>
    let n:=bs.length
    change j≤n+1 at hj
    cases j with
    | zero =>
      change _ * (wp bs z (weighted (n+1) b z (X^0))).eval 0=_
      have ee : weighted (n+1) b z (X^0)=C b*X^0 := by simp [weighted]
      rw [ee,wp_mul_C,eval_mul,eval_C]
      have he:=ih 0 (Nat.zero_le _)
      simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,pow_zero,Nat.sub_zero] at he ⊢
      rw [List.length_cons,el,el_big bs _ (by omega),zero_add,he]
    | succ j =>
      have hne : (n:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
      have hjn : j≤n := by omega
      let P:=fun i => (wp bs z (X^i)).eval 0
      change _*(wp bs z (weighted (n+1) b z (X^(j+1)))).eval 0=_
      rw [weighted_pow,wp_add,eval_add,wp_mul_C,wp_mul_C,eval_mul,eval_C,eval_mul,eval_C]
      push_cast
      change ((n+1).choose (j+1):ℂ)*((b*(1-((j:ℂ)+1)/((n:ℂ)+1)))*P (j+1) +
        (z*((j:ℂ)+1)/((n:ℂ)+1))*P j) = _
      have h1 := choose₁ n j
      have h2 := choose₂ n j
      have he2 : (n.choose j:ℂ)*P j=z^j*el bs (n-j) := ih j hjn
      rcases Nat.eq_or_lt_of_le hjn with eq|lt
      · subst j
        have hE : P n=z^n := by simpa [el_zero] using he2
        have ee : (b::bs).length-(n+1)=0 := by simp [n]
        rw [ee,el_zero,Nat.choose_self,Nat.cast_one,one_mul,div_self hne,sub_self,mul_zero,zero_mul,zero_add,hE,mul_one]
        field_simp [hne] <;> ring
      · have he1 : (n.choose (j+1):ℂ)*P (j+1)=z^(j+1)*el bs (n-(j+1)) := ih _ lt
        have ee : (b::bs).length-(j+1)=(n-(j+1))+1 := by simp [n];omega
        rw [ee,el]
        have ee2 : n-(j+1)+1=n-j := by omega
        rw [ee2]
        field_simp [hne]
        linear_combination (norm:=ring_nf) (b*P (j+1))*h1+(z*P j)*h2 +
           ((n:ℂ)+1)*(b*he1+z*he2)

#print axioms wp_pow
end
end FFCPolar
