import WeightedSlots
import ArrayPolynomial
open Polynomial Finset Complex FFCPolar RankTwo
namespace FFCPolar
noncomputable section
def charP (bs:List ℂ) : ℂ[X] := (bs.map (fun b=>X-Polynomial.C b)).prod
theorem charP_monic : ∀ bs : List ℂ, (charP bs).Monic
 | [] => by simp [charP]
 | b::bs => (monic_X_sub_C b).mul (charP_monic bs)
@[simp] lemma charP_length (bs:List ℂ) : (charP bs).natDegree=bs.length := by
  induction bs with
  | nil => simp [charP]
  | cons b bs ih =>
    change ((X-Polynomial.C b)*charP bs).natDegree=bs.length+1
    rw [natDegree_mul (monic_X_sub_C b).ne_zero (charP_monic bs).ne_zero,
      natDegree_X_sub_C,ih,Nat.add_comm]

theorem charP_coeff (bs:List ℂ)(j:ℕ)(hj:j≤bs.length) :
    (charP bs).coeff (bs.length-j)=(-1:ℂ)^j*el bs j := by
  induction bs generalizing j with
  | nil => have :j=0:=by simpa using hj
           subst j;simp [charP,el]
  | cons b bs ih =>
    let n := bs.length
    have hco : charP (b::bs)=(X-Polynomial.C b)*charP bs := rfl
    rcases j with _|j
    · change (charP (b::bs)).coeff ((n+1)-0)=_
      have hc : (charP bs).coeff (n+1)=0 := coeff_eq_zero_of_natDegree_lt (by simp [n])
      rw [hco,sub_mul,coeff_sub,Nat.sub_zero,coeff_X_mul,coeff_C_mul,hc,mul_zero,sub_zero]
      simpa [n] using ih 0 (Nat.zero_le _)
    · have hjn : j≤n := by simpa [n] using hj
      rw [hco,sub_mul,coeff_sub,coeff_C_mul,List.length_cons]
      change ((X*charP bs).coeff (n+1-(j+1)) - b*(charP bs).coeff (n+1-(j+1)))=_
      have h2 := ih j hjn
      change (charP bs).coeff (n-j)=_ at h2
      rw [show n+1-(j+1)=n-j by omega,h2]
      rcases Nat.eq_or_lt_of_le hjn with eq|lt
      · subst j
        simp [el,el_big bs (n+1) (by omega),pow_succ] <;> ring
      · have he : n-j=(n-(j+1))+1 := by omega
        rw [he,coeff_X_mul,ih (j+1) lt,el,pow_succ];ring

lemma wp_sum {ι:Type*}(S:Finset ι)(f:ι→ℂ[X])(bs:List ℂ)(z:ℂ):
    wp bs z (∑ i∈S,f i)=∑ i∈S,wp bs z (f i) := by
  classical
  have wz : wp bs z 0=0 := by
    have h := wp_mul_C bs z 0 0
    simpa using h
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert i S hi ih => simp only [sum_insert hi,wp_add,ih]

/-- The checked weighted-slot operator equals the actual normalized coefficient
convolution when the second root list is supplied by its genuine factorization. -/
theorem wp_arr {d:ℕ}{a b:RankTwo.A}(bs:List ℂ)(hb:bs.length=d)
    (hq : charP bs=(arrPoly d b).map Complex.ofRealHom)(z:ℂ):
    (wp bs z ((arrPoly d a).map ofRealHom)).eval 0 =
      ((arrPoly d (prodA a b)).map ofRealHom).eval z := by
  have hcoeff (j:ℕ)(hj:j≤d): el bs j=(d.choose j:ℂ)*(b j:ℂ) := by
    have h:=charP_coeff bs j (hb ▸ hj)
    rw [hb,hq,coeff_map,coeff_arrPoly _ _ _ hj] at h
    simp only [ofRealHom_eq_coe,ofReal_mul,ofReal_pow,ofReal_neg,ofReal_one,ofReal_natCast] at h
    exact mul_left_cancel₀ (pow_ne_zero j (by norm_num : (-1:ℂ)≠0)) (by linear_combination -h)
  simp only [arrPoly,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_X,wp_sum,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,prodA]
  apply sum_congr rfl;intro j hj
  have hdj : j≤d := by simpa using Nat.le_of_lt_succ (mem_range.mp hj)
  have h := wp_pow bs z (d-j) (hb ▸ Nat.sub_le _ _)
  rw [hb,Nat.sub_sub_self hdj,Nat.choose_symm hdj,hcoeff j hdj] at h
  rw [wp_mul_C,eval_mul,eval_C]
  simp only [ofRealHom_eq_coe,ofReal_mul,ofReal_pow,ofReal_neg,ofReal_one,ofReal_natCast]
  linear_combination (-1:ℂ)^j*(a j:ℂ)*h
#print axioms wp_arr
end
end FFCPolar
