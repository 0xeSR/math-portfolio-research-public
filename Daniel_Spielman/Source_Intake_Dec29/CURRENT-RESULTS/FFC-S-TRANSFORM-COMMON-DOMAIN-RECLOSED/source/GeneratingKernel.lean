import PositiveClosure
import KernelAffine
open Polynomial Finset RankTwo FFCProj
namespace FFCProj
noncomputable section

def gen (d:ℕ)(a:RankTwo.A):ℝ[X] := ∑j∈range (d+1),Polynomial.C ((d.choose j:ℝ)*a j)*X^j
lemma gen_coeff (d:ℕ)(a:RankTwo.A)(j:ℕ)(hj:j≤d) :
    (gen d a).coeff j=(d.choose j:ℝ)*a j := by
  simp only [gen,finset_sum_coeff]
  rw [sum_eq_single j]
  · simp only [coeff_C_mul,coeff_X_pow,ite_true,if_pos rfl,mul_one]
  · intro i hi hij;simp only [coeff_C_mul,coeff_X_pow,if_neg hij,if_neg hij.symm,mul_zero]
  · intro h;exact False.elim (h (mem_range.mpr (by omega)))

theorem gen_product {k:ℕ}{a:RankTwo.A}(r:Fin (k+2)→ℝ)
  (h0:a 0=1)(hf:∀x,fromCoeffs (k+2) a x=∏i,(x-r i)):
  gen (k+2) a=∏i,(1+Polynomial.C (r i)*X) := by
  let d:=k+2
  apply Polynomial.funext;intro y
  by_cases hy:y=0
  · subst y
    rw [←coeff_zero_eq_eval_zero,gen_coeff _ _ _ (Nat.zero_le _)]
    simp [h0,eval_prod]
  · have he : (gen d a).eval y=(-y)^d*fromCoeffs d a ((-1)/y) := by
      simp only [gen,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,fromCoeffs,mul_sum]
      apply sum_congr rfl;intro j hj
      have jle:j≤d:=Nat.le_of_lt_succ (mem_range.mp hj)
      rw [div_pow,show -y=(-1)*y by ring,mul_pow]
      have hs : ((-1:ℝ)^j)*(-1)^(d-j)=(-1)^d := by rw [←pow_add,Nat.add_sub_of_le jle]
      have hs2 : ((-1:ℝ)^d)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,show ((-1:ℝ)^2)=1 by norm_num,one_pow]
      have hys : y^j*y^(d-j)=y^d := by rw [←pow_add,Nat.add_sub_of_le jle]
      field_simp [hy]
      linear_combination (norm := ring_nf) -((d.choose j:ℝ)*a j*y^d)*(congrArg (fun q:ℝ=> (-1:ℝ)^d * q) hs) - ((d.choose j:ℝ)*a j*y^d)*hs2 + ((d.choose j:ℝ)*a j)*hys
    rw [he,hf]
    rw [show (-y)^d=∏i:Fin (k+2),(-y) by simp [d],←prod_mul_distrib,eval_prod]
    apply prod_congr rfl;intro i _
    simp only [eval_add,eval_one,eval_mul,eval_C,eval_X]
    field_simp [hy];ring

lemma gen_scale {d:ℕ}(a:RankTwo.A)(c:ℝ) :
  (gen d a).comp (Polynomial.C c*X)=∑j∈range (d+1),Polynomial.C ((d.choose j:ℝ)*a j*c^j)*X^j := by
  simp only [gen,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,mul_pow]
  apply sum_congr rfl;intro j _
  simp [map_mul,map_pow,mul_assoc]

theorem kernel_normalized {k:ℕ}{a:RankTwo.A}{z:ℝ}(hz:0<z)(r:Fin (k+2)→ℝ)
  (hr:∀i,0≤r i)(ho:∀i,r i<z)(h0:a 0=1)(hf:∀x,fromCoeffs (k+2) a x=∏i,(x-r i)):
  let u:=fun i=>r i/(z-r i)
  ∀ j,j≤k+2 → (kernel u).coeff j=(∏i,(1+u i))*((k+2).choose j:ℝ)*a j/z^j := by
  dsimp only
  let u:=fun i=>r i/(z-r i)
  have hnn : ∀i,0≤u i := fun i => div_nonneg (hr i) (sub_pos.mpr (ho i)).le
  have hb (i:Fin (k+2)): u i/(1+u i)=r i/z := by
    have hzi := (sub_pos.mpr (ho i)).ne'
    have hp : 1+u i≠0 := by linarith [hnn i]
    dsimp [u] at hp ⊢
    field_simp [hzi,hz.ne',hp] <;> ring
  have eq : kernel u=Polynomial.C (∏i,(1+u i))*(gen (k+2) a).comp (Polynomial.C z⁻¹*X) := by
    rw [kernel_factor u hnn,gen_product r h0 hf,Polynomial.prod_comp]
    congr 1;apply prod_congr rfl;intro i _
    rw [hb]; simp [div_eq_mul_inv,mul_assoc]
  intro j hj
  change (kernel u).coeff j=_
  rw [eq,gen_scale,coeff_C_mul,finset_sum_coeff,sum_eq_single j]
  · simp only [coeff_C_mul,coeff_X_pow,ite_true,if_pos rfl,mul_one,inv_pow,div_eq_mul_inv,u];ring
  · intro i _ hij;simp only [coeff_C_mul,coeff_X_pow,if_neg hij,if_neg hij.symm,mul_zero]
  · intro h;exact False.elim (h (mem_range.mpr (by omega)))

#print axioms kernel_normalized
end
end FFCProj
