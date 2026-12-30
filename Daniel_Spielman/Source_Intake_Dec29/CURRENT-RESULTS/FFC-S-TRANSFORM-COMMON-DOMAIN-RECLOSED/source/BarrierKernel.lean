import GeneratingKernel
open Finset RankTwo Polynomial
namespace FFCProj
noncomputable section

def V (d:ℕ)(w:ℝ)(a:RankTwo.A)(x:ℝ):ℝ := ∑j∈range (d+1),
  (-1:ℝ)^j*(d.choose j:ℝ)*a j*((d:ℝ)*w+j)*x^(d-j)

theorem V_derivative (d:ℕ)(w:ℝ)(a:RankTwo.A)(x:ℝ):
  V d w a x=(d:ℝ)*(1+w)*fromCoeffs d a x-x*deriv (fromCoeffs d a) x := by
  let p:=arrPoly d a
  have e:fromCoeffs d a=fun z=>p.eval z := funext fun z=>(eval_arrPoly d a z).symm
  rw [e,p.deriv]
  simp only [V,p,arrPoly,derivative_sum,derivative_mul,derivative_C,zero_mul,zero_add,
    eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro j hj
  have hjd:j≤d:=Nat.le_of_lt_succ (mem_range.mp hj)
  by_cases eq:j=d
  · subst j;simp;ring
  · have he:d-j=(d-j-1)+1 := by omega
    rw [he,derivative_X_pow_succ,eval_mul,eval_C,eval_pow,eval_X,←he]
    have hcast:((d-j-1:ℕ):ℝ)+1=(d:ℝ)-j := by exact_mod_cast (show d-j-1+1=d-j by omega) |>.trans rfl
    have hp:x^(d-j)=x^(d-j-1)*x := by conv_lhs => rw [he,pow_succ]
    rw [hp,hcast];ring

def weight (d:ℕ)(w x:ℝ)(j:ℕ):ℝ:=
  (-1:ℝ)^j*((d:ℝ)*w+j)*x^(d-j)/(d.choose j:ℝ)
def B {d:ℕ}(w x:ℝ)(u v:Fin d→ℝ):ℝ :=
  ∑j∈range (d+1),weight d w x j*(kernel u).coeff j*(kernel v).coeff j

theorem B_symm {d:ℕ}(w x:ℝ)(u v:Fin d→ℝ): B w x u v=B w x v u := by
  unfold B;apply sum_congr rfl;intro j _;ring

theorem B_pair {d:ℕ}(w x:ℝ)(v:Fin d→ℝ):PairAffine (fun u=>B w x u v) := by
  let L:ℝ[X]→ₗ[ℝ]ℝ:=∑j∈range (d+1),(weight d w x j*(kernel v).coeff j) • lcoeff ℝ j
  have he (u:Fin d→ℝ):B w x u v=L (kernel u) := by
    simp only [B,L,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,lcoeff_apply]
    apply sum_congr rfl;intro j _;ring
  simp_rw [he];exact kernel_pair_affine L

theorem coeff_partial_cont {d:ℕ}(S:Finset (Fin d))(j:ℕ):
  Continuous (fun u:Fin d→ℝ=>(∏i∈S,(1+Polynomial.C (u i)*(1+X))).coeff j) := by
  induction S using Finset.induction_on generalizing j with
  | empty => simp;fun_prop
  | @insert i S hi ih =>
    let P:=fun u:Fin d→ℝ=>∏i∈S,(1+Polynomial.C (u i)*(1+X))
    have he (u:Fin d→ℝ):
      (∏i∈insert i S,(1+Polynomial.C (u i)*(1+X))) =
        P u+Polynomial.C (u i)*P u+Polynomial.C (u i)*(X*P u) := by
      rw [prod_insert hi];change _ * P u=_;ring
    simp_rw [he,coeff_add,coeff_C_mul]
    cases j with
    | zero => simp only [coeff_X_mul_zero,mul_zero,add_zero];exact (ih 0).add ((continuous_apply i).mul (ih 0))
    | succ j => simp only [coeff_X_mul];exact ((ih (j+1)).add ((continuous_apply i).mul (ih (j+1)))).add
                  ((continuous_apply i).mul (ih j))
theorem B_cont {d:ℕ}(w x:ℝ)(v:Fin d→ℝ):Continuous (fun u=>B w x u v) := by
  unfold B;apply continuous_finset_sum;intro j _
  exact (continuous_const.mul (coeff_partial_cont univ j)).mul continuous_const

theorem B_normalized {m:ℕ}(w x:ℝ){a b:RankTwo.A}{A B':ℝ}(hA:0<A)(hB:0<B')
   (u v:Fin (m+2)→ℝ)(Du Dv:ℝ)
   (hu:∀j,j≤m+2→(kernel u).coeff j=Du*((m+2).choose j:ℝ)*a j/A^j)
   (hv:∀j,j≤m+2→(kernel v).coeff j=Dv*((m+2).choose j:ℝ)*b j/B'^j):
   B w x u v*(A*B')^(m+2)=Du*Dv*V (m+2) w (prodA a b) (x*(A*B')) := by
  let d:=m+2
  simp only [B,V,sum_mul,mul_sum]
  apply sum_congr rfl;intro j hj
  have hjd:j≤d:=Nat.le_of_lt_succ (mem_range.mp hj)
  rw [hu j hjd,hv j hjd]
  have hn:(d.choose j:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos hjd).ne'
  have hd:d=(d-j)+j := by omega
  change weight d w x j*(Du*(d.choose j:ℝ)*a j/A^j)*(Dv*(d.choose j:ℝ)*b j/B'^j)*(A*B')^d=_
  rw [show (A*B')^d=(A*B')^(d-j)*(A*B')^j by rw [←pow_add,←hd]]
  simp only [weight,mul_pow,prodA]
  change _ = Du*Dv*((-1:ℝ)^j*(d.choose j:ℝ)*(a j*b j)*((d:ℝ)*w+j)*(x^(d-j)*(A^(d-j)*B'^(d-j))))
  field_simp [hA.ne',hB.ne',hn] <;> ring

#print axioms B_normalized
#print axioms B_cont
#print axioms V_derivative
end
end FFCProj
