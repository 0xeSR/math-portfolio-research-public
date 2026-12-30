import scripts.DefectActualRealCovarianceProjection
/-! Contract a 4-by-4 actual real covariance profile over the signed
switch vector (+,+,-,-). Unlike a triangle estimate on raw diagonal
components this preserves the negative old-edge mixed coefficient. -/
noncomputable section
open scoped BigOperators Classical
namespace Vu.DefectActualFourSupportContraction
abbrev J:=Fin 4
def first:J→Fin 4:=![0,1,0,2]
def last:J→Fin 4:=![3,2,1,3]
def σ:J→ℂ:=![1,1,-1,-1]
theorem supports: (∀ i:J, first i≠last i) ∧ ∀i j:J,(((first i=first j ∧ last i=last j)∨(first i=last j ∧ last i=first j))↔ i=j):=by decide
theorem sign_norm(i:J):‖σ i‖=1:=by fin_cases i <;> simp [σ]
theorem sing (t:ℂ):
    (∑i:J,∑j:J,σ i*σ j*(if i=j then t else 0))=4*t ∧
    (∑i:J,σ i*(if i=2 then t else 0))= -t:=by
  constructor
  · norm_num [Fin.sum_univ_succ,σ];ring
  · simp [show σ 2=(-1:ℂ) from rfl]
theorem quadratic (A:J→J→ℂ) (t:ℂ) (M:ℝ) (h:∀i j:J,‖A i j-(if i=j then t else 0)‖≤M):
    ‖(∑i:J,∑j:J,σ i*σ j*A i j)-4*t‖≤16*M ∧
    ‖(∑i:J,σ i*A i 2)+t‖≤4*M:=by
  have hs(i j:J):‖σ i*σ j*(A i j-(if i=j then t else 0))‖≤M:=by rw [norm_mul,norm_mul,sign_norm,sign_norm,one_mul,one_mul];exact h i j
  have ht(i:J):‖σ i*(A i 2-(if i=2 then t else 0))‖≤M:=by rw [norm_mul,sign_norm,one_mul];exact h i 2
  constructor
  · rw [←(sing t).1,←Finset.sum_sub_distrib]
    simp_rw [←Finset.sum_sub_distrib,←mul_sub]
    apply (norm_sum_le ..).trans
    calc
      _≤∑_i:J,∑_j:J,M:=by apply Finset.sum_le_sum;intro i _;apply (norm_sum_le ..).trans;apply Finset.sum_le_sum;intro j _;exact hs i j
      _=16*M:=by simp;ring
  · rw [←sub_neg_eq_add,←(sing t).2,←Finset.sum_sub_distrib]
    simp_rw [←mul_sub];apply (norm_sum_le ..).trans
    calc
      _≤∑_i:J,M:=Finset.sum_le_sum (fun i _=>ht i)
      _=4*M:=by simp
#print axioms supports
#print axioms sing
#print axioms quadratic
end Vu.DefectActualFourSupportContraction
