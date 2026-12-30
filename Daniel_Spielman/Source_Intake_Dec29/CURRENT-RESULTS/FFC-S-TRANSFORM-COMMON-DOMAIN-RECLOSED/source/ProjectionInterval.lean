import IntervalClosure
import GeneratingKernel
import ProjectionFactored
open RankTwo Finset Polynomial FFCPolar
namespace FFCProj
noncomputable section

def onesOn {d:ℕ} (S:Finset (Fin d))(i:Fin d):ℝ:=if i∈S then 1 else 0
theorem ones_bounds {d:ℕ}(S:Finset (Fin d))(i:Fin d): 0≤onesOn S i ∧ onesOn S i≤1 := by
  simp only [onesOn];split <;> norm_num
theorem gen_ones {m:ℕ}(S:Finset (Fin (m+2))) :
  gen (m+2) (rooted (onesOn S))=(1+X)^S.card := by
  rw [gen_product (onesOn S) rfl (rooted_as_product m (onesOn S))]
  have he (i:Fin (m+2)): (1+Polynomial.C (onesOn S i)*X:ℝ[X]) =
    if i∈S then 1+X else 1 := by by_cases h:i∈S <;> simp [onesOn,h]
  simp only [he,prod_ite,Finset.filter_mem_eq_inter,univ_inter,prod_const,one_pow,mul_one]
theorem rooted_ones_coeff {m:ℕ}(S:Finset (Fin (m+2)))(j:ℕ)(hj:j≤m+2):
  rooted (onesOn S) j=(S.card.choose j:ℝ)/(m+2).choose j := by
  have e := congrArg (fun p:ℝ[X]=>p.coeff j) (gen_ones S)
  simp only [gen_coeff _ _ _ hj,coeff_one_add_X_pow] at e
  exact (eq_div_iff (by exact_mod_cast (Nat.choose_pos hj).ne')).mpr (by linarith only [e])

theorem projection_interval {m:ℕ}(S T:Finset (Fin (m+2))):
  ∃g:Fin (m+2)→ℝ,(∀i,0≤g i)∧(∀i,g i≤1)∧
      revProj (m+2) S.card T.card=fac univ g ∧
      ∀x,fromCoeffs (m+2) (prodA (rooted (onesOn S)) (rooted (onesOn T))) x=∏i,(x-g i) := by
  let d:=m+2
  let a:=rooted (onesOn S)
  let b:=rooted (onesOn T)
  let c:=prodA a b
  have hc : Pos m c := positive_positive_closed
     (Pos.roots (onesOn S) (fun i=>(ones_bounds S i).1))
     (Pos.roots (onesOn T) (fun i=>(ones_bounds T i).1))
  obtain ⟨g,hg,hf,_⟩:=pos_repr hc
  refine ⟨g,hg,?_,?_,hf⟩
  · intro i;by_contra! hi
    have hp:=prod_strict_above (onesOn S) (onesOn T) (g i) (by
      intro i j;apply lt_of_le_of_lt _ hi
      simpa only [one_mul] using mul_le_mul (ones_bounds T i).2 (ones_bounds S j).2
        (ones_bounds S j).1 (by norm_num : (0:ℝ)≤1))
    change 0<fromCoeffs d c (g i) at hp
    rw [hf,prod_eq_zero (mem_univ i) (sub_self _)] at hp;exact lt_irrefl _ hp
  · have h0:c 0=1 := (newton hc).1
    have ge:=gen_product g h0 hf
    have gr : (gen d c).comp (Polynomial.C (-1)*X)=fac univ g := by
      rw [ge,Polynomial.prod_comp]
      apply prod_congr rfl;intro i _
      simp [fac];ring
    rw [←gr,gen_scale]
    unfold revProj
    apply sum_congr rfl;intro j hj
    have hjd:j≤d := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [←C_mul_X_pow_eq_monomial]
    congr 2
    change H d S.card T.card j = (d.choose j:ℝ)*(rooted (onesOn S) j*rooted (onesOn T) j)*(-1)^j
    rw [rooted_ones_coeff S j hjd,rooted_ones_coeff T j hjd]
    unfold H
    have hn:(d.choose j:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos hjd).ne'
    dsimp [d] at hn ⊢;field_simp [hn] <;> ring
#print axioms projection_interval
end
end FFCProj
