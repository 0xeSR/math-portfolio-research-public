import scripts.DefectActualMesoscopicFilterSlope
/-! The differentiated local polynomial stays genuinely local, with
only polynomial-in-degree growth of its spectral norm. -/
noncomputable section
open Polynomial
open scoped BigOperators Classical
open Vu.DefectActualMesoscopicLocalPolynomial Vu.DefectActualMesoscopicFilterSlope
namespace Vu.DefectActualMesoscopicPolynomialSlope
def c(l η:ℝ):ℝ:=(l^2*b l η)⁻¹
def W₁(M:ℕ)(l η:ℝ):Polynomial ℝ:=C (-u l η*c l η)*(∑j∈Finset.range M,C ((j:ℝ)+1)*(a l η)^j)
theorem dc(l η:ℝ):HasDerivAt (c l) (-u l η*c l η) η:=by
 have he(t:ℝ):c l t=(b l t)⁻¹*(l^2)⁻¹:=by simp only [c,mul_inv_rev]
 change HasDerivAt (fun t=>c l t) _ η
 simp_rw [he];convert ((den l η).inv (bpos l η).ne').mul_const (l^2)⁻¹ using 1;unfold u;ring
theorem actual(M:ℕ)(l x η:ℝ):HasDerivAt (fun t=>(W M l t).eval x) ((W₁ M l η).eval x) η:=by
 have h(j:ℕ):HasDerivAt (fun t=>(a l t).eval x^j) ((j:ℝ)*(-u l η)*(a l η).eval x^j) η:=
   powlog (fun t=>(a l t).eval x) (-u l η) η (scaled_den l x η) _
 have hs:=HasDerivAt.sum (u:=Finset.range M) (fun i _=>h i)
 have H:HasDerivAt (fun t=>c l t*(∑j∈Finset.range M,(a l t).eval x^j)) _ η:=(dc l η).mul hs
 simp only [W,W₁,eval_mul,eval_C,eval_finset_sum,eval_pow]
 change HasDerivAt (fun t=>c l t*_) _ η
 convert H using 1
 rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro j _;ring
theorem degree(M:ℕ)(l η:ℝ):(W₁ M l η).natDegree≤2*M:=by
 have ha:(a l η).natDegree≤2:=by unfold a;compute_degree
 unfold W₁;apply (natDegree_C_mul_le ..).trans;apply natDegree_sum_le_of_forall_le
 intro j hj;apply (natDegree_C_mul_le ..).trans;apply natDegree_pow_le.trans;rw [mul_comm j];exact Nat.mul_le_mul ha (Finset.mem_range.mp hj).le
theorem cap(M:ℕ)(l η x:ℝ)(hl:1≤l)(hη:0≤η)(h₁:η≤1)(hx:|x|≤l):
 |(W₁ M l η).eval x|≤2*(M:ℝ)^2:=by
 have hB:1≤b l η:=by unfold b;exact le_add_of_nonneg_right (by positivity)
 have hd:1≤l^2*b l η:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) hB
 have hc:0≤c l η:=inv_nonneg.mpr (zero_le_one.trans hd)
 have hc':c l η≤1:=inv_le_one_of_one_le₀ hd
 have hu:0≤u l η:=div_nonneg (by positivity) (zero_le_one.trans hd)
 have hu':u l η≤2:=(div_le_self (by positivity) hd).trans (by linarith only [h₁])
 have h:=amult l η x (zero_lt_one.trans_le hl) hx
 have hw:0≤∑j∈Finset.range M,((j:ℝ)+1)*(a l η).eval x^j:=Finset.sum_nonneg (fun _ _=>mul_nonneg (by positivity) (pow_nonneg h.1 _))
 have hs:(∑j∈Finset.range M,((j:ℝ)+1)*(a l η).eval x^j)≤(M:ℝ)^2:=by
   apply (Finset.sum_le_sum (s:=Finset.range M) (g:=fun _=>(M:ℝ)) _).trans_eq
   · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_two]
   · intro j hj;have hj':(j:ℝ)+1≤M:=by exact_mod_cast (Finset.mem_range.mp hj)
     exact (mul_le_mul hj' (pow_le_one₀ h.1 h.2) (pow_nonneg h.1 _) (Nat.cast_nonneg _)).trans_eq (mul_one _)
 simp only [W₁,eval_mul,eval_C,eval_finset_sum,eval_pow,abs_mul,abs_neg,abs_of_nonneg hu,abs_of_nonneg hc,abs_of_nonneg hw]
 apply (mul_le_mul (mul_le_mul hu' hc' hc (by norm_num)) hs hw (by norm_num)).trans_eq;ring
#print axioms actual
#print axioms degree
#print axioms cap
end Vu.DefectActualMesoscopicPolynomialSlope
