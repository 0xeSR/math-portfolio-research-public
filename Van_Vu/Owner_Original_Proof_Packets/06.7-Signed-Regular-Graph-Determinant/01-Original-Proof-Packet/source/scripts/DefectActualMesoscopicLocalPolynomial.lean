import scripts.DefectActualMesoscopicAllRadiusGeometry
import scripts.DefectActualMesoscopicPolynomialFilter
import Mathlib.Algebra.Polynomial.BigOperators
/-! An honest real polynomial controls each of the two parity parts of
the exact complex cutoff. Its finite graph variance costs its spectral
supremum, not the absolute values of growing monomial coefficients. -/
noncomputable section
open Polynomial MeasureTheory GeneralizedBulk Set
open scoped BigOperators Classical
open GeneralizedBulk.External GeneralizedBulk.Graph GeneralizedBulk.External.RegularSpectralData
open Vu.DefectActualMesoscopicAllRadiusGeometry Vu.DefectActualMesoscopicPolynomialFilter
namespace Vu.DefectActualMesoscopicLocalPolynomial
def b(l η:ℝ):ℝ:=1+η^2/l^2
def a(l η:ℝ):Polynomial ℝ:=C (b l η)⁻¹*(1-C (l^2)⁻¹*X^2)
def W(M:ℕ)(l η:ℝ):Polynomial ℝ:=C (l^2*b l η)⁻¹*(∑j∈Finset.range M,(a l η)^j)
theorem bpos(l η:ℝ):0<b l η:=by unfold b;positivity
theorem amult(l η x:ℝ)(hl:0<l)(hx:|x|≤l):0≤(a l η).eval x ∧ (a l η).eval x≤1:=by
 have hs:x^2≤l^2:=by rw [←sq_abs x];exact pow_le_pow_left₀ (abs_nonneg _) hx 2
 have hp:0<l^2:=sq_pos_of_pos hl
 have hb:1≤b l η:=by unfold b;exact le_add_of_nonneg_right (by positivity)
 have hnum:0≤1-(l^2)⁻¹*x^2:=by rw [←div_eq_inv_mul];exact sub_nonneg.mpr ((div_le_one hp).mpr hs)
 have hnum':1-(l^2)⁻¹*x^2≤1:=by linarith only [mul_nonneg (inv_nonneg.mpr hp.le) (sq_nonneg x)]
 simp only [a,eval_mul,eval_C,eval_sub,eval_one,eval_pow,eval_X]
 exact ⟨mul_nonneg (inv_nonneg.mpr (bpos l η).le) hnum,(mul_le_mul_of_nonneg_left hnum' (inv_nonneg.mpr (bpos l η).le)).trans (by rw [mul_one];exact inv_le_one_of_one_le₀ hb)⟩
theorem Wcap (M:ℕ)(l η x:ℝ)(hl:0<l)(hx:|x|≤l):
 |(W M l η).eval x|≤(M:ℝ)/(l^2):=by
 have hb:=bpos l η;have hp:=sq_pos_of_pos hl;have h:=amult l η x hl hx
 have hw:0≤∑j∈Finset.range M,((a l η).eval x)^j:=Finset.sum_nonneg (fun _ _=>pow_nonneg h.1 _)
 have hs:(∑j∈Finset.range M,((a l η).eval x)^j)≤(M:ℝ):=by
   apply (Finset.sum_le_sum (s:=Finset.range M) (fun j _=>pow_le_one₀ h.1 h.2 (n:=j))).trans_eq
   simp
 simp only [W,eval_mul,eval_C,eval_finset_sum,eval_pow,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (mul_nonneg hp.le hb.le)) hw)]
 have hB:1≤b l η:=by unfold b;exact le_add_of_nonneg_right (by positivity)
 have hden:l^2≤l^2*b l η:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left hB hp.le
 calc
   _≤(l^2*b l η)⁻¹*(M:ℝ):=mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (mul_nonneg hp.le hb.le))
   _≤_:=by rw [←div_eq_inv_mul];exact div_le_div_of_nonneg_left (Nat.cast_nonneg M) hp hden
theorem Wdegree(M:ℕ)(l η:ℝ):(W M l η).natDegree≤2*M:=by
 have ha:(a l η).natDegree≤2:=by unfold a;compute_degree
 unfold W;apply (natDegree_C_mul_le _ _).trans;apply natDegree_sum_le_of_forall_le;intro j hj
 have hj':j≤M:=(Finset.mem_range.mp hj).le
 apply natDegree_pow_le.trans;rw [mul_comm j];exact Nat.mul_le_mul ha hj'
theorem local_variance {m:ℕ}{N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω](D:RegularSpectralData (m+2) N Ω)(P:Measure Ω)[IsProbabilityMeasure P]
 (hU:∀n,Measure.map (D.spectralRegularGraph n) P=regularGraphLaw (N n) (m+2))(n:ℕ)(ω:Ω)(R:ℕ)(hg:ω∈geometryGood m D R n)
 (Q:Polynomial ℝ)(hQ:Q.natDegree≤R)(B:ℝ)(hB:0≤B)(hb:∀x:ℝ,|x|≤(m+2:ℕ)→|Q.eval x|≤B)(i j:Fin 4):
 D.polynomialProposalVariance n ω Q i j≤16*B^2*(2*(N n:ℝ)^(1/2:ℝ)/(N n:ℝ)+4*(regularBallBound (m+2) R:ℝ)/(N n:ℝ)):=by
 let G:=geometry m D P hU;have hn:(G.events R).threshold≤n:=Nat.zero_le _
 letI:Nonempty (Fin (N n)×Fin (m+2)):=⟨⟨⟨0,D.size_pos n⟩,⟨0,by omega⟩⟩⟩
 have hp:=finiteUniform_variance_le_bounded_exceptional_set (D.polynomialProposalEntry n ω Q i j)
   (D.geometricProposalBad n ω R (G.badRoots R n ω)) (twoEdgePolynomialProfile (m+2) R Q i j) B hB
   (fun s hs=>D.polynomialProposalEntry_eq_tree_on_good n ω G R hn hg Q hQ s hs i j) (by
     intro s;unfold polynomialProposalEntry;rw [D.polynomialMatrix_eq_spectralMultiplier n ω Q]
     apply D.spectralCompression_norm_le n ω Finset.univ _ _ hB
     intro k _;rw [Complex.norm_real,Real.norm_eq_abs];exact hb _ (D.eigenvalue_abs_le_degree n ω k))
 apply hp.trans;apply mul_le_mul_of_nonneg_left _ (by positivity)
 apply (D.geometricProposalBad_probability_bound n ω (by omega) R (G.badRoots R n ω)).trans
 apply add_le_add_right;apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
 exact mul_le_mul_of_nonneg_left (G.bad_count R n hn ω hg) (by norm_num)
#print axioms amult
#print axioms Wcap
#print axioms Wdegree
#print axioms local_variance
end Vu.DefectActualMesoscopicLocalPolynomial
