import WeightedSlots
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
open Complex Polynomial Set Finset
namespace FFCPolar
noncomputable section

theorem derivative_stable (p:ℂ[X])(hp:Stable p)(hd:0<p.natDegree): Stable p.derivative := by
  have hn : 0<p.degree := by rwa [Polynomial.natDegree_pos_iff_degree_pos] at hd
  have hlower: Convex ℝ {z:ℂ|z.im≤0} := by
    intro x hx y hy a b ha hb hab
    change x.im≤0 at hx;change y.im≤0 at hy
    change (a • x+b • y).im≤0
    simp only [Complex.add_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,zero_mul,add_zero]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
  have hsub : p.rootSet ℂ ⊆ {z:ℂ|z.im≤0} := by
    intro z hz
    rw [mem_rootSet,coe_aeval_eq_eval] at hz
    change z.im≤0
    by_contra! h; exact hp z h hz.2
  intro z hz hzero
  have hdp : p.derivative ≠0 := by
    intro ee
    have hconst := eq_C_of_derivative_eq_zero ee
    have hdeg := congrArg Polynomial.natDegree hconst
    simp only [natDegree_C] at hdeg
    omega
  have hroot : z∈p.derivative.rootSet ℂ := by rw [mem_rootSet,coe_aeval_eq_eval];exact ⟨hdp,hzero⟩
  have hbad := convexHull_min hsub hlower (p.rootSet_derivative_subset_convexHull_rootSet hn hroot)
  exact (not_le.mpr hz) hbad

private lemma Cmul_stable (c:ℂ)(hc:c≠0)(p:ℂ[X])(hp:Stable p):Stable (C c*p) := by
  intro z hz;simpa using mul_ne_zero hc (hp z hz)

theorem weighted_pos_stable {n:ℕ}(hn:0<n)(p:ℂ[X])(hp:Stable p)(hd:p.natDegree≤n)
  {b:ℝ}(hb:0<b){z:ℂ}(hz:0<z.im):Stable (weighted n (b:ℂ) z p) := by
  have hbC : (b:ℂ)≠0 := by exact_mod_cast hb.ne'
  have he : weighted n (b:ℂ) z p = C (b:ℂ)*slot n (z/(b:ℂ)) p := by
    unfold weighted slot
    have hj : C (b:ℂ)*C (z/b) = C z := by rw [←map_mul,mul_comm,div_mul_cancel₀ _ hbC]
    linear_combination -(C ((n:ℂ)⁻¹)*p.derivative)*hj
  rw [he]
  apply Cmul_stable (b:ℂ) hbC _ (slot_stable hn ?_ _ hp hd)
  simpa only [Complex.div_ofReal_im] using div_pos hz hb

lemma weighted_degree (n:ℕ)(b z:ℂ)(p:ℂ[X])(hd:p.natDegree≤n+1):
    (weighted (n+1) b z p).natDegree≤n := by
  by_cases hb : b=0
  · simp only [weighted,hb,map_zero,zero_mul,zero_add,sub_zero,←map_mul]
    exact (natDegree_C_mul_le ..).trans ((natDegree_derivative_le p).trans (by omega))
  · have he : weighted (n+1) b z p = C b * slot (n+1) (z/b) p := by
      unfold weighted slot
      have hj : C b*C (z/b)=C z := by rw [←map_mul,mul_comm,div_mul_cancel₀ _ hb]
      linear_combination -(C (((n+1:ℕ):ℂ)⁻¹)*p.derivative)*hj
    rw [he,natDegree_C_mul hb];exact slot_degree n _ p hd

/-- All positive weights preserve stability; their coefficients can be
identified by wp_pow. -/
theorem wp_positive_stable (bs:List ℝ)(hb:∀b∈bs,0<b)(z:ℂ)(hz:0<z.im)
    (p:ℂ[X])(hp:Stable p)(hd:p.natDegree≤bs.length): Stable (wp (bs.map (fun t:ℝ=>(t:ℂ))) z p) := by
  induction bs generalizing p with
  | nil => exact hp
  | cons b bs ih =>
    change Stable (wp (List.map (fun t:ℝ=>(t:ℂ)) bs) z (weighted ((bs.map (fun t:ℝ=>(t:ℂ))).length+1) (b:ℂ) z p))
    rw [List.length_map]
    apply ih (fun t ht=>hb t (List.mem_cons_of_mem _ ht)) _
    · exact weighted_pos_stable (by omega) _ hp (by simpa using hd) (hb b List.mem_cons_self) hz
    · exact weighted_degree _ _ _ _ (by simpa using hd)

#print axioms derivative_stable
#print axioms wp_positive_stable
end
end FFCPolar
