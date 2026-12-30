import SparseBarrier
open Finset FFCProj
namespace RankTwo
noncomputable section

private theorem zero_prod {a:A}(ha:a 0=1):prodA (coeff (0,0)) a=coeff (0,0) := by
  funext j;rcases j with _|(_|(_|j)) <;> simp [prodA,coeff,ha]
private theorem zero_pair {m:ℕ}{w:ℝ}(hw:0<w){b:A}(hb:Pos m b):PairEstimate m w (coeff (0,0)) b := by
  obtain ⟨Y,hY⟩:=pos_has_inverse hb hw
  exact ⟨0,Y,0,Or.inl ⟨rfl,rfl⟩,hY,Or.inl ⟨zero_prod (newton hb).1,rfl⟩,by simp⟩
private theorem input_norm {m:ℕ}{a:A}{w z:ℝ}(ha:Pos m a)(hz:0<z)
   (hn:∀y,z≤y→fromCoeffs (m+2) a y≠0)(hl:trueMoment m a z=w):
   ∃u:Fin (m+2)→ℝ,u∈Simplex (((m+2:ℕ):ℝ)*w) ∧
      ∀j,j≤m+2→(kernel u).coeff j=(∏i,(1+u i))*((m+2).choose j:ℝ)*a j/z^j := by
  obtain ⟨r,hr,hf,_⟩:=pos_repr ha
  have hb:=above_roots (w:=w) r hf hn
  let u:=fun i=>r i/(z-r i)
  have hu:∀i,0≤u i:=fun i=>div_nonneg (hr i) (sub_pos.mpr (hb i)).le
  have hlev:((∑i,u i)/((m:ℝ)+2))=w:=(trueMoment_as_sum r hf z hb).symm.trans hl
  have se:∑i,u i=((m+2:ℕ):ℝ)*w:=by push_cast;linear_combination (div_eq_iff (by positivity)).mp hlev
  refine ⟨u,⟨⟨hu,?_⟩,se⟩,kernel_normalized hz r hr hb (newton ha).1 hf⟩
  intro i;rw [←se];exact single_le_sum (fun j _=>hu j) (mem_univ i)

theorem positive_positive_estimate {m:ℕ}{w:ℝ}(hw:0<w){a b:A}(ha:Pos m a)(hb:Pos m b):
   PairEstimate m w a b := by
  obtain ⟨X,hX⟩:=pos_has_inverse ha hw
  obtain ⟨Y,hY⟩:=pos_has_inverse hb hw
  rcases hX with ⟨rfl,_⟩|hX
  · exact zero_pair hw hb
  rcases hY with ⟨rfl,_⟩|hY
  · exact pairEstimate_comm (zero_pair hw ha)
  let c:=prodA a b
  obtain ⟨Z,hZ⟩:=pos_has_inverse (positive_positive_closed ha hb) hw
  refine ⟨X,Y,Z,Or.inr hX,Or.inr hY,hZ,?_⟩
  rcases hZ with ⟨_,rfl⟩|hZ
  · exact mul_nonneg (mul_nonneg (div_pos hw (by linarith)).le hX.1.le) hY.1.le
  by_contra! bad
  let x:=Z/(X*Y)
  have hxy:=mul_pos hX.1 hY.1
  have hx:w/(1+w)<x:=(lt_div_iff₀ hxy).mpr (by linarith only [bad])
  obtain ⟨u,hu,ku⟩:=input_norm ha hX.1 hX.2.1 hX.2.2.1
  obtain ⟨v,hv,kv⟩:=input_norm hb hY.1 hY.2.1 hY.2.2.1
  have pg:=all_B_pos hw hx u v hu hv
  have eq:=B_normalized w x hX.1 hY.1 u v (∏i,(1+u i)) (∏i,(1+v i)) ku kv
  have xy:x*(X*Y)=Z:=div_mul_cancel₀ _ hxy.ne'
  rw [xy,V_eq_moment _ _ _ (hZ.2.1 Z le_rfl),hZ.2.2.1,sub_self,mul_zero,mul_zero] at eq
  exact (mul_pos pg (pow_pos hxy _)).ne' eq

theorem common_estimate_unconditional {m:ℕ}{w:ℝ}(hw:0<w){a b:A}
  (ha:Common m a)(hb:Common m b):PairEstimate m w a b :=
    common_estimate_pos_only hw (fun _ _ p q=>positive_positive_estimate hw p q) ha hb
/-- Exact common-class answer, including strict enlargement, closure and the
source reciprocal-S inequality. No classical convolution theorem is an input. -/
theorem common_domain_theorem (m:ℕ):
  (∃a,Common m a ∧ ¬Pos m a) ∧
  (∀a b,Common m a→Common m b→Common m (prodA a b)) ∧
  ∀ (w:ℝ),0<w→∀a b,Common m a→Common m b→∃X Y Z:ℝ,
     SourceN m a w X ∧ SourceN m b w Y ∧ SourceN m (prodA a b) w Z ∧
     (w/(1+w))*Z≤((w/(1+w))*X)*((w/(1+w))*Y) := by
  refine ⟨strict_larger m,fun _ _ ha hb=>common_closed_unconditional ha hb,?_⟩
  intro w hw a b ha hb
  obtain ⟨X,Y,Z,hX,hY,hZ,h⟩:=common_estimate_unconditional hw ha hb
  refine ⟨X,Y,Z,hX,hY,hZ,?_⟩
  calc
    _ ≤ (w/(1+w))*((w/(1+w))*X*Y) := mul_le_mul_of_nonneg_left h (div_pos hw (by linarith)).le
    _ = _ := by ring
#print axioms common_domain_theorem
#print axioms positive_positive_estimate
#print axioms common_estimate_unconditional
#print axioms common_closed_unconditional
end
end RankTwo
