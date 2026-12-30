import LPProbability
namespace LPLine
open Set Finset MeasureTheory
open scoped NNReal ENNReal
noncomputable section
variable {I J : Type*} [Fintype I][Fintype J][DecidableEq I][DecidableEq J]

def minorMap (A:AMat I J) (U:Finset I) (V:Finset J) : (U→ℝ) →ₗ[ℝ] (V→ℝ) where
  toFun x := fun j=> ∑ i:U,A j i*x i
  map_add' x y := by ext j; simp [mul_add,Finset.sum_add_distrib]
  map_smul' t x := by ext j; simp [Finset.mul_sum,mul_left_comm]

def rankEvent (U:Finset I) (V:Finset J) : Set (Data I J) :=
  {d | ∃ x:U→ℝ, ∀ j:V, d.2.1 j=∑ i:U,d.1 j i*x i}

theorem rankEvent_measurable (U:Finset I) (V:Finset J) : MeasurableSet (rankEvent U V) := by
  let S : Set (Data I J×(U→ℝ)) := {z | ∀ j:V, z.1.2.1 j=∑ i:U,z.1.1 j i*z.2 i}
  apply exists_closed_measurable S
  rw [show S = ⋂ j:V,{z:Data I J×(U→ℝ) | z.1.2.1 j=∑ i:U,z.1.1 j i*z.2 i} by ext; simp [S]]
  exact isClosed_iInter fun j=>isClosed_eq (by fun_prop) (by fun_prop)

theorem rank_section (U:Finset I) (V:Finset J) (hc:U.card<V.card) (A:AMat I J)
    (b₀:LPLine.V J) (c:LPLine.V I) (v:ℝ≥0) (hv:v≠0) :
    coordinateGaussian v b₀ {b|(A,b,c)∈rankEvent U V}=0 := by
  let f := minorMap A U V
  have hproper : LinearMap.range f≠⊤ := by
    intro he
    have h := LinearMap.finrank_range_le f
    rw [he] at h
    simpa [Module.finrank_pi] using (not_le_of_gt hc) (by simpa [Module.finrank_pi] using h)
  obtain ⟨z,hz⟩ : ∃ z,z∉LinearMap.range f := by
    by_contra! h
    exact hproper (eq_top_iff.mpr fun z _=>h z)
  let w : J→ℝ := fun j => if h:j∈V then z ⟨j,h⟩ else 0
  have hw (j:V) : w j=z j := by simp [w,j.property]
  have ht := rawTube v hv b₀ w {b|(A,b,c)∈rankEvent U V}
    ((show Measurable (fun b:LPLine.V J=>(A,b,c)) by fun_prop) (rankEvent_measurable U V))
    0 0 (le_refl _) (by simp) (by
      intro b s t hst hs ht
      obtain ⟨x,hx⟩ := hs
      obtain ⟨y,hy⟩ := ht
      by_contra! hp
      apply hz
      apply ((LinearMap.range f).smul_mem_iff hp.ne').mp
      refine ⟨y-x,?_⟩
      rw [map_sub]
      ext j
      have h1 : b j+s*w j=f x j := hx j
      have h2 : b j+t*w j=f y j := hy j
      change f y j-f x j=(t-s)*z j
      rw [hw] at h1 h2
      linarith)
  exact le_antisymm (by simpa using ht) (zero_le _)

theorem rank_null (μ : Measure (AMat I J)) [IsProbabilityMeasure μ] (v : ℝ≥0) (hv : v≠0)
    (b₀ : LPLine.V J) (c₀ : LPLine.V I) (U:Finset I) (V:Finset J) (hc:U.card<V.card) :
    independentLaw μ v b₀ c₀ (rankEvent U V)=0 := by
  apply le_antisymm _ (zero_le _)
  apply prod_uniform μ ((coordinateGaussian v b₀).prod (coordinateGaussian v c₀)) _ (rankEvent_measurable U V);intro A
  rw [Measure.prod_apply_symm (measurable_prodMk_left (rankEvent_measurable U V))]
  apply (lintegral_mono (fun c=>(rank_section U V hc A b₀ c v hv).le)).trans_eq
  simp

#print axioms rank_null
end
end LPLine
