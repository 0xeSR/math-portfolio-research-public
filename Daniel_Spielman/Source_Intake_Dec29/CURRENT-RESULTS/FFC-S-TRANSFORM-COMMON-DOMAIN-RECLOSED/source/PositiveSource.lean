import RootedAudit
import MeanAndMixed

namespace RankTwo
open Finset
noncomputable section

/-- A nonnegative-rooted constructor always describes a genuine root list with
the first normalized coefficient equal to its arithmetic mean. -/
theorem pos_repr {k : ℕ} {a : A} (ha : Pos k a) :
    ∃ r : Fin (k+2) → ℝ, (∀ i, 0 ≤ r i) ∧
        (∀ z, fromCoeffs (k+2) a z = ∏ i, (z-r i)) ∧
        a 1 = (∑ i, r i)/((k:ℝ)+2) := by
  cases ha with
  | roots r hr => exact ⟨r,hr,rooted_as_product k r, by simp [rooted]⟩
  | two p hm hb he =>
    have hd : 2≤(k:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    obtain ⟨u,v,hu,hv,hfac⟩ := two_pos_roots hd hm hb he
    let r : Fin (k+2) → ℝ := Fin.cons u (Fin.cons v (fun _ => 0))
    have hsum : ((k:ℝ)+2)*p.1=u+v := by
      have h0 := hfac 0; have h1 := hfac 1
      unfold cut at h0 h1; linarith
    refine ⟨r,?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [r] using hu
      · refine Fin.cases ?_ (fun t => ?_) j
        · simpa [r] using hv
        · simp [r]
    · intro z
      rw [coeffs_actual,poly,hfac,Fin.prod_univ_succ,Fin.prod_univ_succ]
      simp [r]; ring
    · rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
      simp [r,coeff]
      apply (eq_div_iff (by positivity : (k:ℝ)+2≠0)).mpr
      linarith

private theorem log_prod_deriv {ι : Type*} (s : Finset ι) (r : ι → ℝ) (z : ℝ)
    (hn : ∀ i ∈ s, z-r i ≠ 0) :
    HasDerivAt (fun x : ℝ => ∏ i ∈ s, (x-r i))
      ((∏ i ∈ s, (z-r i))*(∑ i ∈ s, 1/(z-r i))) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const z (1:ℝ))
  | @insert i s hi ih =>
    have hn' : ∀ j∈s,z-r j≠0 := fun j hj => hn j (mem_insert_of_mem hj)
    have hni := hn i (mem_insert_self _ _)
    have hp := ((hasDerivAt_id z).sub_const (r i)).mul (ih hn')
    simp only [prod_insert hi, sum_insert hi]
    convert hp using 1 <;> simp only [id_eq] <;> field_simp [hni] <;> ring

/-- The rational logarithmic-derivative moment is the finite positive root sum,
not an assumed positive-polynomial inverse bound. -/
theorem trueMoment_as_sum {k : ℕ} {a : A} (r : Fin (k+2) → ℝ)
    (hf : ∀ z, fromCoeffs (k+2) a z=∏ i,(z-r i)) (z : ℝ) (ho : ∀ i, r i < z) :
    trueMoment k a z=(∑ i,r i/(z-r i))/((k:ℝ)+2) := by
  have hn : ∀ i ∈ (univ : Finset (Fin (k+2))),z-r i≠0 := fun i _ => (sub_pos.mpr (ho i)).ne'
  have hp : (∏ i, (z-r i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hn
  have dh := (log_prod_deriv univ r z hn).deriv
  have hsum : (∑ i:Fin (k+2),z*(1/(z-r i)))= (∑ i:Fin (k+2), r i/(z-r i))+((k:ℝ)+2) := by
    calc
      _ = ∑ i:Fin (k+2), (r i/(z-r i)+1) := by
        apply sum_congr rfl; intro i _
        field_simp [hn i (mem_univ _)]; ring
      _ = _ := by rw [sum_add_distrib]; simp
  rw [←mul_sum] at hsum
  unfold trueMoment
  rw [funext hf,dh]
  calc
    _ = (z*(∑ i,1/(z-r i)))/((k:ℝ)+2)-1 := by
      field_simp [hp,show (k:ℝ)+2≠0 by positivity] <;> ring
    _ = _ := by rw [hsum]; field_simp [show (k:ℝ)+2≠0 by positivity] <;> ring

-- This closed theorem expresses the needed Jensen bound for every existing
-- positive source level; existence is proved in a separate lemma.
theorem SourceN_mean {k : ℕ} {a : A} {w z : ℝ} (hw : 0<w)
    (ha : Pos k a) (hz : SourceN k a w z) : a 1 ≤ (w/(1+w))*z := by
  rcases hz with ⟨rfl,rfl⟩ | ⟨hz,hn,hlev,_⟩
  · simp [coeff]
  obtain ⟨r,hr,hf,hmean⟩ := pos_repr ha
  have ho : ∀ i,r i<z := by
    intro i; by_contra! hi
    have h := hn (r i) hi
    rw [hf] at h
    exact h (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _))
  have hlev' := (trueMoment_as_sum r hf z ho).symm.trans hlev
  have hh := FFCMean.mean_le_transform (d:=k+2) (by omega) r z w hr ho hw
      (by simpa using hlev')
  rw [hmean]
  simpa [div_mul_eq_mul_div] using hh

#print axioms pos_repr
#print axioms trueMoment_as_sum
#print axioms SourceN_mean
end
end RankTwo
