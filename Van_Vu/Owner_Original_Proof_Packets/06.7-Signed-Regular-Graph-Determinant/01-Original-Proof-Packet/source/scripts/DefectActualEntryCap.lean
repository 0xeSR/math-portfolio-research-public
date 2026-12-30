import scripts.DefectActualFourTerminalFactor
/-! Entrywise graph-compression stability. A row cap on a true old
compression near a tree matrix bounds the actual simultaneously deleted
compression, using only its exact finite resolvent equation. No entrywise
assumption on a new (not regular) graph is needed. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
namespace Vu.DefectActualEntryCap
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev M (I : Type*) := Matrix I I ℂ
theorem precondition (D K K₀ T C : M I) (hD : D=K+K*C*D)
    (hT : T*(1-K₀*C)=1) : D=T*K+(T*(K-K₀)*C)*D := by
  have h : (1-K₀*C)*D=K+(K-K₀)*C*D:=by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.sub_mul]
    exact (congrArg (fun X : M I=>X-K₀*C*D) hD).trans (by abel)
  have hw:=congrArg (T*·) h
  simpa only [Matrix.mul_add,←Matrix.mul_assoc,hT,Matrix.one_mul] using hw

omit [DecidableEq I] in
theorem mass_bound (D U Z : M I) (hD : D=U+Z*D) (i j : I) (a b : ℝ)
    (hu : ∀ k,‖U k j‖≤a) (hz : ∀ k l,‖Z k l‖≤b)
    (hsmall : (Fintype.card I:ℝ)*b≤1/2) :
    ‖D i j‖≤2*(Fintype.card I:ℝ)*a := by
  let S:=∑ k,‖D k j‖
  have hs : 0≤S:=Finset.sum_nonneg (fun k _=>norm_nonneg _)
  have row (k : I) : ‖D k j‖≤a+b*S := by
    have he:=congrArg (fun m : M I=>m k j) hD
    change D k j=U k j+∑l,Z k l*D l j at he
    rw [he]
    apply (norm_add_le _ _).trans
    apply add_le_add (hu _) ((norm_sum_le _ _).trans ?_)
    unfold S;rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun l _=>by rw [norm_mul];exact mul_le_mul_of_nonneg_right (hz _ _) (norm_nonneg _))
  have aug:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>row k)
  change S≤_ at aug
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_add] at aug
  have hh:=mul_le_mul_of_nonneg_right hsmall hs
  have hl : S≤2*(Fintype.card I:ℝ)*a:=by nlinarith only [aug,hh]
  exact (Finset.single_le_sum (fun k _=>norm_nonneg (D k j)) (Finset.mem_univ i)).trans hl

theorem actual_compression_cap (D K K₀ T C : M I) (hD : D=K+K*C*D) (hT : T*(1-K₀*C)=1)
    (a b : ℝ) (hu : ∀k j,‖(T*K) k j‖≤a) (hz : ∀k l,‖(T*(K-K₀)*C) k l‖≤b)
    (hsmall : (Fintype.card I:ℝ)*b≤1/2) (i j : I) :
    ‖D i j‖≤2*(Fintype.card I:ℝ)*a :=
  mass_bound D _ _ (precondition D K K₀ T C hD hT) i j a b (fun k=>hu k j) hz hsmall
#print axioms precondition
#print axioms mass_bound
#print axioms actual_compression_cap
end Vu.DefectActualEntryCap
