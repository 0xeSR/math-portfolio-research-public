import SpielmanC24SpectrumRecovered
open MeasureTheory Set Matrix Filter
open scoped NNReal ENNReal Topology
namespace C24Recovered
open SmoothedGaussian
noncomputable section

def sortedIndex (m:ℕ):Fin m≃Fin m :=
  (finCongr (Fintype.card_fin m).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

def sortedSingular {m n:ℕ} (B:Matrix (Fin m) (Fin n) ℝ) (i:Fin m):ℝ :=
  Real.sqrt ((gram_psd B).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i))

theorem sortedSingular_eq {m n:ℕ} (B:Matrix (Fin m) (Fin n) ℝ) (i:Fin m):
    sortedSingular B i=singular B (sortedIndex m i):=by
  unfold sortedSingular singular Matrix.IsHermitian.eigenvalues sortedIndex
  simp

theorem sortedSingular_antitone {m n:ℕ} (B:Matrix (Fin m) (Fin n) ℝ):Antitone (sortedSingular B):=by
  intro i j hij;unfold sortedSingular;apply Real.sqrt_le_sqrt
  apply (gram_psd B).isHermitian.eigenvalues₀_antitone
  change i.val≤j.val
  exact hij

def sortedPairGap {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℝ) (x:ℝ):Set (FlatRect m n):=
  {g | ∃ i j:Fin m,i<j ∧ (sortedSingular (perturbRect A g) i-sortedSingular (perturbRect A g) j)/sortedSingular (perturbRect A g) j≤1/x}
def sortedAdjacentGap {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℝ) (x:ℝ):Set (FlatRect m n):=
  {g | ∃ i j:Fin m,i.val+1=j.val ∧ (sortedSingular (perturbRect A g) i-sortedSingular (perturbRect A g) j)/sortedSingular (perturbRect A g) j≤1/x}

theorem adjacent_subset_pair {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℝ) (x:ℝ):sortedAdjacentGap A x⊆sortedPairGap A x:=by
  intro g hg;obtain ⟨i,j,hij,h⟩:=hg
  exact ⟨i,j,by change i.val<j.val;omega,h⟩

theorem sorted_pair_subset {m n:ℕ} (A:Matrix (Fin m) (Fin n) ℝ) (x:ℝ) (hx:0<x) :
    sortedPairGap A x⊆relativeSingularGap A x ∪ {g | ¬∀ i,0<singular (perturbRect A g) i}:=by
  intro g hg
  by_cases hp:∀ i,0<singular (perturbRect A g) i
  · left
    obtain ⟨i,j,hij,hgap⟩:=hg
    let B:=perturbRect A g
    have hs:=sortedSingular_antitone B hij.le
    have hpos : 0<sortedSingular B j := by rw [sortedSingular_eq];exact hp _
    have hineq:= (div_le_iff₀ hpos).1 hgap
    refine ⟨sortedIndex m j,sortedIndex m i,?_,hp _,?_,?_⟩
    · exact fun he=>hij.ne' ((sortedIndex m).injective he)
    · simpa only [sortedSingular_eq] using hs
    · rw [←sortedSingular_eq,←sortedSingular_eq];calc
        _≤1/x*sortedSingular B j:=hineq
        _=_:=by ring
  · exact Or.inr hp

theorem sorted_box_subset (σ:ℝ) (hσ:0<σ):matrixBox σ⊆sortedAdjacentGap (0:Matrix (Fin 2) (Fin 2) ℝ) 2:=by
  intro g hg
  have h0:=singular_box_bound σ hσ g hg (sortedIndex 2 0)
  have h1:=singular_box_bound σ hσ g hg (sortedIndex 2 1)
  rw [←sortedSingular_eq] at h0 h1
  refine ⟨0,1,by decide,?_⟩
  apply (div_le_iff₀ (by linarith [h1.1] : 0<sortedSingular (perturbRect 0 g) 1)).2
  norm_num;linarith [h0.2,h1.1]

theorem sorted_literal_unrestricted_disproof :
    ¬∃ C k:ℝ,0<C ∧ 0<k ∧ ∀ σ:ℝ,0<σ→
      (isotropic (ι:=Fin 2×Fin 2) (⟨σ^2,sq_nonneg σ⟩:ℝ≥0)).real
      (sortedAdjacentGap (0:Matrix (Fin 2) (Fin 2) ℝ) 2)≤C*σ^(-k):=by
  rintro ⟨C,k,hC,hk,h⟩
  have hlim : Tendsto (fun σ:ℝ=>C*σ^(-k)) atTop (𝓝 0):=by simpa using (tendsto_const_nhds (x:=C)).mul (tendsto_rpow_neg_atTop hk)
  have hEvent:∀ᶠ σ:ℝ in atTop,C*σ^(-k)<boxMass.toReal:=hlim.eventually (Iio_mem_nhds box_mass_pos)
  obtain ⟨σ,hσ,hh⟩:=((eventually_gt_atTop (0:ℝ)).and hEvent).exists
  have hl:boxMass.toReal≤(isotropic (ι:=Fin 2×Fin 2) (⟨σ^2,sq_nonneg σ⟩:ℝ≥0)).real (sortedAdjacentGap (0:Matrix (Fin 2) (Fin 2) ℝ) 2):=by
    have hm:=measureReal_mono (μ:=isotropic (ι:=Fin 2×Fin 2) (⟨σ^2,sq_nonneg σ⟩:ℝ≥0)) (sorted_box_subset σ hσ)
    simpa only [Measure.real,box_mass σ hσ] using hm
  exact (not_lt_of_ge (hl.trans (h σ hσ))) hh

#print axioms sortedSingular_antitone
#print axioms sorted_pair_subset
#print axioms sorted_literal_unrestricted_disproof
end
end C24Recovered
