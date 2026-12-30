import SpielmanSymGEPPFinal
open MeasureTheory Set SmoothedGaussian Finset
open scoped ENNReal NNReal
namespace SymGEPPRecovery
noncomputable section

def largeEvent (n:ℕ):Set (Noise n):=
  {g | (∀ (k:ℕ)(hk:k < n)(r:Ix n),active k r→
      r≠bRow (⟨k,by omega⟩:Side n)→
      |trace (normalized g) k r (lCol ⟨k,by omega⟩)| <
      |trace (normalized g) k (bRow ⟨k,by omega⟩) (lCol ⟨k,by omega⟩)|) ∧
      (∃ r:Ix n,active n r ∧
        (∀ s:Ix n,active n s→|trace (normalized g) n s (lCol (Fin.last n))| ≤
          |trace (normalized g) n r (lCol (Fin.last n))|) ∧
        (1/3:ℝ)*(4/3)^n ≤ |trace (normalized g) n r (lCol (Fin.last n))|/(entryMax (normalized g):ℝ))}

theorem good_subset_large (n:ℕ):gaussianGood n⊆largeEvent n := by
  classical
  intro g hg
  refine ⟨fun k hk r hr hn=>normalized_prefix g hg k hk r hr hn,?_⟩
  let S:Finset (Ix n):=univ.filter (active n)
  have hs:S.Nonempty:=⟨bRow (Fin.last n),mem_filter.mpr ⟨mem_univ _,by simp [active,bRow]⟩⟩
  let f:=fun r:Ix n=>|trace (normalized g) n r (lCol (Fin.last n))|
  obtain ⟨r,hr,he⟩:=exists_mem_eq_sup' hs f
  have hmax:∀ s:Ix n,active n s→f s≤f r:=by
    intro s hs'
    rw [←he]
    exact le_sup' f (mem_filter.mpr ⟨mem_univ _,hs'⟩)
  exact ⟨r,(mem_filter.mp hr).2,hmax,actual_growth g hg r hmax⟩

/-- Actual independent Gaussian input noise, normalized symmetric zero mask,
unique legal partial pivots for n steps and an exponentially large legal
next pivot with probability at least three fourths. -/
theorem actual_symmetric_masked_growth (n:ℕ):
    (3/4:ℝ≥0∞) ≤ (isotropic (ι:=NoiseIdx n) 1) (largeEvent n) :=
  (gaussian_good_probability n).trans (measure_mono (good_subset_large n))

#print axioms actual_symmetric_masked_growth
end
end SymGEPPRecovery
