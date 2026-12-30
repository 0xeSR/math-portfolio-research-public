import C24RebuildFullRank
import C24RebuildAllNoise
import C24RebuildSortedCore
open MeasureTheory Set Matrix Filter
open scoped NNReal ENNReal Topology
namespace C24Recovered
open SmoothedGaussian
noncomputable section
theorem sorted_pair_all_noise (m n:ℕ) (hm:m≤n) (hn:0<n) (A:Matrix (Fin m) (Fin n) ℝ)
    (hF:(∑i,∑j,(A i j)^2)≤1)(σ:ℝ)(hσ:0<σ)(x:ℝ)(hx:1<x):
    (isotropic (ι:=Fin m×Fin n) (⟨σ^2,sq_nonneg σ⟩:ℝ≥0)).real (sortedPairGap A x)≤72171*(n:ℝ)^7*max 1 σ/(σ*Real.sqrt x):=by
  let v:ℝ≥0:=⟨σ^2,sq_nonneg σ⟩
  let μ:Measure (FlatRect m n):=isotropic v
  have hv:v≠0:=by intro h;have hh:=congrArg (fun z:ℝ≥0=>(z:ℝ)) h;change σ^2=0 at hh;nlinarith
  have hRank:=actual_full_rank hm v hv A
  rw [ae_iff] at hRank
  let Z:Set (FlatRect m n):={g|¬∀ i,0<singular (perturbRect A g) i}
  have hzero:μ.real Z=0:=by unfold Measure.real;change (μ Z).toReal=0;rw [show μ Z=0 from hRank,ENNReal.toReal_zero]
  have hd:(m+n+1:ℝ)≤3*(n:ℝ):=by
    have hmn:(m:ℝ)≤n:=by exact_mod_cast hm
    have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
    linarith
  have hp:=all_noise_from_embedding m n (actual_embedding m n) A hF σ hσ x hx
  change μ.real (sortedPairGap A x)≤_
  calc
    _≤μ.real (relativeSingularGap A x∪Z):=measureReal_mono (sorted_pair_subset A x (by linarith))
    _≤μ.real (relativeSingularGap A x)+μ.real Z:=measureReal_union_le _ _
    _=μ.real (relativeSingularGap A x):=by rw [hzero,add_zero]
    _≤33*(m+n+1:ℝ)^7*max 1 σ/(σ*Real.sqrt x):=hp
    _≤33*(3*(n:ℝ))^7*max 1 σ/(σ*Real.sqrt x):=by gcongr
    _=_:=by ring

theorem sorted_adjacent_all_noise (m n:ℕ) (hm:m≤n) (hn:0<n) (A:Matrix (Fin m) (Fin n) ℝ)
    (hF:(∑i,∑j,(A i j)^2)≤1)(σ:ℝ)(hσ:0<σ)(x:ℝ)(hx:1<x):
    (isotropic (ι:=Fin m×Fin n) (⟨σ^2,sq_nonneg σ⟩:ℝ≥0)).real (sortedAdjacentGap A x)≤72171*(n:ℝ)^7*max 1 σ/(σ*Real.sqrt x):=by
  exact (measureReal_mono (adjacent_subset_pair A x)).trans (sorted_pair_all_noise m n hm hn A hF σ hσ x hx)

#print axioms sorted_adjacent_all_noise
end
end C24Recovered
