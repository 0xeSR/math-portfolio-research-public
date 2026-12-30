import SymGEPPRebuildRank
import SymGEPPRebuildCompletion
open MeasureTheory Set SmoothedGaussian
open scoped ENNReal NNReal
namespace SymGEPPRecovery
noncomputable section

def fullLargeEvent (n:ℕ) : Set (Noise n) := largeEvent n ∩ {g | Matrix.det (normalized g:Matrix (Ix n) (Ix n) ℝ)≠0}

theorem fullLarge_mass (n:ℕ) : (3/4:ℝ≥0∞)≤ isotropic (ι:=NoiseIdx n) 1 (fullLargeEvent n) := by
  have hnull : isotropic (ι:=NoiseIdx n) 1 ({g : Noise n | Matrix.det (normalized g:Matrix (Ix n) (Ix n) ℝ)≠0}ᶜ)=0 := by
    rw [show ({g : Noise n | Matrix.det (normalized g:Matrix (Ix n) (Ix n) ℝ)≠0}ᶜ)={g:Noise n|Matrix.det (normalized g:Matrix (Ix n) (Ix n) ℝ)=0} by ext g; simp]
    exact normalized_det_null n
  unfold fullLargeEvent
  rw [measure_inter_conull hnull]
  exact actual_symmetric_masked_growth n

/-- Full-rank, actual normalized symmetric zero-mask Gaussian probability and
    complete successful ordinary partial pivots after the exponentially large step. -/
theorem reconstructed_actual_symmetric_masked_full_GEPP (n:ℕ) :
    ‖centerFlat n‖≤1 ∧ (3/4:ℝ≥0∞)≤ isotropic (ι:=NoiseIdx n) 1 (fullLargeEvent n) ∧
    ∀ g∈fullLargeEvent n,
    ∃ r:Ix n,active n r ∧ (∀ s:Ix n,active n s→|trace (normalized g) n s (lCol (Fin.last n))| ≤ |trace (normalized g) n r (lCol (Fin.last n))|) ∧
      (1/3:ℝ)*(4/3)^n≤|trace (normalized g) n r (lCol (Fin.last n))|/(entryMax (normalized g):ℝ) ∧
      trace (normalized g) n r (lCol (Fin.last n))≠0 ∧
      (∀ L:List (Ix n), L.Nodup→L.toFinset=(actCols n n).erase (lCol (Fin.last n))→
        Complete (step (trace (normalized g) n) r (lCol (Fin.last n))) ((actRows n n).erase r) L) := by
  exact ⟨center_normalized n,fullLarge_mass n,fun g hg=>actual_complete_large g hg.1 hg.2⟩

theorem normalized_det_measurable (n:ℕ) : Measurable (fun g:Noise n=>Matrix.det (normalized g:Matrix (Ix n) (Ix n) ℝ)) := by
  apply Continuous.measurable; apply Continuous.matrix_det
  apply continuous_pi;intro i;apply continuous_pi;intro j
  unfold normalized raw
  have hh : Continuous (fun g:Noise n=>maskNoise g i j) := by
    have hc (p:NoiseIdx n):Continuous (fun g:Noise n=>g p):=by fun_prop
    cases i <;> cases j <;> simp only [maskNoise,crossNoise] <;> split_ifs <;> first | exact hc _ | exact continuous_const
  exact continuous_const.mul (continuous_const.add (continuous_const.mul hh))

theorem fullLargeEvent_measurable (n:ℕ) : MeasurableSet (fullLargeEvent n) := by
  have h : MeasurableSet {g:Noise n|Matrix.det (normalized g:Matrix (Ix n) (Ix n) ℝ)=0} := measurableSet_eq_fun (normalized_det_measurable n) measurable_const
  unfold fullLargeEvent
  apply (largeEvent_measurable n).inter
  change MeasurableSet ({g:Noise n|Matrix.det (normalized g:Matrix (Ix n) (Ix n) ℝ)=0}ᶜ)
  exact h.compl

theorem any_tie_completed {n:ℕ} (g:Noise n) (hg:g∈fullLargeEvent n) (r:Ix n) (hr:active n r)
    (hm:∀ s:Ix n,active n s→|trace (normalized g) n s (lCol (Fin.last n))| ≤ |trace (normalized g) n r (lCol (Fin.last n))|) :
    (1/3:ℝ)*(4/3)^n≤|trace (normalized g) n r (lCol (Fin.last n))|/(entryMax (normalized g):ℝ) ∧
    trace (normalized g) n r (lCol (Fin.last n))≠0 ∧
    (∀ L:List (Ix n), L.Nodup→L.toFinset=(actCols n n).erase (lCol (Fin.last n))→
      Complete (step (trace (normalized g) n) r (lCol (Fin.last n))) ((actRows n n).erase r) L) := by
  have hd:=hg.2
  obtain ⟨hpref,r0,hr0,hm0,hl⟩ := hg.1
  have hl' := hl.trans (div_le_div_of_nonneg_right (hm r0 hr0) (NNReal.coe_nonneg _))
  have h := prefix_independent (normalized g) hd hpref n le_rfl
  have hr' : r∈actRows n n := by simpa [actRows] using hr
  have hc : lCol (Fin.last n)∈actCols n n := by simp [actCols,colActive,lCol]
  have hmax : ∀ s∈actRows n n,|trace (normalized g) n s (lCol (Fin.last n))| ≤ |trace (normalized g) n r (lCol (Fin.last n))|:=by intro s hs;exact hm s (by simpa [actRows] using hs)
  have hp := maximizing_nonzero h hc hmax
  have hnext := independent_pivot h hr' hc hp
  refine ⟨hl',hp,?_⟩
  intro L hL hset
  apply complete_from_independent L hL
  rwa [hset]

#print axioms fullLargeEvent_measurable
#print axioms any_tie_completed

#print axioms reconstructed_actual_symmetric_masked_full_GEPP
end
end SymGEPPRecovery
