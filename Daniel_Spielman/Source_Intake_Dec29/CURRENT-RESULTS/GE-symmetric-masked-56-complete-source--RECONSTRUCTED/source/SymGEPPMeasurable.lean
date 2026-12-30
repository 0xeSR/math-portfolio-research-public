import SpielmanSymGEPPActual
open MeasureTheory Set SmoothedGaussian Finset
open scoped ENNReal NNReal
namespace SymGEPPRecovery
noncomputable section

private lemma noise_meas {n:ℕ} (i j : Ix n) :
    Measurable (fun g : Noise n => maskNoise g i j) := by
  have hc (p : NoiseIdx n) : Measurable (fun g : Noise n => g p) := by fun_prop
  cases i <;> cases j <;> simp only [maskNoise,crossNoise] <;>
    split_ifs <;> first | exact hc _ | exact measurable_const

private lemma normalized_meas {n:ℕ} (i j:Ix n) :
    Measurable (fun g:Noise n=>normalized g i j) := by
  simp only [normalized_model]
  exact measurable_const.add (measurable_const.mul (noise_meas i j))

private lemma trace_meas {n:ℕ} (k:ℕ) (i j:Ix n) :
    Measurable (fun g:Noise n=>trace (normalized g) k i j) := by
  induction k generalizing i j with
  | zero => exact normalized_meas i j
  | succ k ih =>
    by_cases h : k<n
    · simp only [trace,dif_pos h,step]
      exact (ih i j).sub (((ih i _).div (ih _ _)).mul (ih _ j))
    · simp only [trace,dif_neg h]
      exact ih i j

private lemma entry_meas {n:ℕ} : Measurable (fun g:Noise n=>(entryMax (normalized g):ℝ)) := by
  classical
  let f (g:Noise n) (p:Ix n×Ix n) := ‖normalized g p.1 p.2‖₊
  have h (S:Finset (Ix n×Ix n)) : Measurable (fun g:Noise n=> (S.sup (f g):ℝ≥0).val) := by
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const : Measurable (fun _ : Noise n => (0:ℝ)))
    | @insert a s ha ih=>
      simp only [Finset.sup_insert]
      change Measurable (fun g:Noise n=>max ((f g a):ℝ) ((s.sup (f g):ℝ≥0):ℝ))
      exact (normalized_meas a.1 a.2).norm.max ih
  exact h univ

/-- The countable/finite comparisons and the next-pivot large event are Borel. -/
theorem largeEvent_measurable (n:ℕ) : MeasurableSet (largeEvent n) := by
  classical
  have hprefix (k:ℕ) (hk:k<n) (r:Ix n) :
    MeasurableSet {g:Noise n | active k r → r≠bRow (⟨k,by omega⟩:Side n) →
      |trace (normalized g) k r (lCol ⟨k,by omega⟩)| <
      |trace (normalized g) k (bRow ⟨k,by omega⟩) (lCol ⟨k,by omega⟩)|} := by
    by_cases ha:active k r
    · by_cases hb:r=bRow (⟨k,by omega⟩:Side n)
      · simp [ha,hb]
      · simp [ha,hb]
        simpa only [measurableSet_setOf] using measurableSet_lt (trace_meas k r (lCol ⟨k,by omega⟩)).abs
          (trace_meas k (bRow ⟨k,by omega⟩) (lCol ⟨k,by omega⟩)).abs
    · simp [ha]
  have hmax (r s:Ix n) :
    MeasurableSet {g:Noise n | active n s →
      |trace (normalized g) n s (lCol (Fin.last n))| ≤
      |trace (normalized g) n r (lCol (Fin.last n))|} := by
    by_cases h:active n s
    · simpa [h] using measurableSet_le (trace_meas (n:=n) n s (lCol (Fin.last n))).abs
        (trace_meas n r (lCol (Fin.last n))).abs
    · simp [h]
  have hlarge (r:Ix n) : MeasurableSet {g:Noise n | (1/3:ℝ)*(4/3)^n ≤
      |trace (normalized g) n r (lCol (Fin.last n))|/(entryMax (normalized g):ℝ)} :=
    measurableSet_le measurable_const ((trace_meas n r (lCol (Fin.last n))).abs.div entry_meas)
  have hmain : largeEvent n =
    (⋂ k:ℕ, ⋂ hk:k<n, ⋂ r:Ix n, {g:Noise n | active k r → r≠bRow (⟨k,by omega⟩:Side n) →
      |trace (normalized g) k r (lCol ⟨k,by omega⟩)| <
      |trace (normalized g) k (bRow ⟨k,by omega⟩) (lCol ⟨k,by omega⟩)|}) ∩
    (⋃ r:Ix n, {g:Noise n | active n r} ∩
       (⋂ s:Ix n, {g:Noise n | active n s →
       |trace (normalized g) n s (lCol (Fin.last n))| ≤
       |trace (normalized g) n r (lCol (Fin.last n))|}) ∩
       {g:Noise n | (1/3:ℝ)*(4/3)^n ≤
       |trace (normalized g) n r (lCol (Fin.last n))|/(entryMax (normalized g):ℝ)}) := by
    ext g; simp [largeEvent, and_assoc]
  rw [hmain]
  exact (MeasurableSet.iInter (fun k=>MeasurableSet.iInter (fun hk=>MeasurableSet.iInter (hprefix k hk)))).inter
    (MeasurableSet.iUnion (fun r=>by
      have hc : MeasurableSet {g:Noise n | active n r} := by by_cases h:active n r <;> simp [h]
      exact (hc.inter (MeasurableSet.iInter (hmax r))).inter (hlarge r)))
#print axioms largeEvent_measurable
end
end SymGEPPRecovery
