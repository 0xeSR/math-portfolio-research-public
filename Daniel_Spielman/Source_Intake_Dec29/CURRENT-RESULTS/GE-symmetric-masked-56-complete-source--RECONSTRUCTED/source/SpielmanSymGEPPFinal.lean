import SpielmanSymGEPPMask

open MeasureTheory Set SmoothedGaussian BiconicSmoothed Finset
open scoped ENNReal NNReal
namespace SymGEPPRecovery
noncomputable section

def centerFlat (n:ℕ):E (Ix n×Ix n) :=
  WithLp.toLp 2 (fun p=>scale n*base p.1 p.2)

theorem center_normalized (n:ℕ):‖centerFlat n‖ ≤ 1 := by
  have hscale:0 < scale n:=by unfold scale;positivity
  have he (p:Ix n×Ix n):|(centerFlat n) p| ≤ 2*scale n:=by
    change |scale n*base p.1 p.2| ≤ _
    rw [abs_mul,abs_of_pos hscale,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (base_abs _ _) hscale.le
  have hs : ‖centerFlat n‖^2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _p:Ix n×Ix n,(2*scale n)^2:=by
        apply sum_le_sum;intro p _
        nlinarith [he p,sq_abs (centerFlat n p),abs_nonneg (centerFlat n p)]
      _=1:=by
        simp [Ix,Side,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,scale]
        field_simp
        ring
  nlinarith [norm_nonneg (centerFlat n)]

def gaussianGood (n:ℕ):Set (Noise n):={g|‖g‖ ≤ 4*(n+1:ℝ)}
theorem gaussianGood_measurable (n:ℕ):MeasurableSet (gaussianGood n) :=
  measurableSet_le continuous_norm.measurable measurable_const

theorem gaussian_good_probability (n:ℕ): (3/4:ℝ≥0∞) ≤ (isotropic (ι:=NoiseIdx n) 1) (gaussianGood n) := by
  let μ:=isotropic (ι:=NoiseIdx n) 1
  let B: Set (Noise n):=(gaussianGood n)ᶜ
  have hB:MeasurableSet B:=(gaussianGood_measurable n).compl
  let T:ℝ:=16*(n+1:ℝ)^2
  have hT:0 < T:=by dsimp [T];positivity
  have hs:B⊆{g:Noise n | ENNReal.ofReal T ≤ ENNReal.ofReal (‖g‖^2)}:=by
    intro g hg
    change ¬‖g‖ ≤ 4*(n+1:ℝ) at hg
    apply ENNReal.ofReal_le_ofReal
    dsimp [T]
    nlinarith [lt_of_not_ge hg,norm_nonneg g]
  have hm:Measurable (fun g:Noise n=>ENNReal.ofReal (‖g‖^2)):=by fun_prop
  have hmark:=meas_ge_le_lintegral_div (μ:=μ) hm.aemeasurable
    ((ne_of_gt (ENNReal.ofReal_pos.mpr hT))) ENNReal.ofReal_ne_top
  have hcard : (Fintype.card (NoiseIdx n):ℝ≥0∞)=ENNReal.ofReal ((n+1:ℝ)^2+2*(n+1:ℝ)) := by
    rw [←ENNReal.ofReal_natCast]
    congr 1
    simp [NoiseIdx,Ix,Side,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  have hmoment:(∫⁻ g:Noise n,ENNReal.ofReal (‖g‖^2) ∂μ)=
      ENNReal.ofReal ((n+1:ℝ)^2+2*(n+1:ℝ)):=by
    rw [frobenius_second_moment,ENNReal.coe_one,mul_one,hcard]
  have hb:μ B ≤ 1/4:=by
    apply (measure_mono hs).trans (hmark.trans _)
    rw [hmoment,←ENNReal.ofReal_div_of_pos hT]
    have hquarter : ENNReal.ofReal (1/4:ℝ)=(1/4:ℝ≥0∞) := by rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one];norm_num
    rw [←hquarter]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hT).2
    have hn:(0:ℝ)≤n:=Nat.cast_nonneg n
    dsimp [T]; nlinarith [hn]
  change (3/4:ℝ≥0∞) ≤ μ (gaussianGood n)
  have hc:μ Bᶜ=μ (gaussianGood n):=by simp [B]
  rw [←hc,measure_compl hB (measure_ne_top _ _),measure_univ]
  apply (ENNReal.le_sub_iff_add_le_right (measure_ne_top _ _) prob_le_one).2
  exact (add_le_add le_rfl hb).trans_eq (by rw [←ENNReal.add_div];norm_num; exact ENNReal.div_self (by norm_num) (by simp))

def entryMax {n:ℕ}(A:Mat n):ℝ≥0 :=
  (univ:Finset (Ix n×Ix n)).sup (fun p=>‖A p.1 p.2‖₊)

theorem normalized_max_upper {n:ℕ}(g:Noise n)(hg:g∈gaussianGood n):
    (entryMax (normalized g):ℝ) ≤ scale n*(9/4) := by
  have hpos:0 < scale n:=by unfold scale;positivity
  have hle : entryMax (normalized g) ≤ ⟨scale n*(9/4),by positivity⟩ := by
    apply Finset.sup_le
    intro p _
    change |normalized g p.1 p.2| ≤ scale n*(9/4)
    unfold normalized
    rw [abs_mul,abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left (raw_entry_bound g hg _ _) hpos.le
  exact hle

theorem normalized_max_pos {n:ℕ}(g:Noise n)(hg:g∈gaussianGood n):0 < (entryMax (normalized g):ℝ):=by
  have he : ‖normalized g (bRow (Fin.last n)) (lCol (Fin.last n))‖₊ ≤ entryMax (normalized g) :=
    le_sup (f:=fun p:Ix n×Ix n=>‖normalized g p.1 p.2‖₊) (mem_univ (bRow (Fin.last n),lCol (Fin.last n)))
  have hpos:0 < scale n:=by unfold scale;positivity
  have hp:0 < normalized g (bRow (Fin.last n)) (lCol (Fin.last n)):=by
    unfold normalized
    have hh:3/4 ≤ raw g (bRow (Fin.last n)) (lCol (Fin.last n)):=(raw_good g hg).last_pos _
    positivity
  exact lt_of_lt_of_le (by change 0 < |normalized g (bRow (Fin.last n)) (lCol (Fin.last n))|; simpa [abs_of_pos hp] using hp) he

/-- Every actual legal final-left pivot produces exponential relative growth;
    all previous pivots are uniquely forced by normalized_prefix. -/
theorem actual_growth {n:ℕ}(g:Noise n)(hg:g∈gaussianGood n)(r:Ix n)
    (hmax:∀ s:Ix n,active n s→|trace (normalized g) n s (lCol (Fin.last n))| ≤ |trace (normalized g) n r (lCol (Fin.last n))|):
    (1/3:ℝ)*(4/3)^n ≤ |trace (normalized g) n r (lCol (Fin.last n))|/(entryMax (normalized g):ℝ) := by
  have hm := normalized_max_pos g hg
  have hu := normalized_max_upper g hg
  have hh := (normalized_last_candidate g hg).trans (hmax (bRow (Fin.last n)) (by simp [active,bRow]))
  apply (le_div_iff₀ hm).2
  calc
    _ ≤ ((1/3:ℝ)*(4/3)^n)*(scale n*(9/4)):=mul_le_mul_of_nonneg_left hu (by positivity)
    _=scale n*((3/4:ℝ)*(4/3)^n):=by ring
    _ ≤ _:=hh

#print axioms center_normalized
#print axioms gaussian_good_probability
#print axioms actual_growth
end
end SymGEPPRecovery
