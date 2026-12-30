module

public import Vu.StubbornBoxes
public import Vu.StubbornBoxNormalization
public import Vu.StubbornJitterCells

@[expose] public section

/-! Assemble continuous normalized coefficient-box probability estimates into
an integer rounded-net cardinality bound. This proves the counting bridge,
not the far-frequency probabilistic estimate itself. -/
namespace Vu.StubbornIntegerNetCount
open MeasureTheory Finset
open scoped ENNReal BigOperators
open Classical
open Vu.StubbornBoxes Vu.StubbornBoxNormalization Vu.StubbornJitterCells Vu.StubbornRoundingSlabs
noncomputable section

variable {n : ℕ}

def boxLo (m : ℕ) (q : Fin n → ℤ) : Fin n → ℝ :=
  fun i => (m:ℝ)*(q i:ℝ)-1/2

def densityEvent (A : Finset ℝ) (h b : ℝ) : Set (Fin n → ℝ) :=
  {z | ∃ t∈A, b ≤ smoothedDensity h z t}

def boxDensityEvent (m : ℕ) (q : Fin n → ℤ) (A : Finset ℝ) (h b : ℝ) : Set (Fin n → ℝ) :=
  intervalBox (boxLo m q) (fun i => boxLo m q i+m) ∩ densityEvent A h b

lemma densityEvent_measurable (A : Finset ℝ) (h b : ℝ) : MeasurableSet (densityEvent (n:=n) A h b) := by
  have heq : densityEvent (n:=n) A h b = ⋃ t ∈ (A:Set ℝ), {z | b≤smoothedDensity h z t} := by
    ext z
    simp [densityEvent]
  rw [heq]
  apply MeasurableSet.biUnion A.finite_toSet.countable
  intro t _
  apply measurableSet_le measurable_const
  apply Continuous.measurable
  unfold smoothedDensity cubeAvg X
  fun_prop

lemma boxDensityEvent_measurable (m : ℕ) (q : Fin n → ℤ) (A : Finset ℝ) (h b : ℝ) :
    MeasurableSet (boxDensityEvent m q A h b) :=
  (intervalBox_measurable _ _).inter (densityEvent_measurable _ _ _)

lemma actualGood_in_box (m : ℕ) (hm : 0<m) (y : Fin n → ℤ) (t a h : ℝ) :
    actualGood y t a h ⊆ intervalBox (boxLo m (boxIndex m y)) (fun i => boxLo m (boxIndex m y) i+m) := by
  intro z hz
  intro i _
  have hc := actualGood_cell y t a h hz i
  have hi := index_bounds m hm (y i)
  change boxLo m (boxIndex m y) i < z i ∧ z i ≤ boxLo m (boxIndex m y) i + m
  unfold boxLo boxIndex
  constructor <;> nlinarith [hc.1,hc.2,hi.1,hi.2]

lemma actualGood_in_density (y : Fin n → ℤ) (A : Finset ℝ) (t a h b p : ℝ)
    (ht : t∈A) (hh : 0<h) (ha : 0≤a) (hp : p≤cubeMass (fun s => |X (fun i => (y i:ℝ)) s-t|≤a))
    (hb : b ≤ (Real.exp (-((a+2*h)^2)/(2*h^2))/(Real.sqrt (2*Real.pi)*h))*(p/2)) :
    actualGood y t a h ⊆ densityEvent A h b := by
  intro z hz
  refine ⟨t,ht,?_⟩
  have hret := actualGood_retained y t a h z hz
  have hmass : p/2≤cubeMass (fun s => |X z s-t|≤a+2*h) := by linarith
  exact hb.trans ((mul_le_mul_of_nonneg_left hmass (by positivity)).trans
    (smoothedDensity_lower z t (a+2*h) h hh (by linarith)))

/-- Integer net count from an upper bound ε on normalized coefficient-box
probability of a large Gaussian-smoothed sign atom, uniform across the box
indices occupied by eligible y. Each y has a fixed chosen center t_y ∈ A.
The result is a concrete ENNReal count inequality with no probabilistic
independence assumptions beyond the normalized-box definition. -/
theorem integer_box_net_count (S : Finset (Fin n → ℤ)) (m : ℕ) (hm : 0<m)
    (C : ℝ) (hC : 0≤C) (A : Finset ℝ) (t : (Fin n → ℤ) → ℝ)
    (a h b p : ℝ) (ha : 0≤a) (hh : 0<h) (hp : 0<p)
    (hn : h^2=n) (ε : ℝ≥0∞)
    (hnorm : ∀ y∈S, ∑ i, (y i:ℝ)^2≤C*(m:ℝ)^2*n)
    (hcenters : ∀ y∈S, t y∈A)
    (hslab : ∀ y∈S, p≤cubeMass (fun s => |X (fun i => (y i:ℝ)) s-t y|≤a))
    (hthreshold : b≤(Real.exp (-((a+2*h)^2)/(2*h^2))/(Real.sqrt (2*Real.pi)*h))*(p/2))
    (hrare : ∀ q∈S.image (boxIndex m),
      Measure.pi (fun i => scaledInterval (ENNReal.ofReal (1/(m:ℝ))) (boxLo m q i) (boxLo m q i+m))
        (boxDensityEvent m q A h b) ≤ ε) :
    (S.card:ℝ≥0∞)*ENNReal.ofReal (7/8:ℝ) ≤
      ENNReal.ofReal ((8*Real.exp (2*C+2))^n)*(m:ℝ≥0∞)^n*ε := by
  let Q := S.image (boxIndex m)
  let F := fun q => S.filter (fun y => boxIndex m y=q)
  let c := ENNReal.ofReal (7/8:ℝ)
  have hn' : h^2=(Fintype.card (Fin n):ℝ) := by simpa using hn
  have hfiber : ∀ q∈Q, ((F q).card:ℝ≥0∞)*c≤(m:ℝ≥0∞)^n*ε := by
    intro q hq
    have hcontain : ∀ y∈F q, actualGood y (t y) a h ⊆ boxDensityEvent m q A h b := by
      intro y hy z hz
      obtain ⟨hyS,hyq⟩ := mem_filter.mp hy
      constructor
      · rw [← hyq]
        exact actualGood_in_box m hm y (t y) a h hz
      · exact actualGood_in_density y A (t y) a h b p (hcenters y hyS) hh ha (hslab y hyS) hthreshold hz
    have hcount := count_from_jitter (F q) t a h hh hn'
      (fun y hy => hp.trans_le (hslab y (mem_filter.mp hy).1)) (boxDensityEvent m q A h b) hcontain
    have hvol := volume_from_normalized_box (m:ℝ) (by exact_mod_cast hm) (boxLo m q)
      (boxDensityEvent m q A h b) (boxDensityEvent_measurable _ _ _ _ _) (fun _ hz => hz.1) ε (hrare q hq)
    simp only [Fintype.card_fin,ENNReal.ofReal_natCast] at hvol
    exact hcount.trans hvol
  have hQ : (Q.card:ℝ) ≤ (8*Real.exp (2*C+2))^n := box_count m hm C hC S hnorm
  have hQ' : (Q.card:ℝ≥0∞) ≤ ENNReal.ofReal ((8*Real.exp (2*C+2))^n) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hQ
  have hcard : S.card=∑ q ∈ Q,(F q).card :=
    card_eq_sum_card_fiberwise (fun y hy => mem_image_of_mem _ hy)
  calc
    (S.card:ℝ≥0∞)*c = ∑ q ∈ Q, ((F q).card:ℝ≥0∞)*c := by rw [hcard,Nat.cast_sum,sum_mul]
    _ ≤ ∑ _q ∈ Q, (m:ℝ≥0∞)^n*ε := sum_le_sum (fun q hq => hfiber q hq)
    _ = (Q.card:ℝ≥0∞)*((m:ℝ≥0∞)^n*ε) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((8*Real.exp (2*C+2))^n)*((m:ℝ≥0∞)^n*ε) := mul_le_mul_left hQ' _
    _ = _ := by rw [mul_assoc]

#print axioms integer_box_net_count
end
end Vu.StubbornIntegerNetCount
