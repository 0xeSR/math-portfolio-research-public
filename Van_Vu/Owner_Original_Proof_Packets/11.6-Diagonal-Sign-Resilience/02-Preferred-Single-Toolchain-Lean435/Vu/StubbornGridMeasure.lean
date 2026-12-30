module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Vu.PortSupport

@[expose] public section

/-!
Measurable partition of R^k into half-open grid cells indexed by Z^k,
exact cell volume, and nonnegative integral upper bound by summing
cellwise majorants. This closes the measure-theoretic lattice-cell passage
used in the signed far-frequency high moment.
-/
namespace Vu.StubbornGridMeasure
open Set MeasureTheory
open scoped ENNReal
noncomputable section

def gridCell {k : ℕ} (h : ℝ) (t : Fin k → ℤ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ (fun i => Ico (h*(t i:ℝ)-h/2) (h*(t i:ℝ)+h/2))

def gridIndex {k : ℕ} (h : ℝ) (x : Fin k → ℝ) : Fin k → ℤ :=
  fun i => ⌊x i/h + 1/2⌋

theorem gridCell_measurable {k : ℕ} (h : ℝ) (t : Fin k → ℤ) :
    MeasurableSet (gridCell h t) := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem mem_selected_gridCell {k : ℕ} (h : ℝ) (hh : 0 < h) (x : Fin k → ℝ) :
    x ∈ gridCell h (gridIndex h x) := by
  intro i _
  change h*((gridIndex h x i : ℤ):ℝ)-h/2 ≤ x i ∧
    x i < h*((gridIndex h x i : ℤ):ℝ)+h/2
  unfold gridIndex
  have hl : (⌊x i/h+1/2⌋ : ℝ) ≤ x i/h+1/2 := Int.floor_le _
  have hu : x i/h+1/2 < (⌊x i/h+1/2⌋ : ℝ)+1 := Int.lt_floor_add_one _
  have h1 : (⌊x i/h+1/2⌋ : ℝ)-1/2 ≤ x i/h := by linarith
  have h2 : x i/h < (⌊x i/h+1/2⌋ : ℝ)+1/2 := by linarith
  have h1' := (le_div_iff₀ hh).mp h1
  have h2' := (div_lt_iff₀ hh).mp h2
  constructor <;> nlinarith

theorem gridCell_union {k : ℕ} (h : ℝ) (hh : 0<h) :
    (⋃ t : Fin k → ℤ, gridCell h t) = Set.univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    exact mem_iUnion.mpr ⟨gridIndex h x,mem_selected_gridCell h hh x⟩

theorem gridCell_disjoint {k : ℕ} (h : ℝ) (hh : 0<h) :
    Pairwise (fun t u : Fin k → ℤ => Disjoint (gridCell h t) (gridCell h u)) := by
  intro t u hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hne
  funext i
  have ht := hx i (Set.mem_univ i)
  have hu := hy i (Set.mem_univ i)
  have htu : (t i : ℝ) < (u i : ℝ)+1 := by
    apply (mul_lt_mul_iff_of_pos_right hh).mp
    nlinarith [ht.1,hu.2]
  have hut : (u i : ℝ) < (t i : ℝ)+1 := by
    apply (mul_lt_mul_iff_of_pos_right hh).mp
    nlinarith [hu.1,ht.2]
  have htu' : t i < u i+1 := by exact_mod_cast htu
  have hut' : u i < t i+1 := by exact_mod_cast hut
  omega

theorem gridCell_volume {k : ℕ} (h : ℝ) (hh : 0<h) (t : Fin k → ℤ) :
    volume (gridCell h t) = ENNReal.ofReal (h^k) := by
  rw [gridCell, Real.volume_pi_Ico]
  have he (i : Fin k) : (h*(t i:ℝ)+h/2)-(h*(t i:ℝ)-h/2) = h := by ring
  simp_rw [he]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hh.le]

theorem mem_gridCell_abs_error {k : ℕ} (h : ℝ) (_hh : 0<h)
    (t : Fin k → ℤ) (x : Fin k → ℝ) (hx : x∈gridCell h t) :
    ∀ i, |x i-h*(t i:ℝ)| ≤ h/2 := by
  intro i
  have hi := hx i (Set.mem_univ i)
  apply abs_le.mpr
  constructor <;> linarith [hi.1, hi.2]

theorem grid_lintegral_bound {k : ℕ} (h : ℝ) (hh : 0<h)
    (F : (Fin k → ℝ) → ℝ≥0∞) (B : (Fin k → ℤ) → ℝ≥0∞)
    (hB : ∀ t x, x ∈ gridCell h t → F x ≤ B t) :
    (∫⁻ x, F x) ≤ ∑' t : Fin k → ℤ, B t * ENNReal.ofReal (h^k) := by
  classical
  calc
    _ = ∫⁻ x in ⋃ t : Fin k → ℤ, gridCell h t, F x := by
      rw [gridCell_union h hh, Measure.restrict_univ]
    _ = ∑' t : Fin k → ℤ, ∫⁻ x in gridCell h t, F x :=
      lintegral_iUnion (gridCell_measurable h) (gridCell_disjoint h hh) F
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro t
      calc
        _ ≤ ∫⁻ _x in gridCell h t, B t := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (gridCell_measurable h t)] with x hx
          exact hB t x hx
        _ = _ := by
          rw [lintegral_const, Measure.restrict_apply_univ, gridCell_volume h hh t]

#print axioms gridCell_union
#print axioms gridCell_disjoint
#print axioms gridCell_volume
#print axioms grid_lintegral_bound
end
end Vu.StubbornGridMeasure
