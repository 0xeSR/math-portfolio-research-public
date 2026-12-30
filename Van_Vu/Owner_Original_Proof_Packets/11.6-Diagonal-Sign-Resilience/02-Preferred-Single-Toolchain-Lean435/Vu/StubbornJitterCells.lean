module

public import Vu.StubbornJitterVolume
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Vu.PortSupport

@[expose] public section

/-! Positive good-jitter volumes for different integer vectors occupy
pairwise disjoint half-open cells. This supplies the counting step used
to transfer continuous coefficient-box estimates to integer nets. -/
namespace Vu.StubbornJitterCells
open MeasureTheory Finset
open scoped ENNReal BigOperators
open Classical
open Vu.StubbornRoundingSlabs Vu.StubbornJitterVolume
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def halfCube : Set (ι → ℝ) := Set.univ.pi (fun _ => Set.Ioc (-(1/2):ℝ) (1/2))

lemma halfCube_measurable : MeasurableSet (halfCube : Set (ι → ℝ)) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

lemma halfCube_subset : (halfCube : Set (ι → ℝ)) ⊆ jitterCube := by
  rw [jitterCube_eq]
  intro x hx
  exact fun i hi => Set.Ioc_subset_Icc_self (hx i hi)

lemma halfCube_volume : volume (halfCube : Set (ι → ℝ))=1 := by
  rw [halfCube, volume_pi, Measure.pi_pi]
  norm_num [Real.volume_Ioc]

lemma boundary_null : volume ((jitterCube : Set (ι → ℝ)) \ halfCube)=0 := by
  rw [measure_diff halfCube_subset halfCube_measurable.nullMeasurableSet (by rw [halfCube_volume]; norm_num),
    jitterCube_volume, halfCube_volume]
  simp

lemma trim_good_volume (G : Set (ι → ℝ)) (hG : G⊆jitterCube) :
    volume (G∩halfCube) = volume G := by
  have hsub : G\halfCube ⊆ (jitterCube : Set (ι → ℝ))\halfCube := fun _ h => ⟨hG h.1,h.2⟩
  have hdiff : volume (G\halfCube)=0 := measure_mono_null hsub boundary_null
  have he := measure_inter_add_diff (μ := (volume : Measure (ι → ℝ))) G halfCube_measurable
  simpa [hdiff] using he

def translateBack (y : ι → ℤ) (z : ι → ℝ) : ι → ℝ := fun i => z i-(y i:ℝ)

theorem translateBack_preserving (y : ι → ℤ) : MeasurePreserving (translateBack y) volume volume := by
  unfold translateBack
  exact volume_preserving_pi (f := fun i (x : ℝ) => x-(y i:ℝ))
    (fun i => measurePreserving_sub_right (volume : Measure ℝ) (y i:ℝ))

def actualGood (y : ι → ℤ) (t a h : ℝ) : Set (ι → ℝ) :=
  translateBack y ⁻¹' (goodJitter (fun i => (y i:ℝ)) t a h ∩ halfCube)

lemma actualGood_measurable (y : ι → ℤ) (t a h : ℝ) : MeasurableSet (actualGood y t a h) := by
  apply MeasurableSet.preimage _ (translateBack_preserving y).measurable
  apply MeasurableSet.inter _ halfCube_measurable
  exact jitterCube_measurable.inter (measurableSet_le measurable_const
    (jitter_mass_measurable (fun i => (y i:ℝ)) t (a+2*h)))

theorem actualGood_volume (y : ι → ℤ) (t a h : ℝ) (hh : 0<h)
    (hn : h^2=(Fintype.card ι:ℝ))
    (hp : 0<cubeMass (fun b => |X (fun i => (y i:ℝ)) b-t|≤a)) :
    ENNReal.ofReal (7/8:ℝ)≤volume (actualGood y t a h) := by
  have hM : MeasurableSet (goodJitter (fun i => (y i:ℝ)) t a h ∩ halfCube) :=
    (jitterCube_measurable.inter (measurableSet_le measurable_const
      (jitter_mass_measurable (fun i => (y i:ℝ)) t (a+2*h)))).inter halfCube_measurable
  unfold actualGood
  rw [(translateBack_preserving y).measure_preimage hM.nullMeasurableSet, trim_good_volume _ (fun _ h => h.1)]
  exact jitter_good_volume _ _ _ _ hh hn hp

lemma actualGood_cell (y : ι → ℤ) (t a h : ℝ) {z : ι → ℝ}
    (hz : z∈actualGood y t a h) (i : ι) : -(1/2:ℝ)<z i-(y i:ℝ) ∧ z i-(y i:ℝ)≤1/2 := by
  exact hz.2 i (Set.mem_univ i)

lemma actualGood_disjoint {y y' : ι → ℤ} (hne : y≠y') (t t' a h : ℝ) :
    Disjoint (actualGood y t a h) (actualGood y' t' a h) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  apply hne
  funext i
  have h1 := actualGood_cell y t a h hz i
  have h2 := actualGood_cell y' t' a h hz' i
  have hi : (y i:ℝ)<(y' i:ℝ)+1 := by linarith [h1.1,h2.2]
  have hi' : (y' i:ℝ)<(y i:ℝ)+1 := by linarith [h2.1,h1.2]
  have hI : y i<y' i+1 := by exact_mod_cast hi
  have hI' : y' i<y i+1 := by exact_mod_cast hi'
  omega

/-- Finite integer coefficient count from good jitter volumes. E is any
set containing each relevant good translated jitter region. -/
theorem count_from_jitter (S : Finset (ι → ℤ)) (t : (ι → ℤ) → ℝ) (a h : ℝ)
    (hh : 0<h) (hn : h^2=(Fintype.card ι:ℝ))
    (hp : ∀ y∈S, 0<cubeMass (fun b => |X (fun i => (y i:ℝ)) b-t y|≤a))
    (E : Set (ι → ℝ)) (hE : ∀ y∈S, actualGood y (t y) a h⊆E) :
    (S.card:ℝ≥0∞)*ENNReal.ofReal (7/8:ℝ) ≤ volume E := by
  have hd : (S : Set (ι → ℤ)).PairwiseDisjoint (fun y => actualGood y (t y) a h) := by
    intro y _ y' _ hne
    exact actualGood_disjoint hne _ _ _ _
  calc
    _ = ∑ _y ∈ S, ENNReal.ofReal (7/8:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ y ∈ S, volume (actualGood y (t y) a h) :=
      sum_le_sum (fun y hy => actualGood_volume _ _ _ _ hh hn (hp y hy))
    _ = volume (⋃ y ∈ S, actualGood y (t y) a h) :=
      (measure_biUnion_finset hd (fun y _ => actualGood_measurable _ _ _ _)).symm
    _ ≤ volume E := by
      apply measure_mono
      intro z hz
      obtain ⟨y,hy,hz⟩ := Set.mem_iUnion₂.mp hz
      exact hE y hy hz

lemma actualGood_retained (y : ι → ℤ) (t a h : ℝ) (z : ι → ℝ)
    (hz : z∈actualGood y t a h) :
    cubeMass (fun b => |X (fun i => (y i:ℝ)) b-t|≤a)/2 ≤
      cubeMass (fun b => |X z b-t|≤a+2*h) := by
  have hh := hz.1.2
  have heq : (fun i => (y i:ℝ) + translateBack y z i) = z := by
    funext i
    unfold translateBack
    ring
  rwa [heq] at hh

/-- Recenter a finite sign slab at an integer, at cost of one unit of radius. -/
theorem integer_recenter (v : ι → ℝ) (t a : ℝ) :
    ∃ c : ℤ, |(c:ℝ)-t|≤1 ∧
      cubeMass (fun b => |X v b-t|≤a)≤cubeMass (fun b => |X v b-(c:ℝ)|≤a+1) := by
  let c := ⌊t⌋
  have hc := Int.floor_le t
  have hc' := Int.lt_floor_add_one t
  have hd : |(c:ℝ)-t|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨c,hd,?_⟩
  apply cubeMass_mono
  intro b hb
  have ht := abs_sub_le (X v b) t (c:ℝ)
  rw [abs_sub_comm t (c:ℝ)] at ht
  linarith

/-- Gaussian smoothing at variance h², finite sign law. -/
def smoothedDensity (h : ℝ) (z : ι → ℝ) (t : ℝ) : ℝ :=
  (1/(Real.sqrt (2*Real.pi)*h)) * cubeAvg (fun b => Real.exp (-((X z b-t)^2)/(2*h^2)))

theorem smoothedDensity_lower (z : ι → ℝ) (t a h : ℝ) (hh : 0<h) (ha : 0≤a) :
    (Real.exp (-(a^2)/(2*h^2))/(Real.sqrt (2*Real.pi)*h))*cubeMass (fun b => |X z b-t|≤a) ≤
      smoothedDensity h z t := by
  unfold smoothedDensity cubeMass
  rw [div_eq_mul_inv, mul_comm (Real.exp (-(a^2)/(2*h^2))),mul_assoc, ← cubeAvg_const_mul]
  simp only [one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply cubeAvg_mono
  intro b
  by_cases hb : |X z b-t|≤a
  · simp only [hb, if_true, mul_one]
    apply Real.exp_le_exp.mpr
    have hs := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
    exact div_le_div_of_nonneg_right (neg_le_neg hs) (by positivity)
  · simp [hb,Real.exp_nonneg]

#print axioms actualGood_volume
#print axioms count_from_jitter
#print axioms integer_recenter
#print axioms smoothedDensity_lower
end
end Vu.StubbornJitterCells
