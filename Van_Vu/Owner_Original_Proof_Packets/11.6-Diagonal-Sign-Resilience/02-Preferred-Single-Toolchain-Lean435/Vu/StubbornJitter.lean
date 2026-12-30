module

public import Vu.StubbornRoundingSlabs
public import Vu.PortSupport

@[expose] public section

/-! Finite sign-reflection control for continuous jitter. For each fixed
jitter e in a half-unit cube, at least 7/8 of its sign reflections retain a
large interval. The final continuous reflection-volume invariance is
separate; no continuous variance calculation is required here. -/
namespace Vu.StubbornJitter

open Finset
open scoped BigOperators
open Classical
open Vu.StubbornRounding Vu.StubbornRoundingSlabs
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma floor_half : ⌊(1/2:ℝ)⌋ = 0 := by
  apply Int.floor_eq_iff.mpr
  norm_num

lemma weight_half (b : Bool) : weight (1/2) b = 1/2 := by
  cases b <;> norm_num [weight,Int.fract,floor_half]

lemma error_half (b : Bool) : error (1/2) b = (1/2)*sgn b := by
  cases b <;> norm_num [error,rounded,floor_half,sgn]

lemma expect_half_cubeAvg (f : (ι → Bool) → ℝ) :
    StubbornRounding.expect (fun _ : ι => 1/2) f = cubeAvg f := by
  unfold StubbornRounding.expect productWeight cubeAvg
  simp_rw [weight_half, prod_const, card_univ]
  rw [← mul_sum, div_pow, one_pow, one_div_mul_eq_div]

lemma cubeAvg_comm (f : (ι → Bool) → (ι → Bool) → ℝ) :
    cubeAvg (fun b => cubeAvg (f b)) = cubeAvg (fun r => cubeAvg (fun b => f b r)) := by
  unfold cubeAvg
  simp_rw [← sum_div]
  rw [sum_comm]

lemma cubeMass_markov (f : (ι → Bool) → ℝ) (hf : ∀ b, 0≤f b) (a : ℝ) (ha : 0<a) :
    cubeMass (fun b => a<f b) ≤ cubeAvg f/a := by
  unfold cubeMass
  rw [← expect_half_cubeAvg, ← expect_half_cubeAvg f]
  exact eventProb_markov (fun _ : ι => 1/2) f hf a ha

def reflect (e : ι → ℝ) (r : ι → Bool) : ι → ℝ := fun i => sgn (r i)*e i

/-- For fixed |e_i|≤1/2, uniform signs on its reflected coordinates give
Chebyshev tail ≤1/16 at radius 2h, h²=n. -/
theorem reflected_tail (e : ι → ℝ) (he : ∀ i, |e i|≤1/2) (h : ℝ) (hh : 0<h)
    (hn : h^2=(Fintype.card ι : ℝ)) (b : ι → Bool) :
    cubeMass (fun r => 2*h < |X (reflect e r) b|) ≤ 1/16 := by
  let c : ι → ℝ := fun i => 2*sgn (b i)*e i
  have hX : ∀ r, X (reflect e r) b = ∑ i, c i * error (1/2) (r i) := by
    intro r
    unfold X
    apply sum_congr rfl
    intro i _
    rw [error_half]
    dsimp [c,reflect]
    ring
  unfold cubeMass
  rw [← expect_half_cubeAvg]
  simp_rw [hX]
  have htail := rounding_tail (fun _ : ι => 1/2) c (2*h) (by positivity)
  have hs : (∑ i, (c i)^2)≤(Fintype.card ι : ℝ) := by
    calc
      _ ≤ ∑ _i : ι, (1:ℝ) := by
        apply sum_le_sum
        intro i _
        have hsq := sq_le_sq' (abs_le.mp (he i)).1 (abs_le.mp (he i)).2
        have heq : (c i)^2=4*(e i)^2 := by
          dsimp [c]
          cases hbi : b i <;> simp [sgn,hbi] <;> ring
        rw [heq]
        nlinarith
      _ = _ := by simp
  exact htail.trans (by
    calc
      _ ≤ ((1/4)*(Fintype.card ι : ℝ))/(2*h)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (sq_nonneg _)
      _ = 1/16 := by rw [← hn]; field_simp [hh.ne'] <;> ring)

lemma X_add (v e : ι → ℝ) (b : ι → Bool) :
    X (fun i => v i+e i) b = X v b+X e b := by
  unfold X
  simp_rw [mul_add]
  exact sum_add_distrib

/-- Sign mass lost from the old interval under a reflected jitter. -/
def reflectLoss (v e : ι → ℝ) (t a h : ℝ) (r : ι → Bool) : ℝ :=
  cubeMass (fun b => |X v b-t|≤a ∧ 2*h < |X (reflect e r) b|)

lemma reflectLossAvg (v e : ι → ℝ) (he : ∀ i, |e i|≤1/2) (t a h : ℝ) (hh : 0<h)
    (hn : h^2=(Fintype.card ι:ℝ)) :
    cubeAvg (reflectLoss v e t a h) ≤ (1/16)*cubeMass (fun b => |X v b-t|≤a) := by
  unfold reflectLoss cubeMass
  rw [cubeAvg_comm, ← cubeAvg_const_mul]
  apply cubeAvg_mono
  intro b
  by_cases hb : |X v b-t|≤a
  · have h := reflected_tail e he h hh hn b
    simpa [cubeMass,hb] using h
  · simp [hb,cubeAvg_const]

lemma reflectMassLe (v e : ι → ℝ) (t a h : ℝ) (r : ι → Bool) :
    cubeMass (fun b => |X v b-t|≤a) ≤
      cubeMass (fun b => |X (fun i => v i+reflect e r i) b-t|≤a+2*h) + reflectLoss v e t a h r := by
  apply cubeMass_le_sum
  intro b hb
  by_cases hd : 2*h < |X (reflect e r) b|
  · exact Or.inr ⟨hb,hd⟩
  · left
    rw [X_add]
    have h := abs_add_le (X v b-t) (X (reflect e r) b)
    have heq : X v b + X (reflect e r) b - t = X v b-t+X (reflect e r) b := by ring
    rw [heq]
    linarith [le_of_not_gt hd]

/-- At least 7/8 of coordinate sign reflections retain half the input slab
mass within the enlarged radius. This holds for each fixed jitter magnitude
vector, with no integration or random-coefficient assumptions. -/
theorem reflected_jitter_retains (v e : ι → ℝ) (he : ∀ i, |e i|≤1/2)
    (t a h : ℝ) (hh : 0<h) (hn : h^2=(Fintype.card ι:ℝ))
    (hp : 0<cubeMass (fun b => |X v b-t|≤a)) :
    7/8 ≤ cubeMass (fun r => (cubeMass (fun b => |X v b-t|≤a))/2 ≤
      cubeMass (fun b => |X (fun i => v i+reflect e r i) b-t|≤a+2*h)) := by
  let p := cubeMass (fun b => |X v b-t|≤a)
  let bad := fun r : ι → Bool => p/2 < reflectLoss v e t a h r
  let good := fun r : ι → Bool => p/2 ≤ cubeMass (fun b => |X (fun i => v i+reflect e r i) b-t|≤a+2*h)
  have hbad : cubeMass bad ≤ 1/8 := by
    have hm := cubeMass_markov (reflectLoss v e t a h) (fun _ => cubeMass_nonneg _) (p/2) (by positivity)
    have hl := reflectLossAvg v e he t a h hh hn
    change cubeAvg (reflectLoss v e t a h) ≤ (1/16)*p at hl
    exact hm.trans ((div_le_div_of_nonneg_right hl (by positivity)).trans_eq (by field_simp [show p≠0 from hp.ne'] <;> ring))
  have hcover : cubeMass (ι := ι) (fun _ => True) ≤ cubeMass good+cubeMass bad := by
    apply cubeMass_le_sum
    intro r _
    by_cases hb : bad r
    · exact Or.inr hb
    · left
      have hl : reflectLoss v e t a h r ≤ p/2 := le_of_not_gt hb
      have hm := reflectMassLe v e t a h r
      change p ≤ cubeMass (fun b => |X (fun i => v i+reflect e r i) b-t|≤a+2*h) + reflectLoss v e t a h r at hm
      change p/2 ≤ _
      linarith
  have htrue : cubeMass (ι := ι) (fun _ => True) = 1 := by
    simp [cubeMass,cubeAvg_const]
  rw [htrue] at hcover
  change 7/8 ≤ cubeMass good
  linarith

#print axioms reflected_tail
#print axioms reflected_jitter_retains
end
end Vu.StubbornJitter
