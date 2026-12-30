import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Symmetric cone construction in coordinates. The center is translated to zero.
The last coordinate is the slicing coordinate.  No dimension restriction. -/
namespace Vu
variable {I : Type}
abbrev Pt (I : Type) := I → ℝ
def SegmentClosed (K : Set (Pt I)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    (fun i => t * a i + (1 - t) * b i) ∈ K

def symmCore (K : Set (Pt I)) : Set (Pt I) :=
  {a | a ∈ K ∧ (fun i => -a i) ∈ K}

theorem symmSegment {K : Set (Pt I)} (hc : SegmentClosed K) :
    SegmentClosed (symmCore K) := by
  intro a ha b hb t ht hu
  refine ⟨hc a ha.1 b hb.1 t ht hu, ?_⟩
  have h := hc _ ha.2 _ hb.2 t ht hu
  convert h using 1
  funext i
  grind

/-- The point w halfway between the endpoints can be shifted back into K
along the central slice. The resulting top point belongs to the symmetric core. -/
theorem lift {K : Set (Pt I)} (hc : SegmentClosed K)
    (k : I) (u v : Pt I) (hu : u ∈ K) (hv : v ∈ K)
    (h : ℝ) (hp : u k = h) (hm : v k = -h)
    (r : ℝ) (hr : 0 < r)
    (hz : (fun i => -(r * ((u i + v i) / 2))) ∈ K) :
    ∃ p ∈ symmCore K, p k = r / (1+r) * h ∧
      ∀ b ∈ symmCore K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
         (fun i => t * p i + (1-t) * b i) ∈ symmCore K := by
  let t := r / (1+r)
  have hpos : 0 < 1+r := by grind
  have ht : 0 ≤ t := div_nonneg hr.le hpos.le
  have ht' : t * (1+r) = r := div_mul_cancel₀ _ hpos.ne'
  have ht1 : t ≤ 1 := by unfold t; exact (div_le_iff₀ hpos).2 (by grind)
  let z := fun i => -(r * ((u i + v i) / 2))
  let p := fun i => t * u i + (1-t) * z i
  have hneg : (fun i => -p i) = (fun i => t * v i + (1-t) * z i) := by
    funext i
    dsimp [p,z]
    have eq := congrArg (fun a : ℝ => a * (u i + v i)) ht'
    grind
  have hs : p ∈ symmCore K := by
    refine ⟨hc _ hu _ hz t ht ht1, ?_⟩
    rw [hneg]
    exact hc _ hv _ hz t ht ht1
  refine ⟨p, hs, ?_, fun b hb a ha ha' => symmSegment hc p hs b hb a ha ha'⟩
  dsimp [p,z]
  rw [hp, hm]
  simp [t]
end Vu
#print axioms Vu.lift

namespace Vu
variable {I : Type}

/-- Conditional geometric inequality. Volume inputs are the cone bound and
the horizontal comparison (the inclusion for all horizontal points of D).
No assumption of a common tilt for the caps enters the argument. -/
theorem volume_lift {K D : Set (Pt I)}
    (hc : SegmentClosed K) (dc : SegmentClosed D) (sub : D ⊆ K)
    (k : I) (u v : Pt I) (hu : u ∈ D) (hv : v ∈ D)
    (h a b C d M : ℝ) (hp : u k = h) (hm : v k = -h)
    (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) (hba : b ≤ C * a)
    (horizontal : ∀ w ∈ D, w k = 0 → (fun i => -(b / (C * a) * w i)) ∈ K)
    (cone : ∀ p ∈ symmCore K, 0 < p k →
      (∀ y ∈ symmCore K, y k = 0 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (fun i => t * p i + (1-t) * y i) ∈ symmCore K) →
      2 * b * p k ≤ d * M) :
    h * b^2 ≤ C * a * (d * M) := by
  let r := b / (C*a)
  have hca := mul_pos hC ha
  have hr : 0 < r := div_pos hb hca
  have hr1 : r ≤ 1 := (div_le_iff₀ hca).2 (by grind)
  have hr2 : r * (C*a) = b := div_mul_cancel₀ _ hca.ne'
  have md : (fun i => (u i + v i) / 2) ∈ D := by
    have aux := dc _ hu _ hv (1/2) (by grind) (by grind)
    have he : (fun i => (u i + v i) / 2) =
        (fun i => 1/2 * u i + (1-1/2) * v i) := by funext i; grind
    rw [he]
    exact aux
  have hz := horizontal _ md (by rw [hp, hm]; simp)
  obtain ⟨p, hs, pk, hl⟩ := lift hc k u v (sub hu) (sub hv) h hp hm r hr hz
  have hpr : 0 < 1+r := by grind
  have hpp : 0 < p k := by rw [pk]; exact mul_pos (div_pos hr hpr) hh
  have ht := cone _ hs hpp (fun y hy _ => hl y hy)
  have he : p k * (1+r) = r*h := by
    rw [pk, mul_right_comm, div_mul_cancel₀ _ hpr.ne']
  have hs' : r*h ≤ 2*p k := by
    have := mul_le_mul_of_nonneg_left hr1 hpp.le
    grind
  have hle : b*(r*h) ≤ d*M := by
    have := mul_le_mul_of_nonneg_left hs' hb.le
    grind
  have := mul_le_mul_of_nonneg_left hle hca.le
  have aux := congrArg (fun x : ℝ => b*h*x) hr2
  grind

end Vu
#print axioms Vu.volume_lift
