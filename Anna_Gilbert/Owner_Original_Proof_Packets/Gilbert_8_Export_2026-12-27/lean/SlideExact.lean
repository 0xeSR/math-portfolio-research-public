import Boundary
import IntervalCharge
/-! Q2, §2. Eliminate the departing vertex exactly for both kinds
of slide, using the four-point pseudometric extension tests. -/
namespace Gilbert.SlideExact
open Gilbert.IntervalCharge

def sides (t u v : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0,t,u],![t,0,v],![u,v,0]]

def Joint (t u v a A b B l h : ℝ) : Prop :=
  let d := sides t u v
  let low := ![a,b,l]
  let high := ![A,B,h]
  ∃ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i ∧ low i ≤ x i ∧ x i ≤ high i) ∧
    ∀ i j, x i ≤ x j + d i j ∧ d i j ≤ x i + x j

def Band (a A b B t : ℝ) := a ≤ B+t ∧ b ≤ A+t ∧ t ≤ A+B

variable {t u v a A b B l h w K : ℝ}

set_option maxHeartbeats 1200000 in
theorem exact_tests (tri : Tri t u v) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (l0 : 0 ≤ l)
    (aa : a ≤ A) (bb : b ≤ B) (lh : l ≤ h) :
    Joint t u v a A b B l h ↔ Band a A b B t ∧ Band a A l h u ∧ Band b B l h v := by
  obtain ⟨p,q,r,i,j,k⟩ := tri
  let d := sides t u v
  have sym : ∀ i j, d i j = d j i := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have diag : ∀ i, d i i = 0 := by intro i; fin_cases i <;> rfl
  have tr : ∀ i j k, d i k ≤ d i j + d j k := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [d,sides] <;> linarith
  have lo : ∀ i : Fin 3, 0 ≤ ![a,b,l] i := by intro i; fin_cases i <;> assumption
  unfold Joint
  dsimp only
  rw [Boundary.extend d _ _ sym diag tr lo]
  simp [Fin.forall_fin_succ,d,sides,Band]
  constructor <;> intro e <;> repeat' first | constructor | linarith

lemma kept_pair (x X u : ℝ) (nu : 0 ≤ u) (ku : u ≤ K) :
    Band x X w w u ↔ max 0 (max (x-w) (w-X)) ≤ u ∧ u ≤ min K (X+w) := by
  simp only [Band,max_le_iff,le_min_iff]
  constructor <;> intro e <;> repeat' first | constructor | linarith

lemma removed_pair (x X u : ℝ) (nu : 0 ≤ u) (ku : u ≤ K) (bound : x ≤ K) (nx : 0 ≤ X) :
    Band x X w K u ↔ max 0 (w-X) ≤ u ∧ u ≤ K := by
  simp only [Band,max_le_iff]
  constructor <;> intro e <;> repeat' first | constructor | linarith

theorem kept (tri : Tri t u v) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (w0 : 0 ≤ w)
    (aa : a ≤ A) (bb : b ≤ B) (ku : u ≤ K) (kv : v ≤ K) (old : Band a A b B t) :
    Joint t u v a A b B w w ↔
      (max 0 (max (a-w) (w-A)) ≤ u ∧ u ≤ min K (A+w)) ∧
      (max 0 (max (b-w) (w-B)) ≤ v ∧ v ≤ min K (B+w)) := by
  rw [exact_tests tri a0 b0 w0 aa bb le_rfl, and_iff_right old,
    kept_pair a A u tri.2.1 ku,kept_pair b B v tri.2.2.1 kv]

theorem removed (tri : Tri t u v) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (w0 : 0 ≤ w)
    (aa : a ≤ A) (bb : b ≤ B) (ku : u ≤ K) (kv : v ≤ K) (old : Band a A b B t)
    (ka : A ≤ K) (kb : B ≤ K) (kw : w ≤ K) :
    Joint t u v a A b B w K ↔
      (max 0 (w-A) ≤ u ∧ u ≤ K) ∧ (max 0 (w-B) ≤ v ∧ v ≤ K) := by
  rw [exact_tests tri a0 b0 w0 aa bb kw, and_iff_right old,
    removed_pair a A u tri.2.1 ku (aa.trans ka) (a0.trans aa),
    removed_pair b B v tri.2.2.1 kv (bb.trans kb) (b0.trans bb)]

end Gilbert.SlideExact
#print axioms Gilbert.SlideExact.kept
#print axioms Gilbert.SlideExact.removed
