import SpielmanApproxEigen
import Mathlib.Topology.Instances.Matrix

open Set Matrix Finset
open scoped InnerProductSpace
namespace DiagonalGap

/-- Projecting a closed subset in a proper product is measurable: exhaust the
entire product by compact balls, then project each compact intersection. -/
theorem measurableSet_fst_image_of_closed_proper
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MetricSpace Y] [ProperSpace (X × Y)] [Nonempty (X × Y)]
    (S : Set (X × Y)) (hS : IsClosed S) :
    MeasurableSet (Prod.fst '' S) := by
  classical
  let c : X × Y := Classical.choice inferInstance
  have he : Prod.fst '' S =
      ⋃ R : ℕ, Prod.fst '' (S ∩ Metric.closedBall c (R:ℝ)) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨R,hR⟩ := exists_nat_ge (dist p c)
      exact Set.mem_iUnion.mpr ⟨R,⟨p,⟨hp,Metric.mem_closedBall.mpr hR⟩,rfl⟩⟩
    · intro h
      obtain ⟨R,p,hp,he⟩ := Set.mem_iUnion.mp h
      exact ⟨p,hp.1,he⟩
  rw [he]
  exact MeasurableSet.iUnion (fun R =>
    (((isCompact_closedBall c (R:ℝ)).inter_left hS).image continuous_fst).isClosed.measurableSet)

/-- Joint continuity of the finite-dimensional matrix-vector product in
Euclidean coordinates; this is the actual applyMat used in the gap lemmas. -/
lemma continuous_applyMat_joint {X : Type*} [TopologicalSpace X] {m : ℕ}
    (A : X → Matrix (Fin m) (Fin m) ℝ) (u : X → W m)
    (hA : Continuous A) (hu : Continuous u) :
    Continuous (fun x => applyMat (A x) (u x)) := by
  have h : (fun x => applyMat (A x) (u x)) =
      fun x => WithLp.toLp 2 ((A x) *ᵥ (u x).ofLp) := by
    funext x
    ext j
    change (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℝ) (A x) (u x)).ofLp j =
      ((A x) *ᵥ (u x).ofLp) j
    rw [Matrix.ofLp_toEuclideanCLM]
  rw [h]
  exact (PiLp.continuous_toLp _ _).comp
    (hA.matrix_mulVec ((PiLp.continuous_ofLp _ _).comp hu))

/-- The desired event, with arbitrary continuous choices of full and minor
matrices as functions of d. No eigenvector or eigenvalue choice is made. -/
def badEigenEvent {n : ℕ}
    (A : W (n+1) → Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (B : W (n+1) → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin (n+1)) (eps : ℝ) : Set (W (n+1)) :=
  {d | ∃ (l nu : ℝ) (u : W (n+1)) (w : W n),
    ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ 1/(n+1:ℝ) ≤ |u i| ∧ |l-nu| ≤ eps ∧
      applyMat (A d) u = l • u ∧ applyMat (B d) w = nu • w}

/-- The closed witness set for the existential event. -/
abbrev BadWitness (n : ℕ) := ℝ × ℝ × W (n+1) × W n

def badWitnessSet {n : ℕ}
    (A : W (n+1) → Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (B : W (n+1) → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin (n+1)) (eps : ℝ) : Set (W (n+1) × BadWitness n) :=
  {p | ‖p.2.2.2.1‖ = 1 ∧ ‖p.2.2.2.2‖ = 1 ∧
     1/(n+1:ℝ) ≤ |p.2.2.2.1 i| ∧ |p.2.1-p.2.2.1| ≤ eps ∧
     applyMat (A p.1) p.2.2.2.1 = p.2.1 • p.2.2.2.1 ∧
     applyMat (B p.1) p.2.2.2.2 = p.2.2.1 • p.2.2.2.2}

lemma isClosed_badWitnessSet {n : ℕ}
    (A : W (n+1) → Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (B : W (n+1) → Matrix (Fin n) (Fin n) ℝ)
    (hA : Continuous A) (hB : Continuous B) (i : Fin (n+1)) (eps : ℝ) :
    IsClosed (badWitnessSet A B i eps) := by
  let X := W (n+1) × BadWitness n
  have hu : Continuous (fun p : X => p.2.2.2.1) := by fun_prop
  have hw : Continuous (fun p : X => p.2.2.2.2) := by fun_prop
  have hl : Continuous (fun p : X => p.2.1) := by fun_prop
  have hnu : Continuous (fun p : X => p.2.2.1) := by fun_prop
  have h1 : IsClosed {p : X | ‖p.2.2.2.1‖=1} :=
    isClosed_eq hu.norm continuous_const
  have h2 : IsClosed {p : X | ‖p.2.2.2.2‖=1} :=
    isClosed_eq hw.norm continuous_const
  have h3 : IsClosed {p : X | 1/(n+1:ℝ) ≤ |p.2.2.2.1 i|} :=
    isClosed_le continuous_const ((PiLp.continuous_apply _ _ i).comp hu).abs
  have h4 : IsClosed {p : X | |p.2.1-p.2.2.1| ≤ eps} :=
    isClosed_le (hl.sub hnu).abs continuous_const
  have h5 : IsClosed {p : X | applyMat (A p.1) p.2.2.2.1 = p.2.1 • p.2.2.2.1} :=
    isClosed_eq (continuous_applyMat_joint _ _ (hA.comp continuous_fst) hu)
      (hl.smul hu)
  have h6 : IsClosed {p : X | applyMat (B p.1) p.2.2.2.2 = p.2.2.1 • p.2.2.2.2} :=
    isClosed_eq (continuous_applyMat_joint _ _ (hB.comp continuous_fst) hw)
      (hnu.smul hw)
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

theorem measurableSet_badEigenEvent {n : ℕ}
    (A : W (n+1) → Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (B : W (n+1) → Matrix (Fin n) (Fin n) ℝ)
    (hA : Continuous A) (hB : Continuous B) (i : Fin (n+1)) (eps : ℝ) :
    MeasurableSet (badEigenEvent A B i eps) := by
  have he : badEigenEvent A B i eps = Prod.fst '' (badWitnessSet A B i eps) := by
    ext d
    constructor
    · rintro ⟨l,nu,u,w,hh⟩
      exact ⟨(d,l,nu,u,w),hh,rfl⟩
    · rintro ⟨⟨d',l,nu,u,w⟩,hh,rfl⟩
      exact ⟨l,nu,u,w,hh⟩
  rw [he]
  exact measurableSet_fst_image_of_closed_proper _
    (isClosed_badWitnessSet A B hA hB i eps)

/-- Explicit diagonal-perturbed matrix and principal minor, definitionally
the same matrices as perturb M d and minor (perturb M d) i. -/
theorem measurableSet_diagonal_bad {n : ℕ}
    (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i : Fin (n+1)) (eps : ℝ) :
    MeasurableSet {d : W (n+1) | ∃ (l nu : ℝ) (u : W (n+1)) (w : W n),
      ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ 1/(n+1:ℝ) ≤ |u i| ∧ |l-nu| ≤ eps ∧
      applyMat (M + Matrix.diagonal (fun j => d j)) u = l • u ∧
      applyMat ((M + Matrix.diagonal (fun j => d j)).submatrix i.succAbove i.succAbove) w = nu • w} := by
  let A : W (n+1) → Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    fun d => M + Matrix.diagonal (fun j => d j)
  have hA : Continuous A := continuous_const.add
    ((PiLp.continuous_ofLp _ _).matrix_diagonal)
  have hB := hA.matrix_submatrix i.succAbove i.succAbove
  exact measurableSet_badEigenEvent A (fun d => (A d).submatrix i.succAbove i.succAbove)
    hA hB i eps

/-- Concrete bad-coordinate event. The explicit matrix expressions are
definitionally perturb M d and minor (perturb M d) i. -/
def badCoord {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i : Fin (n+1)) (eps : ℝ) : Set (W (n+1)) :=
    {d : W (n+1) | ∃ (l nu : ℝ) (u : W (n+1)) (w : W n),
      ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ 1/(n+1:ℝ) ≤ |u i| ∧ |l-nu| ≤ eps ∧
      applyMat (M + Matrix.diagonal (fun j => d j)) u = l • u ∧
      applyMat ((M + Matrix.diagonal (fun j => d j)).submatrix i.succAbove i.succAbove) w = nu • w}

theorem measurableSet_badCoord {n : ℕ}
    (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1)) (eps : ℝ) :
    MeasurableSet (badCoord M i eps) :=
  measurableSet_diagonal_bad M i eps

#print axioms measurableSet_badCoord
#print axioms measurableSet_fst_image_of_closed_proper
#print axioms continuous_applyMat_joint
#print axioms measurableSet_badEigenEvent
#print axioms measurableSet_diagonal_bad
end DiagonalGap

