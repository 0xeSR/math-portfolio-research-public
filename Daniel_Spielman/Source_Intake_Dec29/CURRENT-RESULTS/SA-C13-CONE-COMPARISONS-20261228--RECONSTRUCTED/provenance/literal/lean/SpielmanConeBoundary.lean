import SpielmanGaussianMatrix
import SpielmanDiagonalLargeNoise
import Mathlib.Tactic
open Matrix Set MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal Topology
namespace SmoothedGaussian
namespace ConeBoundary

def orthant (n : ℕ) : Set (Vec n) := {x | ∀ i, 0≤x i}
def positiveOrthant (n : ℕ) : Set (Vec n) := {x | ∀ i, 0<x i}
lemma orthant_closed (n : ℕ) : IsClosed (orthant n) := by
  have he : orthant n = ⋂ i : Fin n, {x : Vec n | 0≤x i} := by ext x; simp [orthant]
  rw [he]
  exact isClosed_iInter (fun i => isClosed_le continuous_const (by fun_prop))
lemma positiveOrthant_open (n : ℕ) : IsOpen (positiveOrthant n) := by
  have he : positiveOrthant n = ⋂ i : Fin n, {x : Vec n | 0<x i} := by ext x; simp [positiveOrthant]
  rw [he]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (by fun_prop))
lemma positive_interior {n : ℕ} (x : Vec n) (hx : ∀ i, 0<x i) : x∈interior (orthant n) := by
  have hsub : positiveOrthant n ⊆ orthant n := by
    intro y hy i
    exact (hy i).le
  exact (interior_maximal hsub (positiveOrthant_open n)) hx
lemma orthant_convex (n : ℕ) : Convex ℝ (orthant n) := by
  intro x hx y hy a b ha hb hab i
  change 0≤a*x i+b*y i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
lemma orthant_smul {n : ℕ} (x : Vec n) (hx : x∈orthant n) (t : ℝ) (ht : 0≤t) :
    t • x∈orthant n := fun i => mul_nonneg ht (hx i)

lemma boundary_of_zero_coord {n : ℕ} (x : Vec n) (hx : x∈orthant n) (i : Fin n) (hi : x i=0) :
    x∈frontier (orthant n) := by
  rw [frontier, (orthant_closed n).closure_eq]
  refine ⟨hx,?_⟩
  intro h
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  let y : Vec n := x-EuclideanSpace.single i (r/2)
  have hy : y∈Metric.ball x r := by
    rw [Metric.mem_ball,dist_eq_norm]
    dsimp [y]
    rw [show x-EuclideanSpace.single i (r/2)-x= -EuclideanSpace.single i (r/2) by abel,
      norm_neg,EuclideanSpace.norm_single,Real.norm_eq_abs,abs_of_pos (by positivity : 0<r/2)]
    linarith
  have hy' := hball hy i
  have hcoord : y i= -(r/2) := by simp [y,hi]
  linarith

lemma operator_single {n : ℕ} (g : Flat n) (i j : Fin n) :
    operator n g (EuclideanSpace.single j (1:ℝ)) i = g (i,j) := by
  change (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) (flatMatrix n g)
      (WithLp.toLp 2 (Pi.single j (1:ℝ)))) i=_
  rw [Matrix.toEuclideanCLM_toLp,Matrix.mulVec_single_one]
  rfl

/-- A stronger event: both a nonzero interior intersection and a nonzero exact
boundary intersection, independent of any epsilon-neighborhood convention. -/
def strongEvent (n : ℕ) : Set (Flat n) :=
  {g | (∃ x∈orthant n, operator n g x∈interior (orthant n) ∧ operator n g x≠0) ∧
        (∃ y∈orthant n, operator n g y∈frontier (orthant n) ∧ operator n g y≠0)}

def boxLo (n : ℕ) (i j : Fin (n+2)) : ℝ := if i=0 ∧ j=1 then -2 else 1
def boxHi (n : ℕ) (i j : Fin (n+2)) : ℝ := if i=0 ∧ j=1 then -1 else 2

def coneBox (n : ℕ) (σ : ℝ) : Set (Flat (n+2)) :=
  {g | ∀ i j : Fin (n+2), g (i,j)∈Icc (σ*boxLo n i j) (σ*boxHi n i j)}

lemma box_subset_strong (n : ℕ) (σ : ℝ) (hσ : 0<σ) :
    coneBox n σ ⊆ strongEvent (n+2) := by
  intro g hg
  have h0 : ∀ i : Fin (n+2), σ≤g (i,0) := by
    intro i
    have hh := (hg i 0).1
    simpa [boxLo,show (0:Fin (n+2))≠1 by intro he; have hh := congrArg Fin.val he; simp at hh] using hh
  have h1 : g ((0:Fin (n+2)),(1:Fin (n+2)))≤ -σ := by
    have hh := (hg 0 1).2
    simpa [boxHi] using hh
  have h2 : ∀ i : Fin (n+2), i≠0 → σ≤g (i,1) := by
    intro i hi
    have hh := (hg i 1).1
    simpa [boxLo,hi] using hh
  let x : Vec (n+2) := EuclideanSpace.single 0 1
  let t : ℝ := g ((0:Fin (n+2)),(0:Fin (n+2)))/(-g ((0:Fin (n+2)),(1:Fin (n+2))))
  have ht : 0<t := div_pos (hσ.trans_le (h0 0)) (by linarith)
  let y : Vec (n+2) := x+t • EuclideanSpace.single 1 1
  have hx : x∈orthant (n+2) := by intro i; simp [x,EuclideanSpace.single_apply]; split <;> norm_num
  have hy : y∈orthant (n+2) := by
    intro i
    change 0≤x i+t*(EuclideanSpace.single 1 (1:ℝ) i)
    apply add_nonneg (hx i) (mul_nonneg ht.le _)
    simp [EuclideanSpace.single_apply]
    split <;> norm_num
  have hix : ∀ i, 0<operator (n+2) g x i := by
    intro i; dsimp only [x]; rw [operator_single]
    exact hσ.trans_le (h0 i)
  have hye : ∀ i, operator (n+2) g y i=g (i,0)+t*g (i,1) := by
    intro i
    dsimp only [y]
    rw [map_add,map_smul]
    change operator (n+2) g x i+t*(operator (n+2) g (EuclideanSpace.single 1 1) i)=_
    dsimp only [x]
    rw [operator_single,operator_single]
  have hy0 : operator (n+2) g y 0=0 := by
    rw [hye]
    dsimp only [t]
    field_simp [show g ((0:Fin (n+2)),(1:Fin (n+2)))≠0 by linarith]
    ring
  have hyp : ∀ i : Fin (n+2), i≠0 → 0<operator (n+2) g y i := by
    intro i hi
    rw [hye]
    exact add_pos (hσ.trans_le (h0 i)) (mul_pos ht (hσ.trans_le (h2 i hi)))
  have hyin : operator (n+2) g y∈orthant (n+2) := by
    intro i; by_cases hi : i=0
    · subst i; simp [hy0]
    · exact (hyp i hi).le
  have hxne : operator (n+2) g x≠0 := by
    intro he
    have hh := hix 0
    rw [he] at hh
    exact (lt_irrefl (0:ℝ)) hh
  have hyne : operator (n+2) g y≠0 := by
    intro he
    have hh := hyp 1 (by intro he; have hh := congrArg Fin.val he; simp at hh)
    rw [he] at hh
    exact (lt_irrefl (0:ℝ)) hh
  exact ⟨⟨x,hx,positive_interior _ hix,hxne⟩,⟨y,hy,boundary_of_zero_coord _ hyin 0 hy0,hyne⟩⟩

#print axioms box_subset_strong
end ConeBoundary
end SmoothedGaussian
