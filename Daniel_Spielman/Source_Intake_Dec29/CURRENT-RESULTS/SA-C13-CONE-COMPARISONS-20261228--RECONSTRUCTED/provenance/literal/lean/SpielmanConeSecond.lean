import SpielmanConeFinal
import Mathlib.Tactic
open Matrix Set MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal Topology
namespace SmoothedGaussian.ConeBoundary

def face (n : ℕ) : Set (Vec (n+2)) := {x | x ∈ orthant (n+2) ∧ x 0 = 0}

lemma face_closed (n : ℕ) : IsClosed (face n) :=
  (orthant_closed _).inter (isClosed_eq (by fun_prop) continuous_const)

lemma face_convex (n : ℕ) : Convex ℝ (face n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨orthant_convex _ hx.1 hy.1 ha hb hab, ?_⟩
  change a*x 0+b*y 0=0
  rw [hx.2,hy.2]
  ring

lemma face_smul (n : ℕ) (x : Vec (n+2)) (hx : x ∈ face n) (t : ℝ) (ht : 0≤t) :
    t • x ∈ face n := by
  refine ⟨orthant_smul _ hx.1 t ht, ?_⟩
  change t*x 0=0
  rw [hx.2,mul_zero]

lemma face_frontier (n : ℕ) : frontier (face n) = face n := by
  rw [frontier,(face_closed n).closure_eq]
  ext x
  constructor
  · exact fun h => h.1
  · intro hx
    refine ⟨hx, ?_⟩
    intro hi
    have hsub : face n ⊆ orthant (n+2) := fun _ h => h.1
    have hb := boundary_of_zero_coord x hx.1 0 hx.2
    exact hb.2 (interior_mono hsub hi)

def secondEvent (n : ℕ) (ε Θ : ℝ) : Set (Flat (n+2)) :=
  {g | (∃ z ∈ (operator (n+2) g '' orthant (n+2)) ∩ face n, z ≠ 0) ∧
    ((operator (n+2) g '' orthant (n+2)) ∩ face n) ⊆ boundaryNeighborhood (face n) (ε*Θ)}

lemma box_subset_second (n : ℕ) (σ ε Θ : ℝ) (hσ : 0<σ) (hε : 0≤ε) (hΘ : 0≤Θ) :
    coneBox n σ ⊆ secondEvent n ε Θ := by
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
  refine ⟨⟨operator (n+2) g y,⟨⟨y,hy,rfl⟩,hyin,hy0⟩,hyne⟩,?_⟩
  intro z hz
  exact ⟨z,by rw [face_frontier]; exact hz.2,by simpa using mul_nonneg hε hΘ⟩

lemma second_positive_probability (n : ℕ) (σ : ℝ) (hσ : 0<σ) (ε Θ : ℝ) (hε : 0≤ε) (hΘ : 0≤Θ) :
    (coneBoxMass n).toReal ≤
    (isotropic (ι:=Fin (n+2) × Fin (n+2)) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0)).real (secondEvent n ε Θ) := by
  have h := measureReal_mono
    (μ:=isotropic (ι:=Fin (n+2) × Fin (n+2)) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0))
    (box_subset_second n σ ε Θ hσ hε hΘ)
  simpa only [Measure.real,coneBox_mass n σ hσ] using h

theorem no_second_cone_tail (n : ℕ) (σ : ℝ) (hσ : 0<σ) (Θ : ℝ) (hΘ : 0≤Θ) :
    ¬ ∃ c k : ℝ, 0<c ∧ 0<k ∧ ∀ ε : ℝ, 0<ε →
      (isotropic (ι:=Fin (n+2) × Fin (n+2)) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0)).real (secondEvent n ε Θ) ≤
        c*(ε/σ)^k := by
  rintro ⟨c,k,hc,hk,h⟩
  have hcont : Continuous (fun ε : ℝ => c*(ε/σ)^k) :=
    continuous_const.mul ((continuous_id.div_const σ).rpow_const (fun _ => Or.inr hk.le))
  have he : Tendsto (fun ε : ℝ => c*(ε/σ)^k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hx : c*((0:ℝ)/σ)^k=0 := by simp [Real.zero_rpow hk.ne']
    have hh : Tendsto (fun ε : ℝ => c*(ε/σ)^k) (𝓝[>] (0:ℝ)) (𝓝 (c*((0:ℝ)/σ)^k)) :=
      hcont.continuousAt.continuousWithinAt
    rw [hx] at hh
    exact hh
  have hlt := he.eventually (Iio_mem_nhds (coneBoxMass_positive n))
  have hp : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hell⟩ := (hp.and hlt).exists
  exact (not_lt_of_ge ((second_positive_probability n σ hσ ε Θ hε.le hΘ).trans (h ε hε))) hell

theorem no_uniform_second_tail :
    ¬ ∃ (n₀ m₀ : ℕ) (σ₀ c k₁ k₂ k₃ : ℝ), 0<σ₀ ∧ 0<c ∧ 0<k₃ ∧
      ∀ n : ℕ, n₀≤n+2 → m₀≤n+2 → ∀ σ : ℝ, 0<σ → σ≤σ₀ →
        ∀ Θ ε : ℝ, 0≤Θ → 0<ε →
        (isotropic (ι:=Fin (n+2) × Fin (n+2)) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0)).real (secondEvent n ε Θ) ≤
          c*(n+2:ℝ)^k₁*(n+2:ℝ)^k₂*(ε/σ)^k₃ := by
  rintro ⟨n₀,m₀,σ₀,c,k₁,k₂,k₃,hσ,hc,hk,h⟩
  let n := max n₀ m₀
  let σ := σ₀/2
  have hσp : 0<σ := by dsimp [σ]; positivity
  have h1 : n₀≤n+2 := (le_max_left n₀ m₀).trans (Nat.le_add_right _ _)
  have h2 : m₀≤n+2 := (le_max_right n₀ m₀).trans (Nat.le_add_right _ _)
  have hσle : σ≤σ₀ := by dsimp [σ]; linarith
  apply no_second_cone_tail n σ hσp 1 zero_le_one
  refine ⟨c*(n+2:ℝ)^k₁*(n+2:ℝ)^k₂,k₃,?_,hk,?_⟩
  · positivity
  · exact fun ε hε => h n h1 h2 σ hσp hσle 1 ε zero_le_one hε
#print axioms no_uniform_second_tail
#print axioms face_convex
#print axioms face_frontier
#print axioms no_second_cone_tail
end SmoothedGaussian.ConeBoundary
