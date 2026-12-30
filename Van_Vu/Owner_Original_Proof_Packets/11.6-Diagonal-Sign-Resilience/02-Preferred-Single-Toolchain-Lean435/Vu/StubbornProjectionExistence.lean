module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Vu.PortSupport

@[expose] public section

/-! Coordinate projection existence for finite-dimensional linear and affine
subspaces. The projection is onto exactly the dimension many coordinates.
This supplies the geometric hypothesis of `StubbornGridProjection` and the
sign-cube cardinality bound in the finite entropy argument. -/
namespace Vu.StubbornProjectionExistence

open Module Finset
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

def coordProject {d : ℕ} (p : Fin d ↪ Fin n) (x : Fin n → K) : Fin d → K :=
  fun i => x (p i)

def coordForm (U : Submodule K (Fin n → K)) (i : Fin n) : Module.Dual K U :=
  (LinearMap.proj i : (Fin n → K) →ₗ[K] K).comp U.subtype

@[simp] theorem coordForm_apply (U : Submodule K (Fin n → K))
    (i : Fin n) (x : U) : coordForm U i x = x.val i := rfl

/-- Restricting all coordinate functionals to a subspace spans its dual. -/
theorem span_coordForm (U : Submodule K (Fin n → K)) :
    Submodule.span K (Set.range (coordForm U)) = ⊤ := by
  letI : IsReflexive K U := Module.IsReflexive.of_finite_of_free K U
  apply Submodule.span_eq_top_of_ne_zero
  intro z hz
  by_contra! h
  apply hz
  ext i
  have hi := h (coordForm U i) ⟨i, rfl⟩
  simpa using hi

/-- Every linear coordinate subspace has an injective projection onto exactly
its dimension many selected coordinates. -/
theorem exists_injective_coordinate_projection (U : Submodule K (Fin n → K)) :
    ∃ p : Fin (Module.finrank K U) ↪ Fin n,
      Set.InjOn (coordProject p) (U : Set (Fin n → K)) := by
  classical
  let s : Set (Module.Dual K U) := Set.range (coordForm U)
  have hs : Submodule.span K s = ⊤ := span_coordForm U
  have hd : Module.finrank K (Submodule.span K s) = Module.finrank K U := by
    rw [hs, finrank_top, Subspace.dual_finrank_eq]
  have hchoose := Submodule.exists_fun_fin_finrank_span_eq K s
  rw [hd] at hchoose
  obtain ⟨f, hfmem, hfspan, hfli⟩ := hchoose
  have h : ∀ i, ∃ j, coordForm U j = f i := hfmem
  choose a ha using h
  have hainj : Function.Injective a := by
    intro i j hij
    apply hfli.injective
    rw [← ha i, ← ha j, hij]
  let p : Fin (Module.finrank K U) ↪ Fin n := ⟨a, hainj⟩
  refine ⟨p, ?_⟩
  intro x hx y hy hxy
  let z : U := ⟨x-y, U.sub_mem hx hy⟩
  have hsub : Submodule.span K (Set.range f) ≤
      LinearMap.ker (Module.Dual.eval K U z) := by
    apply Submodule.span_le.mpr
    rintro g ⟨i,rfl⟩
    change f i ∈ LinearMap.ker (Module.Dual.eval K U z)
    rw [LinearMap.mem_ker, Module.Dual.eval_apply, ← ha i, coordForm_apply]
    change x (a i) - y (a i) = 0
    exact sub_eq_zero.mpr (congrFun hxy i)
  ext i
  have hm : coordForm U i ∈ Submodule.span K (Set.range f) := by
    rw [hfspan, hs]
    trivial
  have hi := hsub hm
  rw [LinearMap.mem_ker, Module.Dual.eval_apply, coordForm_apply] at hi
  change x i - y i = 0 at hi
  exact sub_eq_zero.mp hi

/-- The same dimensional projection is injective on any translate of U. -/
theorem exists_injective_affine_projection (U : Submodule K (Fin n → K))
    (center : Fin n → K) :
    ∃ p : Fin (Module.finrank K U) ↪ Fin n,
      Set.InjOn (coordProject p) {x : Fin n → K | x-center ∈ U} := by
  obtain ⟨p,hp⟩ := exists_injective_coordinate_projection U
  refine ⟨p, ?_⟩
  intro x hx y hy hxy
  have hproj : coordProject p (x-center) = coordProject p (y-center) := by
    ext i
    change x (p i) - center (p i) = y (p i) - center (p i)
    rw [show x (p i) = y (p i) from congrFun hxy i]
  have heq := hp hx hy hproj
  ext i
  exact sub_left_inj.mp (congrFun heq i)

/-- A finite affine grid section has at most the alphabet cardinality to the
subspace dimension many points. -/
theorem card_affine_grid_le (U : Submodule K (Fin n → K)) (center : Fin n → K)
    (S : Finset (Fin n → K)) (G : Finset K)
    (hS : ∀ x ∈ S, x-center ∈ U) (hG : ∀ x ∈ S, ∀ i, x i ∈ G) :
    S.card ≤ G.card ^ Module.finrank K U := by
  classical
  obtain ⟨p,hp⟩ := exists_injective_affine_projection U center
  have hinj : Set.InjOn (coordProject p) (S : Set (Fin n → K)) := by
    intro x hx y hy hxy
    exact hp (hS x hx) (hS y hy) hxy
  have hsubset : S.image (coordProject p) ⊆
      Fintype.piFinset (fun _ : Fin (Module.finrank K U) => G) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact Fintype.mem_piFinset.mpr (fun j => hG x hx (p j))
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsubset).trans_eq (Fintype.card_piFinset_const G _)

/-- The linear sign-cube section bound used in exact base packing. -/
theorem card_sign_cube_intersection_le (U : Submodule ℝ (Fin n → ℝ))
    (S : Finset (Fin n → ℝ))
    (hU : ∀ x ∈ S, x ∈ U) (hSign : ∀ x ∈ S, ∀ i, x i = -1 ∨ x i = 1) :
    S.card ≤ 2 ^ Module.finrank ℝ U := by
  classical
  let G : Finset ℝ := {-1, 1}
  have hG : G.card = 2 := by
    change (insert (-1 : ℝ) ({1} : Finset ℝ)).card = 2
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  rw [← hG]
  apply card_affine_grid_le U 0 S G
  · intro x hx
    simpa using hU x hx
  · intro x hx i
    simpa [G] using hSign x hx i

/-- Integer lattice points of a real affine subspace admit the same dimensional
coordinate projection, now with integer rather than real output coordinates. -/
theorem exists_injective_integer_grid_projection (U : Submodule ℝ (Fin n → ℝ))
    (center : Fin n → ℝ) :
    ∃ p : Fin (Module.finrank ℝ U) ↪ Fin n,
      Set.InjOn (fun x : Fin n → ℤ => fun j => x (p j))
        {x : Fin n → ℤ | (fun i => (x i : ℝ)) - center ∈ U} := by
  obtain ⟨p,hp⟩ := exists_injective_affine_projection U center
  refine ⟨p, ?_⟩
  intro x hx y hy hxy
  have hreal : coordProject p (fun i => (x i : ℝ)) =
      coordProject p (fun i => (y i : ℝ)) := by
    ext j
    change (x (p j) : ℝ) = (y (p j) : ℝ)
    exact_mod_cast congrFun hxy j
  have heq := hp hx hy hreal
  ext i
  exact_mod_cast congrFun heq i

/-- Variant with the dimension supplied as a number, convenient for composing
with the weighted integer grid lemma. -/
theorem exists_injective_integer_grid_projection_of_finrank {d : ℕ}
    (U : Submodule ℝ (Fin n → ℝ)) (center : Fin n → ℝ)
    (hd : Module.finrank ℝ U = d) :
    ∃ p : Fin d ↪ Fin n,
      Set.InjOn (fun x : Fin n → ℤ => fun j => x (p j))
        {x : Fin n → ℤ | (fun i => (x i : ℝ)) - center ∈ U} := by
  subst d
  exact exists_injective_integer_grid_projection U center

/-- The actual finite intersection of a sign cube and a subspace. -/
noncomputable def signCubeIntersection (U : Submodule ℝ (Fin n → ℝ)) :
    Finset (Fin n → ℝ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin n => ({-1,1} : Finset ℝ))).filter (fun x => x ∈ U)

theorem signCubeIntersection_card (U : Submodule ℝ (Fin n → ℝ)) :
    (signCubeIntersection U).card ≤ 2 ^ Module.finrank ℝ U := by
  classical
  apply card_sign_cube_intersection_le U
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x hx i
    have hh := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 i
    simpa using hh

/-- Canonical dot-product duality for coordinate vectors. -/
noncomputable def coordDualEquiv : (Fin n → K) ≃ₗ[K] Module.Dual K (Fin n → K) :=
  (Pi.basisFun K (Fin n)).toDualEquiv

theorem coordDualEquiv_apply (x y : Fin n → K) :
    coordDualEquiv x y = ∑ i, x i * y i := by
  let b := Pi.basisFun K (Fin n)
  have h := congrArg (fun f : Module.Dual K (Fin n → K) => f y)
    (b.sum_dual_apply_smul_coord (b.toDualEquiv x))
  simpa only [coordDualEquiv,b,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Basis.toDualEquiv_apply,Basis.toDual_apply_left,Basis.coord_apply,Pi.basisFun_repr] using h.symm

/-- All vectors orthogonal to W for the coordinate dot product. -/
noncomputable def dotOrthogonal (W : Submodule K (Fin n → K)) :
    Submodule K (Fin n → K) :=
  W.dualAnnihilator.comap (coordDualEquiv (K := K) (n := n)).toLinearMap

theorem mem_dotOrthogonal (W : Submodule K (Fin n → K)) (x : Fin n → K) :
    x ∈ dotOrthogonal W ↔ ∀ y ∈ W, (∑ i, x i * y i) = 0 := by
  change coordDualEquiv x ∈ W.dualAnnihilator ↔ _
  rw [Submodule.mem_dualAnnihilator]
  simp only [coordDualEquiv_apply]

/-- The annihilator under the dot-product pairing has complementary dimension. -/
theorem finrank_dotOrthogonal (W : Submodule K (Fin n → K)) :
    Module.finrank K (dotOrthogonal W) = n - Module.finrank K W := by
  have he := (coordDualEquiv (K:=K) (n:=n)).ofSubmodule' W.dualAnnihilator
  have hdim : Module.finrank K (dotOrthogonal W) = Module.finrank K W.dualAnnihilator :=
    he.finrank_eq
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_fin_fun] at h
  omega

variable {E : Type*} [AddCommGroup E] [Module K E]

/-- The affine equations in the slab proof: against all v in U, a nonzero
multiple of the dot product of t with P v plus a fixed term Q v is zero. -/
def affineConstraints (U : Submodule K E) (P : E →ₗ[K] Fin n → K)
    (Q : E →ₗ[K] K) (c : K) : Set (Fin n → K) :=
  {t | ∀ v ∈ U, c * (∑ i, t i * (P v) i) + Q v = 0}

/-- Differences of two solutions annihilate the projected subspace (hence
live in the dot-product orthogonal complement), not merely an approximate
annihilator. -/
theorem constraints_sub_mem_dotOrthogonal (U : Submodule K E)
    (P : E →ₗ[K] Fin n → K) (Q : E →ₗ[K] K) (c : K) (hc : c ≠ 0)
    {x y : Fin n → K} (hx : x ∈ affineConstraints U P Q c)
    (hy : y ∈ affineConstraints U P Q c) :
    x-y ∈ dotOrthogonal (U.map P) := by
  rw [mem_dotOrthogonal]
  intro z hz
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hz
  have hxe := hx v hv
  have hye := hy v hv
  have hz' : c * ((∑ i, x i * (P v) i) - ∑ i, y i * (P v) i) = 0 := by
    linear_combination hxe - hye
  have hh := (mul_eq_zero.mp hz').resolve_left hc
  simpa [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] using hh

/-- Injective projection of a constraint solution set onto exactly the
complement of the dimension of the projected space. Handles the empty case. -/
theorem exists_constraint_projection (U : Submodule K E)
    (P : E →ₗ[K] Fin n → K) (Q : E →ₗ[K] K) (c : K) (hc : c ≠ 0) :
    ∃ p : Fin (n - Module.finrank K (U.map P)) ↪ Fin n,
      Set.InjOn (coordProject p) (affineConstraints U P Q c) := by
  classical
  by_cases hn : (affineConstraints U P Q c).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hn
    obtain ⟨p,hp⟩ := exists_injective_affine_projection
      (dotOrthogonal (U.map P)) t₀
    have hd := finrank_dotOrthogonal (U.map P)
    let e : Fin (n - Module.finrank K (U.map P)) ≃
        Fin (Module.finrank K (dotOrthogonal (U.map P))) := finCongr hd.symm
    let p' := e.toEmbedding.trans p
    refine ⟨p', ?_⟩
    intro x hx y hy hxy
    apply hp (constraints_sub_mem_dotOrthogonal U P Q c hc hx ht₀)
      (constraints_sub_mem_dotOrthogonal U P Q c hc hy ht₀)
    ext i
    have he := congrFun hxy (e.symm i)
    change x (p' (e.symm i)) = y (p' (e.symm i)) at he
    have hh : p' (e.symm i) = p i := by simp [p']
    rw [hh] at he
    exact he
  · let p := Fin.castLEEmb (Nat.sub_le n (Module.finrank K (U.map P)))
    refine ⟨p, ?_⟩
    intro x hx y hy hxy
    exact False.elim (hn ⟨x,hx⟩)

/-- If nonempty, the constraint set is exactly a translate of the
annihilator of the projected subspace, of dimension n - rank(U.map P). -/
theorem constraints_eq_affine_translate (U : Submodule K E)
    (P : E →ₗ[K] Fin n → K) (Q : E →ₗ[K] K) (c : K) (hc : c ≠ 0)
    {t₀ : Fin n → K} (ht₀ : t₀ ∈ affineConstraints U P Q c) :
    affineConstraints U P Q c = {t | t-t₀ ∈ dotOrthogonal (U.map P)} := by
  ext x
  constructor
  · intro hx
    exact constraints_sub_mem_dotOrthogonal U P Q c hc hx ht₀
  · intro hx v hv
    have hmem : P v ∈ U.map P := Submodule.mem_map.mpr ⟨v,hv,rfl⟩
    have hzero := (mem_dotOrthogonal (U.map P) (x-t₀)).mp hx (P v) hmem
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at hzero
    have ht := ht₀ v hv
    change c * (∑ i, x i * (P v) i) + Q v = 0
    linear_combination ht + c*hzero

/-- Integer version of the projected-slab dimension result, with supplied
rank r. This is the ready-to-use hypothesis of `weighted_grid_bound`. -/
theorem exists_integer_constraint_projection {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : Submodule ℝ E) (P : E →ₗ[ℝ] Fin n → ℝ) (Q : E →ₗ[ℝ] ℝ) (c : ℝ)
    (hc : c ≠ 0) {r : ℕ} (hr : Module.finrank ℝ (U.map P) = r) :
    ∃ p : Fin (n-r) ↪ Fin n,
      Set.InjOn (fun x : Fin n → ℤ => fun j => x (p j))
        {x : Fin n → ℤ | (fun i => (x i : ℝ)) ∈ affineConstraints U P Q c} := by
  subst r
  obtain ⟨p,hp⟩ := exists_constraint_projection U P Q c hc
  refine ⟨p, ?_⟩
  intro x hx y hy hxy
  have hreal : coordProject p (fun i => (x i : ℝ)) =
      coordProject p (fun i => (y i : ℝ)) := by
    ext j
    change (x (p j) : ℝ) = (y (p j) : ℝ)
    exact_mod_cast congrFun hxy j
  have heq := hp hx hy hreal
  ext i
  exact_mod_cast congrFun heq i

/-- Restriction to the first block and to the appended slack block. -/
def firstBlock (K : Type*) [Field K] (k l : ℕ) :
    (Fin (k+l) → K) →ₗ[K] (Fin k → K) where
  toFun x i := x (Fin.castAdd l i)
  map_add' _a _b := rfl
  map_smul' _c _a := rfl

def tailBlock (K : Type*) [Field K] (k l : ℕ) :
    (Fin (k+l) → K) →ₗ[K] (Fin l → K) where
  toFun x i := x (Fin.natAdd k i)
  map_add' _a _b := rfl
  map_smul' _c _a := rfl

/-- Adding l slack coordinates increases the span rank by at most l. -/
theorem firstBlock_finrank_bounds {k l : ℕ} (U : Submodule K (Fin (k+l) → K)) :
    Module.finrank K (U.map (firstBlock K k l)) ≤ Module.finrank K U ∧
    Module.finrank K U ≤ Module.finrank K (U.map (firstBlock K k l)) + l := by
  let F := (firstBlock K k l).domRestrict U
  let T : LinearMap.ker F →ₗ[K] (Fin l → K) :=
    (tailBlock K k l).comp (U.subtype.comp (LinearMap.ker F).subtype)
  have hT : Function.Injective T := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.addCases ?_ (fun j => ?_) i
    · intro j
      have hx : F x.val = 0 := LinearMap.mem_ker.mp x.property
      have hy : F y.val = 0 := LinearMap.mem_ker.mp y.property
      exact (congrFun hx j).trans (congrFun hy j).symm
    · exact congrFun hxy j
  have hker := LinearMap.finrank_le_finrank_of_injective hT
  rw [Module.finrank_fin_fun] at hker
  have hr := LinearMap.finrank_range_add_finrank_ker F
  have hrange : LinearMap.range F = U.map (firstBlock K k l) :=
    LinearMap.range_domRestrict U _
  rw [hrange] at hr
  omega

/-- Projection commutes with spanning the graph of encoded slack vectors. -/
theorem firstBlock_map_span {k l : ℕ} (V' : Set (Fin (k+l) → K)) :
    (Submodule.span K V').map (firstBlock K k l) =
      Submodule.span K (firstBlock K k l '' V') := by
  exact Submodule.map_span _ _

/-- The complete integer slack projection lemma in the exact concatenation
notation of the slab argument. It includes the case of an empty solution set. -/
theorem integer_slack_grid_projection {k l r : ℕ}
    (U : Submodule ℝ (Fin (k+l) → ℝ)) (tail : Fin l → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hr : Module.finrank ℝ (U.map (firstBlock ℝ k l)) = r) :
    ∃ p : Fin (k-r) ↪ Fin k,
      Set.InjOn (fun t : Fin k → ℤ => fun j => t (p j))
        {t : Fin k → ℤ | ∀ v ∈ U,
          (∑ i, Fin.append (fun j => c * (t j : ℝ)) tail i * v i) = 0} := by
  let Q := ((coordDualEquiv tail).comp (tailBlock ℝ k l))
  obtain ⟨p,hp⟩ := exists_integer_constraint_projection U
    (firstBlock ℝ k l) Q c hc hr
  refine ⟨p, ?_⟩
  intro x hx y hy hxy
  have hconvert (t : Fin k → ℤ)
      (ht : ∀ v ∈ U, (∑ i, Fin.append (fun j => c * (t j : ℝ)) tail i * v i) = 0) :
      (fun i => (t i : ℝ)) ∈ affineConstraints U (firstBlock ℝ k l) Q c := by
    intro v hv
    have he := ht v hv
    rw [Fin.sum_univ_add] at he
    simp only [Fin.append_left, Fin.append_right] at he
    change c * (∑ i, (t i : ℝ) * v (Fin.castAdd l i)) + Q v = 0
    rw [show Q v = ∑ i, tail i * v (Fin.natAdd k i) from coordDualEquiv_apply tail _]
    rw [Finset.mul_sum]
    simpa [mul_assoc] using he
  exact hp (hconvert x hx) (hconvert y hy) hxy

#print axioms exists_injective_coordinate_projection
#print axioms exists_injective_affine_projection
#print axioms card_affine_grid_le
#print axioms card_sign_cube_intersection_le
#print axioms exists_injective_integer_grid_projection_of_finrank
#print axioms signCubeIntersection_card
#print axioms finrank_dotOrthogonal
#print axioms constraints_sub_mem_dotOrthogonal
#print axioms exists_constraint_projection
#print axioms constraints_eq_affine_translate
#print axioms exists_integer_constraint_projection
#print axioms firstBlock_finrank_bounds
#print axioms firstBlock_map_span
#print axioms integer_slack_grid_projection
end
end Vu.StubbornProjectionExistence
