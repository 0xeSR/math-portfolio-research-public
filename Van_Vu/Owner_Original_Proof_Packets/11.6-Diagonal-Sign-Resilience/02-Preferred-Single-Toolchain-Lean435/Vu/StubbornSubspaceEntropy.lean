module

public import Vu.StubbornInterpolationGraph
public import Mathlib.Data.Finset.Powerset
@[expose] public section

/-! The exact coordinate-set overhead for dense sign subspaces. No
ordering/permutation factor is needed: a fixed enumeration of each chosen
coordinate subset and its complement determines a graph representation. -/
namespace Vu.StubbornSubspaceEntropy

open Module Finset
open scoped BigOperators
open Vu.StubbornProjectionExistence
open Vu.StubbornInterpolationCount
open Vu.StubbornInterpolationGraph
noncomputable section

variable {r d n : ℕ}

def coordinateSubsetGood (U : Submodule ℝ (Fin n → ℝ)) (I : Finset (Fin n)) : Prop :=
  Set.InjOn (fun x : Fin n → ℝ => fun i : I => x i.val) (U : Set (Fin n → ℝ))

theorem exists_good_coordinate_subset (U : Submodule ℝ (Fin n → ℝ))
    (hr : Module.finrank ℝ U = r) :
    ∃ I : Finset (Fin n), I.card = r ∧ coordinateSubsetGood U I := by
  classical
  obtain ⟨p,hp⟩ := exists_injective_coordinate_projection U
  let I := Finset.univ.map p
  refine ⟨I, by simp [I, hr], ?_⟩
  intro x hx y hy h
  apply hp hx hy
  funext j
  have hj : p j ∈ I := Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
  exact congrFun h ⟨p j, hj⟩

def subsetEquiv (I : Finset (Fin n)) (hI : I.card = r) : Fin r ≃ I :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans hI)).symm

def subsetEmbedding (I : Finset (Fin n)) (hI : I.card = r) : Fin r ↪ Fin n :=
  (subsetEquiv I hI).toEmbedding.trans (Function.Embedding.subtype _)

theorem subsetEmbedding_mem (I : Finset (Fin n)) (hI : I.card = r) (i : Fin r) :
    subsetEmbedding I hI i ∈ I := (subsetEquiv I hI i).property

theorem subsetEmbedding_surjective_on (I : Finset (Fin n)) (hI : I.card = r)
    (j : Fin n) (hj : j ∈ I) : ∃ i, subsetEmbedding I hI i = j := by
  obtain ⟨i,hi⟩ := (subsetEquiv I hI).surjective ⟨j,hj⟩
  exact ⟨i, congrArg Subtype.val hi⟩

def projLin (p : Fin r ↪ Fin n) : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
  LinearMap.pi (fun i => LinearMap.proj (p i))

@[simp] theorem projLin_apply (p : Fin r ↪ Fin n) (x : Fin n → ℝ) (i : Fin r) :
    projLin p x i = x (p i) := rfl

theorem projLin_injOn_of_good (U : Submodule ℝ (Fin n → ℝ))
    (I : Finset (Fin n)) (hI : I.card = r) (hgood : coordinateSubsetGood U I) :
    Set.InjOn (projLin (subsetEmbedding I hI)) (U : Set (Fin n → ℝ)) := by
  intro x hx y hy h
  apply hgood hx hy
  funext j
  obtain ⟨i,hi⟩ := subsetEmbedding_surjective_on I hI j.val j.property
  have hh := congrFun h i
  change x (subsetEmbedding I hI i) = y (subsetEmbedding I hI i) at hh
  rw [hi] at hh
  exact hh

structure GraphRep (U : Submodule ℝ (Fin n → ℝ)) (p : Fin r ↪ Fin n) (q : Fin d ↪ Fin n) where
  graph : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)
  eval : ∀ x ∈ U, graph (projLin p x) = projLin q x
  surj : ∀ a : Fin r → ℝ, ∃ x ∈ U, projLin p x = a

def makeGraphRep (U : Submodule ℝ (Fin n → ℝ))
    (p : Fin r ↪ Fin n) (q : Fin d ↪ Fin n)
    (hr : Module.finrank ℝ U = r)
    (hp : Set.InjOn (projLin p) (U : Set (Fin n → ℝ))) : GraphRep U p q := by
  let F := (projLin p).comp U.subtype
  have hi : Function.Injective F := by
    intro x y h
    exact Subtype.ext (hp x.property y.property h)
  have hdim : Module.finrank ℝ U = Module.finrank ℝ (Fin r → ℝ) := by simpa using hr
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  let E := LinearEquiv.ofBijective F ⟨hi,hs⟩
  refine ⟨(projLin q).comp (U.subtype.comp E.symm.toLinearMap), ?_, ?_⟩
  · intro x hx
    have he : E ⟨x,hx⟩ = projLin p x := rfl
    rw [← he]
    change projLin q (E.symm (E ⟨x,hx⟩)).val = _
    rw [LinearEquiv.symm_apply_apply]
  · intro a
    exact ⟨(E.symm a).val, (E.symm a).property, E.apply_symm_apply a⟩

theorem graphRep_determines_subspace
    {U V : Submodule ℝ (Fin n → ℝ)} {p : Fin r ↪ Fin n} {q : Fin d ↪ Fin n}
    (hcover : ∀ j : Fin n, (∃ i, p i = j) ∨ (∃ i, q i = j))
    (gU : GraphRep U p q) (gV : GraphRep V p q)
    (he : gU.graph = gV.graph) : U = V := by
  have hle {U V : Submodule ℝ (Fin n → ℝ)} (gU : GraphRep U p q) (gV : GraphRep V p q)
      (he : gU.graph = gV.graph) : U ≤ V := by
    intro x hx
    obtain ⟨y,hy,hp⟩ := gV.surj (projLin p x)
    have hq : projLin q x = projLin q y := by
      rw [← gU.eval x hx, he, ← hp, gV.eval y hy]
    have hxy : x = y := by
      funext j
      rcases hcover j with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact (congrFun hp i).symm
      · exact congrFun hq i
    rwa [hxy]
  exact le_antisymm (hle gU gV he) (hle gV gU he.symm)

theorem mem_signCubeIntersection_iff (U : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    x ∈ signCubeIntersection U ↔ (∀ i, x i = -1 ∨ x i = 1) ∧ x ∈ U := by
  classical
  simp [signCubeIntersection, Fintype.mem_piFinset]

def graphSigns (g : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) : Finset (Fin r → ℝ) := by
  classical
  exact (signVectors r).filter (fun x => ∀ j, g x j = -1 ∨ g x j = 1)

theorem mem_graphSigns (g : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (x : Fin r → ℝ) :
    x ∈ graphSigns g ↔ (∀ i, x i = -1 ∨ x i = 1) ∧ (∀ j, g x j = -1 ∨ g x j = 1) := by
  classical
  simp [graphSigns, mem_signVectors]

theorem projected_signs_subset_graphSigns
    (U : Submodule ℝ (Fin n → ℝ)) (p : Fin r ↪ Fin n) (q : Fin d ↪ Fin n)
    (rep : GraphRep U p q) :
    (signCubeIntersection U).image (projLin p) ⊆ graphSigns rep.graph := by
  classical
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hSign,hU⟩ := (mem_signCubeIntersection_iff U x).mp hx
  apply (mem_graphSigns _ _).mpr
  refine ⟨(fun i => hSign (p i)), ?_⟩
  rw [rep.eval x hU]
  exact fun j => hSign (q j)

theorem graphSigns_dense
    (U : Submodule ℝ (Fin n → ℝ)) (p : Fin r ↪ Fin n) (q : Fin d ↪ Fin n)
    (rep : GraphRep U p q) (hp : Set.InjOn (projLin p) (U : Set (Fin n → ℝ))) :
    (signCubeIntersection U).card ≤ (graphSigns rep.graph).card := by
  classical
  have hi : Set.InjOn (projLin p) (↑(signCubeIntersection U) : Set (Fin n → ℝ)) :=
    fun x hx y hy he => hp ((mem_signCubeIntersection_iff U x).mp hx).2
      ((mem_signCubeIntersection_iff U y).mp hy).2 he
  rw [← Finset.card_image_of_injOn hi]
  exact Finset.card_le_card (projected_signs_subset_graphSigns U p q rep)

theorem graphSigns_spanning
    (U : Submodule ℝ (Fin n → ℝ)) (p : Fin r ↪ Fin n) (q : Fin d ↪ Fin n)
    (rep : GraphRep U p q)
    (hSpan : Submodule.span ℝ (↑(signCubeIntersection U) : Set (Fin n → ℝ)) = U) :
    Submodule.span ℝ (↑(graphSigns rep.graph) : Set (Fin r → ℝ)) = ⊤ := by
  classical
  apply top_le_iff.mp
  intro a _
  obtain ⟨x,hx,hpa⟩ := rep.surj a
  have hx' : x ∈ Submodule.span ℝ (↑(signCubeIntersection U) : Set (Fin n → ℝ)) := by
    rwa [hSpan]
  have hmap : a ∈ (Submodule.span ℝ (↑(signCubeIntersection U) : Set (Fin n → ℝ))).map
      (projLin p) := ⟨x,hx',hpa⟩
  rw [Submodule.map_span] at hmap
  have hsub : (projLin p) '' (↑(signCubeIntersection U) : Set (Fin n → ℝ)) ⊆
      (↑(graphSigns rep.graph) : Set (Fin r → ℝ)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact projected_signs_subset_graphSigns U p q rep (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  exact Submodule.span_mono hsub hmap

/-- One fixed coordinate set has no more subspace representations than
the dense graph bound. -/
theorem fixed_coordinate_entropy {K A : ℕ} (scheme : CompressionScheme r K)
    (hKA : 3*K ≤ 2*A)
    (F : Finset (Submodule ℝ (Fin (r+d) → ℝ)))
    (I : Finset (Fin (r+d))) (hI : I.card = r) (u l : ℕ) (hl : d ≤ 2^l)
    (hRank : ∀ U ∈ F, Module.finrank ℝ U = r)
    (hGood : ∀ U ∈ F, coordinateSubsetGood U I)
    (hSpan : ∀ U ∈ F, Submodule.span ℝ (↑(signCubeIntersection U) : Set (Fin (r+d) → ℝ)) = U)
    (hDense : ∀ U ∈ F, 2^(r-u) ≤ (signCubeIntersection U).card) :
    F.card ≤ 2^(r*(2*u+3)+interpExponent r d u K A l) := by
  classical
  let J := Finset.univ \ I
  have hJ : J.card = d := by simp [J, Finset.card_sdiff_of_subset (Finset.subset_univ I), hI]
  let p : Fin r ↪ Fin (r+d) := subsetEmbedding I hI
  let q : Fin d ↪ Fin (r+d) := subsetEmbedding J hJ
  have hcover : ∀ j : Fin (r+d), (∃ i, p i = j) ∨ (∃ i, q i = j) := by
    intro j
    by_cases hj : j ∈ I
    · exact Or.inl (subsetEmbedding_surjective_on I hI j hj)
    · exact Or.inr (subsetEmbedding_surjective_on J hJ j (by simp [J,hj]))
  let rep : (U : F) → GraphRep U.val p q := fun U =>
    makeGraphRep U.val p q (hRank U.val U.property)
      (projLin_injOn_of_good U.val I hI (hGood U.val U.property))
  let G := (Finset.univ : Finset F).image (fun U => (rep U).graph)
  have hG : G.card = F.card := by
    have hinj : Function.Injective (fun U : F => (rep U).graph) := by
      intro U V he
      exact Subtype.ext (graphRep_determines_subspace hcover (rep U) (rep V) he)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  rw [← hG]
  apply dense_sign_graph_entropy scheme hKA G graphSigns u l hl
  · intro g _ x hx
    exact (mem_graphSigns g x).mp hx |>.1
  · intro g _ x hx
    exact (mem_graphSigns g x).mp hx |>.2
  · intro g hg
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hg
    exact graphSigns_spanning U.val p q (rep U) (hSpan U.val U.property)
  · intro g hg
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hg
    exact (hDense U.val U.property).trans
      (graphSigns_dense U.val p q (rep U)
        (projLin_injOn_of_good U.val I hI (hGood U.val U.property)))

/-- Final exact finite entropy bound for dense sign-spanned real subspaces.
The factor 2^(r+d) accounts for the choice of a pivot-coordinate subset. -/
theorem dense_sign_subspace_entropy {K A : ℕ} (scheme : CompressionScheme r K)
    (hKA : 3*K ≤ 2*A)
    (F : Finset (Submodule ℝ (Fin (r+d) → ℝ))) (u l : ℕ) (hl : d ≤ 2^l)
    (hRank : ∀ U ∈ F, Module.finrank ℝ U = r)
    (hSpan : ∀ U ∈ F, Submodule.span ℝ (↑(signCubeIntersection U) : Set (Fin (r+d) → ℝ)) = U)
    (hDense : ∀ U ∈ F, 2^(r-u) ≤ (signCubeIntersection U).card) :
    F.card ≤ 2^(r+d+r*(2*u+3)+interpExponent r d u K A l) := by
  classical
  let D := (Finset.univ : Finset (Fin (r+d))).powersetCard r
  let P (I : Finset (Fin (r+d))) := F.filter (fun U => coordinateSubsetGood U I)
  have hCover : F ⊆ D.biUnion P := by
    intro U hU
    obtain ⟨I,hI,hG⟩ := exists_good_coordinate_subset U (hRank U hU)
    exact Finset.mem_biUnion.mpr
      ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I,hI⟩, Finset.mem_filter.mpr ⟨hU,hG⟩⟩
  let E := r*(2*u+3)+interpExponent r d u K A l
  have hP : ∀ I ∈ D, (P I).card ≤ 2^E := by
    intro I hI
    exact fixed_coordinate_entropy scheme hKA (P I) I (Finset.mem_powersetCard.mp hI).2 u l hl
      (fun U hU => hRank U (Finset.mem_filter.mp hU).1)
      (fun U hU => (Finset.mem_filter.mp hU).2)
      (fun U hU => hSpan U (Finset.mem_filter.mp hU).1)
      (fun U hU => hDense U (Finset.mem_filter.mp hU).1)
  have hD : D.card ≤ 2^(r+d) := by
    have hsubset : D ⊆ (Finset.univ : Finset (Fin (r+d))).powerset := by
      intro I hI
      exact Finset.mem_powerset.mpr (Finset.subset_univ I)
    exact (Finset.card_le_card hsubset).trans_eq (by simp [Finset.card_powerset])
  calc
    F.card ≤ (D.biUnion P).card := Finset.card_le_card hCover
    _ ≤ ∑ I ∈ D, (P I).card := Finset.card_biUnion_le
    _ ≤ ∑ _I ∈ D, 2^E := Finset.sum_le_sum hP
    _ = D.card * 2^E := by simp
    _ ≤ 2^(r+d) * 2^E := Nat.mul_le_mul_right _ hD
    _ = 2^(r+d+r*(2*u+3)+interpExponent r d u K A l) := by
      rw [← pow_add]
      dsimp [E]
      congr 1
      ring

/-- Every sign-spanned subspace is the span of a subset of the finite
sign cube. This finset includes all and only such subspaces. -/
def allSignSpans (n : ℕ) : Finset (Submodule ℝ (Fin n → ℝ)) := by
  classical
  exact (signVectors n).powerset.image
    (fun S : Finset (Fin n → ℝ) => Submodule.span ℝ (↑S : Set (Fin n → ℝ)))

theorem mem_allSignSpans (U : Submodule ℝ (Fin n → ℝ)) :
    U ∈ allSignSpans n ↔ Submodule.span ℝ (↑(signCubeIntersection U) : Set (Fin n → ℝ)) = U := by
  classical
  unfold allSignSpans
  constructor
  · intro h
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp h
    have hs : S ⊆ signCubeIntersection (Submodule.span ℝ (↑S : Set (Fin n → ℝ))) := by
      intro x hx
      exact (mem_signCubeIntersection_iff _ _).mpr
        ⟨(mem_signVectors x).mp ((Finset.mem_powerset.mp hS) hx),
          Submodule.subset_span hx⟩
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      exact (mem_signCubeIntersection_iff _ _).mp hx |>.2
    · exact Submodule.span_mono hs
  · intro h
    refine Finset.mem_image.mpr ⟨signCubeIntersection U, Finset.mem_powerset.mpr ?_, h⟩
    intro x hx
    exact (mem_signVectors x).mpr ((mem_signCubeIntersection_iff U x).mp hx).1

def denseSignSubspaces (r d u : ℕ) : Finset (Submodule ℝ (Fin (r+d) → ℝ)) := by
  classical
  exact (allSignSpans (r+d)).filter (fun U =>
    Module.finrank ℝ U = r ∧ 2^(r-u) ≤ (signCubeIntersection U).card)

theorem mem_denseSignSubspaces (U : Submodule ℝ (Fin (r+d) → ℝ)) (u : ℕ) :
    U ∈ denseSignSubspaces r d u ↔
      (Submodule.span ℝ (↑(signCubeIntersection U) : Set (Fin (r+d) → ℝ)) = U) ∧
      Module.finrank ℝ U = r ∧ 2^(r-u) ≤ (signCubeIntersection U).card := by
  classical
  simp [denseSignSubspaces, mem_allSignSpans]

/-- Uniform entropy estimate for the explicit finite family of all dense
sign-spanned subspaces, with exact binary depth ⌈log₂ d⌉. -/
theorem all_dense_sign_subspace_entropy {K A : ℕ} (scheme : CompressionScheme r K)
    (hKA : 3*K ≤ 2*A) (d u : ℕ) :
    (denseSignSubspaces r d u).card ≤
      2^(r+d+r*(2*u+3)+interpExponent r d u K A (Nat.clog 2 d)) := by
  apply dense_sign_subspace_entropy scheme hKA _ u (Nat.clog 2 d)
    (Nat.le_pow_clog (by decide) d)
  · intro U hU
    exact ((mem_denseSignSubspaces U u).mp hU).2.1
  · intro U hU
    exact ((mem_denseSignSubspaces U u).mp hU).1
  · intro U hU
    exact ((mem_denseSignSubspaces U u).mp hU).2.2

/-- Concrete eight-base version with integer constants and no real
logarithm rounding. The coefficient of u is 36d+3.5r up to flooring,
and the depth overhead is 17d⌈log₂ d⌉. -/
theorem all_dense_sign_subspace_entropy8 (scheme : CompressionScheme r 8)
    (d u : ℕ) :
    (denseSignSubspaces r d u).card ≤
      2^(r+d+r*(2*u+3)+r+d+(3*r*u)/2+36*d*(u+1)+17*d*Nat.clog 2 d) := by
  have h := all_dense_sign_subspace_entropy (A := 12) scheme (by decide) d u
  apply h.trans_eq
  congr 1
  unfold interpExponent
  have h1 : r*(3*u) = 3*r*u := by ring
  rw [h1]
  ring

/-- Ambient-dimension formulation, convenient when the first k grid
coordinates are followed by a variable number of slack coordinates. -/
def denseSignSubspacesIn (n r u : ℕ) : Finset (Submodule ℝ (Fin n → ℝ)) := by
  classical
  exact (allSignSpans n).filter (fun U =>
    Module.finrank ℝ U = r ∧ 2^(r-u) ≤ (signCubeIntersection U).card)

theorem mem_denseSignSubspacesIn (U : Submodule ℝ (Fin n → ℝ)) (r u : ℕ) :
    U ∈ denseSignSubspacesIn n r u ↔
      (Submodule.span ℝ (↑(signCubeIntersection U) : Set (Fin n → ℝ)) = U) ∧
      Module.finrank ℝ U = r ∧ 2^(r-u) ≤ (signCubeIntersection U).card := by
  classical
  simp [denseSignSubspacesIn, mem_allSignSpans]

def entropyExponent8 (n r u : ℕ) : ℕ :=
  n+r*(2*u+3)+r+(n-r)+(3*r*u)/2+36*(n-r)*(u+1)+17*(n-r)*Nat.clog 2 (n-r)

theorem denseSignSubspacesIn_card8 (scheme : CompressionScheme r 8)
    (n u : ℕ) (hr : r ≤ n) :
    (denseSignSubspacesIn n r u).card ≤ 2^(entropyExponent8 n r u) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
  simpa [denseSignSubspacesIn, denseSignSubspaces, entropyExponent8]
    using all_dense_sign_subspace_entropy8 scheme d u

#print axioms exists_good_coordinate_subset
#print axioms graphRep_determines_subspace
#print axioms graphSigns_spanning
#print axioms fixed_coordinate_entropy
#print axioms dense_sign_subspace_entropy
#print axioms mem_allSignSpans
#print axioms all_dense_sign_subspace_entropy
#print axioms all_dense_sign_subspace_entropy8
#print axioms denseSignSubspacesIn_card8

end
end Vu.StubbornSubspaceEntropy
