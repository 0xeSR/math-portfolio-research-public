module

public import Vu.StubbornLittlewoodOfford
public import Vu.StubbornProjectionExistence

@[expose] public section

/-! Remove coordinate axes already contained in a real subspace. The sign-cube
section density relative to its dimension and the ambient codimension are
unchanged. This avoids any inverse bound for dense approximate relations. -/
namespace Vu.StubbornAxisQuotient

open Finset Module
open scoped BigOperators
open Vu.StubbornLittlewoodOfford
noncomputable section
open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def nonAxis (U : Submodule ℝ (ι → ℝ)) (i : ι) : Prop := Pi.basisFun ℝ ι i ∉ U

abbrev NonAxis (U : Submodule ℝ (ι → ℝ)) := {i // nonAxis U i}
abbrev Axis (U : Submodule ℝ (ι → ℝ)) := {i // ¬nonAxis U i}

def restrictAxis (U : Submodule ℝ (ι → ℝ)) (x : ι → ℝ) : NonAxis U → ℝ :=
  fun i => x i.1

def extendAxis (U : Submodule ℝ (ι → ℝ)) :
    (NonAxis U → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := if h : nonAxis U i then x ⟨i,h⟩ else 0
  map_add' x y := by
    funext i
    by_cases h : nonAxis U i <;> simp [h]
  map_smul' r x := by
    funext i
    by_cases h : nonAxis U i <;> simp [h]

def reducedSpace (U : Submodule ℝ (ι → ℝ)) : Submodule ℝ (NonAxis U → ℝ) :=
  U.comap (extendAxis U)

lemma extend_basis (U : Submodule ℝ (ι → ℝ)) (j : NonAxis U) :
    extendAxis U (Pi.basisFun ℝ (NonAxis U) j) = Pi.basisFun ℝ ι j.1 := by
  funext i
  simp only [extendAxis, LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_apply, Pi.single_apply]
  by_cases h : nonAxis U i
  · simp only [dif_pos h]
    by_cases hij : i = j.1
    · have hsub : (⟨i,h⟩ : NonAxis U) = j := Subtype.ext hij
      simp [hsub,hij]
    · have hsub : (⟨i,h⟩ : NonAxis U) ≠ j := fun hh => hij (congrArg Subtype.val hh)
      simp [hsub,hij]
  · simp only [dif_neg h]
    have hij : i ≠ j.1 := fun hh => h (hh.symm ▸ j.2)
    simp [hij]

lemma difference_mem (U : Submodule ℝ (ι → ℝ)) (x : ι → ℝ) :
    x - extendAxis U (restrictAxis U x) ∈ U := by
  let y := x - extendAxis U (restrictAxis U x)
  let e := Pi.basisFun ℝ ι
  have he : y = ∑ i, y i • e i := by
    simpa only [e, Pi.basisFun_repr] using (e.sum_repr y).symm
  change y ∈ U
  rw [he]
  apply U.sum_mem
  intro i _
  by_cases hi : nonAxis U i
  · have hz : y i = 0 := by
      simp [y, extendAxis, restrictAxis, hi]
    simp [hz]
  · exact U.smul_mem _ (not_not.mp hi)

theorem restrict_mem_iff (U : Submodule ℝ (ι → ℝ)) (x : ι → ℝ) :
    restrictAxis U x ∈ reducedSpace U ↔ x ∈ U := by
  change extendAxis U (restrictAxis U x) ∈ U ↔ x ∈ U
  have hd := difference_mem U x
  constructor
  · intro h
    convert U.add_mem hd h using 1
    abel
  · intro h
    convert U.sub_mem h hd using 1
    abel

theorem reduced_noAxis (U : Submodule ℝ (ι → ℝ)) (j : NonAxis U) :
    Pi.basisFun ℝ (NonAxis U) j ∉ reducedSpace U := by
  intro h
  change extendAxis U (Pi.basisFun ℝ (NonAxis U) j) ∈ U at h
  rw [extend_basis] at h
  exact j.2 h

theorem quotient_finrank_preserved (U : Submodule ℝ (ι → ℝ)) :
    finrank ℝ ((NonAxis U → ℝ) ⧸ reducedSpace U) = finrank ℝ ((ι → ℝ) ⧸ U) := by
  let f := U.mkQ.comp (extendAxis U)
  have hsur : Function.Surjective f := by
    intro q
    obtain ⟨x,rfl⟩ := U.mkQ_surjective q
    refine ⟨restrictAxis U x,?_⟩
    change U.mkQ (extendAxis U (restrictAxis U x)) = U.mkQ x
    apply sub_eq_zero.mp
    rw [← map_sub, ← LinearMap.mem_ker, U.ker_mkQ]
    convert U.neg_mem (difference_mem U x) using 1
    abel
  have hker : LinearMap.ker f = reducedSpace U := by
    rw [LinearMap.ker_comp, U.ker_mkQ]
    rfl
  have h := (f.quotKerEquivOfSurjective hsur).finrank_eq
  rw [hker] at h
  exact h

abbrev GoodMask (U : Submodule ℝ (ι → ℝ)) :=
  {b : ι → Bool // signVector b ∈ U}

noncomputable def splitGoodMask (U : Submodule ℝ (ι → ℝ)) :
    GoodMask U ≃ GoodMask (reducedSpace U) × (Axis U → Bool) :=
  { toFun := fun b =>
      (⟨fun i => b.1 i.1, (restrict_mem_iff U (signVector b.1)).mpr b.2⟩,
       fun i => b.1 i.1)
    invFun := fun p =>
      ⟨fun i => if h : nonAxis U i then p.1.1 ⟨i,h⟩ else p.2 ⟨i,h⟩,
        (restrict_mem_iff U _).mp (by
          change signVector (fun i : NonAxis U =>
            if h : nonAxis U i.1 then p.1.1 ⟨i.1,h⟩ else p.2 ⟨i.1,h⟩) ∈ reducedSpace U
          have hf : (fun i : NonAxis U => if h : nonAxis U i.1 then p.1.1 ⟨i.1,h⟩ else p.2 ⟨i.1,h⟩) = p.1.1 := by
            funext i
            simp [i.2]
          rw [hf]
          exact p.1.2)⟩
    left_inv := fun b => by
      apply Subtype.ext
      funext i
      by_cases h : nonAxis U i <;> simp [h]
    right_inv := fun p => by
      apply Prod.ext
      · apply Subtype.ext
        funext i
        simp [i.2]
      · funext i
        simp [i.2] }

theorem cubeCard_factor (U : Submodule ℝ (ι → ℝ)) :
    (cubeSection U).card = (cubeSection (reducedSpace U)).card * 2^(Fintype.card (Axis U)) := by
  have h := Fintype.card_congr (splitGoodMask U)
  change Fintype.card {b : ι → Bool // signVector b ∈ U} =
    Fintype.card (GoodMask (reducedSpace U) × (Axis U → Bool)) at h
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool] at h
  simpa only [GoodMask, Fintype.card_subtype, cubeSection] using h

theorem reduced_density (U : Submodule ℝ (ι → ℝ)) (u : ℕ)
    (hdense : 2^(finrank ℝ U) ≤ 2^u * (cubeSection U).card) :
    2^(finrank ℝ (reducedSpace U)) ≤ 2^u * (cubeSection (reducedSpace U)).card := by
  let d := finrank ℝ ((ι → ℝ) ⧸ U)
  let a := Fintype.card (Axis U)
  let g := Fintype.card (NonAxis U)
  have h1 := U.finrank_quotient_add_finrank
  have h2 := (reducedSpace U).finrank_quotient_add_finrank
  rw [quotient_finrank_preserved] at h2
  rw [finrank_fintype_fun_eq_card] at h1 h2
  change d+finrank ℝ U = Fintype.card ι at h1
  change d+finrank ℝ (reducedSpace U) = g at h2
  have hag : a = Fintype.card ι - g := Fintype.card_subtype_compl _
  have hg : g ≤ Fintype.card ι := Fintype.card_subtype_le _
  have hd : finrank ℝ U = finrank ℝ (reducedSpace U) + a := by omega
  rw [hd, pow_add, cubeCard_factor] at hdense
  refine Nat.le_of_mul_le_mul_right (c := 2^a) ?_ (by positivity)
  simpa only [a, mul_assoc] using hdense

/-- Arbitrary dense subspace: remove the coordinate axes and retain the same
codimension. The remaining number of coordinates is at most twice that
codimension plus 16·4^u. -/
theorem axis_density_bound (U : Submodule ℝ (ι → ℝ)) (u : ℕ)
    (hdense : 2^(finrank ℝ U) ≤ 2^u * (cubeSection U).card) :
    Fintype.card (NonAxis U) ≤ 2*finrank ℝ ((ι → ℝ) ⧸ U) + 16*4^u := by
  have h := noAxis_density_bound (reducedSpace U) (reduced_noAxis U) u
    (reduced_density U u hdense)
  rwa [quotient_finrank_preserved] at h


/-- The genuinely far approximate relation density gives a codimension bound
without controlling small inverse minors. Axes in U become large coefficients
of the projected linear form and are then removed. -/
theorem far_dense_relation_bound {k : ℕ} (U : Submodule ℝ (Fin k → ℝ))
    (V : Finset (Fin k → Bool)) (t : Fin k → ℝ) (R : ℝ) (hr : 0 ≤ R) (u : ℕ)
    (hV : ∀ b ∈ V, signVector b ∈ U)
    (hwindow : ∀ b ∈ V, |signSum t b| ≤ R)
    (hfar : ∀ i, R < |t i|)
    (hdense : 2^(finrank ℝ U) ≤ 2^u * V.card) :
    k ≤ 2*finrank ℝ ((Fin k → ℝ) ⧸ U) + 18*4^u := by
  classical
  let r := finrank ℝ U
  obtain ⟨p,hp⟩ := Vu.StubbornProjectionExistence.exists_injective_coordinate_projection U
  let P : U →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun x j => x.1 (p j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hP : Function.Injective P := by
    intro x y hxy
    apply Subtype.ext
    exact hp x.2 y.2 hxy
  have hPsur : Function.Surjective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [r]) (f := P)).mp hP
  let E := LinearEquiv.ofBijective P ⟨hP,hPsur⟩
  let L : U →ₗ[ℝ] ℝ := (Vu.StubbornProjectionExistence.coordDualEquiv t).comp U.subtype
  let l : (Fin r → ℝ) →ₗ[ℝ] ℝ := L.comp E.symm.toLinearMap
  let e := Pi.basisFun ℝ (Fin r)
  let z : Fin r → ℝ := fun j => l (e j)
  let projectMask : (Fin k → Bool) → (Fin r → Bool) := fun b j => b (p j)
  have hmask : ∀ b ∈ V, signSum z (projectMask b) = signSum t b := by
    intro b hb
    let x : U := ⟨signVector b,hV b hb⟩
    have hE : E x = signVector (projectMask b) := rfl
    have hsum : signSum z (projectMask b) = l (E x) := by
      have he : E x = ∑ j, signVal (projectMask b j) • e j := by
        have hh := e.sum_repr (E x)
        calc
          E x = ∑ j, E x j • e j := by
            simpa only [e, Pi.basisFun_repr] using hh.symm
          _ = _ := by rw [hE]; rfl
      rw [he, map_sum]
      unfold signSum
      apply sum_congr rfl
      intro j _
      simp [z, smul_eq_mul]
      ring
    rw [hsum]
    change L (E.symm (E x)) = signSum t b
    rw [LinearEquiv.symm_apply_apply]
    change (Vu.StubbornProjectionExistence.coordDualEquiv t) (signVector b) = signSum t b
    rw [Vu.StubbornProjectionExistence.coordDualEquiv_apply]
    rfl
  have hprojectinj : Set.InjOn projectMask (V : Set (Fin k → Bool)) := by
    intro b hb c hc heq
    have hpvec : Vu.StubbornProjectionExistence.coordProject p (signVector b) =
        Vu.StubbornProjectionExistence.coordProject p (signVector c) := by
      ext j
      change signVal (b (p j)) = signVal (c (p j))
      exact congrArg signVal (congrFun heq j)
    have hx := hp (hV b hb) (hV c hc) hpvec
    funext i
    have hi := congrFun hx i
    cases hb' : b i <;> cases hc' : c i <;> simp [signVector, signVal, hb', hc'] at hi ⊢ <;> norm_num at hi
  have himage : V.image projectMask ⊆ signWindow z 0 R := by
    intro c hc
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
    simp only [signWindow, mem_filter, mem_univ, true_and, sub_zero]
    rw [hmask b hb]
    exact hwindow b hb
  have hprojcard : V.card ≤ (signWindow z 0 R).card := by
    rw [← card_image_of_injOn hprojectinj]
    exact card_le_card himage
  have hlarge := largeCoeff_count_of_dense z 0 R hr (fun j => R < |z j|)
    (fun _ hj => hj) u
    (by simpa only [Fintype.card_fin] using hdense.trans (Nat.mul_le_mul_left _ hprojcard))
  have hpaxis : ∀ i : Axis U, ∃ j, p j = i.1 := by
    intro i
    by_cases h : ∃ j, p j = i.1
    · exact h
    exfalso
    have hne : ∀ j, p j ≠ i.1 := fun j heq => h ⟨j,heq⟩
    have hi : Pi.basisFun ℝ (Fin k) i.1 ∈ U := not_not.mp i.2
    have hpr : Vu.StubbornProjectionExistence.coordProject p (Pi.basisFun ℝ (Fin k) i.1) =
        Vu.StubbornProjectionExistence.coordProject p (0 : Fin k → ℝ) := by
      ext j
      simp [Vu.StubbornProjectionExistence.coordProject, Pi.basisFun_apply, Pi.single_apply, hne j]
    have heq := hp hi U.zero_mem hpr
    have hbad := congrFun heq i.1
    norm_num [Pi.basisFun_apply, Pi.single_apply] at hbad
  choose jOf hjOf using hpaxis
  have hzaxis (i : Axis U) : z (jOf i) = t i.1 := by
    let x : U := ⟨Pi.basisFun ℝ (Fin k) i.1,not_not.mp i.2⟩
    have hx : E x = e (jOf i) := by
      ext j
      change (Pi.basisFun ℝ (Fin k) i.1) (p j) = (Pi.basisFun ℝ (Fin r) (jOf i)) j
      rw [Pi.basisFun_apply, Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
      by_cases h : j = jOf i
      · subst j
        simp [hjOf i]
      · have hne : p j ≠ i.1 := fun heq => h (p.injective (heq.trans (hjOf i).symm))
        simp [hne,h]
    change L (E.symm (e (jOf i))) = t i.1
    rw [← hx, LinearEquiv.symm_apply_apply]
    change Vu.StubbornProjectionExistence.coordDualEquiv t (Pi.basisFun ℝ (Fin k) i.1) = t i.1
    rw [Vu.StubbornProjectionExistence.coordDualEquiv_apply]
    simp [Pi.basisFun_apply, Pi.single_apply, mul_ite]
  let f : Axis U → {j : Fin r // R < |z j|} := fun i =>
    ⟨jOf i, by rw [hzaxis]; exact hfar i.1⟩
  have hf : Function.Injective f := by
    intro i i' heq
    apply Subtype.ext
    have hj : jOf i = jOf i' := congrArg Subtype.val heq
    exact (hjOf i).symm.trans ((congrArg p hj).trans (hjOf i'))
  have haxisCount : Fintype.card (Axis U) ≤ 2*4^u :=
    (Fintype.card_le_of_injective f hf).trans hlarge
  have hVcard : V.card ≤ (cubeSection U).card := by
    apply card_le_card
    intro b hb
    simp [cubeSection, hV b hb]
  have hnonAxis := axis_density_bound U u (hdense.trans (Nat.mul_le_mul_left _ hVcard))
  have hsum := Fintype.card_subtype_compl (nonAxis U)
  change Fintype.card (Axis U) = Fintype.card (Fin k) - Fintype.card (NonAxis U) at hsum
  rw [Fintype.card_fin] at hsum
  have hle : Fintype.card (NonAxis U) ≤ k := by
    simpa using Fintype.card_subtype_le (nonAxis U)
  omega

#print axioms far_dense_relation_bound
#print axioms quotient_finrank_preserved
#print axioms cubeCard_factor
#print axioms reduced_density
#print axioms axis_density_bound

end
end Vu.StubbornAxisQuotient
