module

public import Vu.StubbornProjectionExistence
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Data.Fintype.Sigma
@[expose] public section

/-! Exact finite ordered-basis multiplicities for dense sign subsets, and a
finite incidence bound for counting graphs through interpolating bases. -/
namespace Vu.StubbornBasisCounting

open Module Finset
open scoped BigOperators
noncomputable section

variable {r : ℕ}

def Good (S : Finset (Fin r → ℝ)) (i : ℕ) :=
  {v : Fin i → S // LinearIndependent ℝ (fun j => (v j : Fin r → ℝ))}

noncomputable instance goodFintype (S : Finset (Fin r → ℝ)) (i : ℕ) :
    Fintype (Good S i) := by
  classical
  unfold Good
  exact Fintype.ofFinite _

def priorSpan {S : Finset (Fin r → ℝ)} {i : ℕ} (v : Good S i) :
    Submodule ℝ (Fin r → ℝ) :=
  Submodule.span ℝ (Set.range (fun j => (v.val j : Fin r → ℝ)))

theorem priorSpan_rank {S : Finset (Fin r → ℝ)} {i : ℕ} (v : Good S i) :
    Module.finrank ℝ (priorSpan v) = i := by
  unfold priorSpan
  rw [finrank_span_eq_card v.property, Fintype.card_fin]

def Inside {S : Finset (Fin r → ℝ)} {i : ℕ} (v : Good S i) :=
  {x : S // (x : Fin r → ℝ) ∈ priorSpan v}
def Outside {S : Finset (Fin r → ℝ)} {i : ℕ} (v : Good S i) :=
  {x : S // (x : Fin r → ℝ) ∉ priorSpan v}

noncomputable instance insideFintype {S : Finset (Fin r → ℝ)} {i : ℕ} (v : Good S i) :
    Fintype (Inside v) := by
  classical
  unfold Inside
  exact Fintype.ofFinite _
noncomputable instance outsideFintype {S : Finset (Fin r → ℝ)} {i : ℕ} (v : Good S i) :
    Fintype (Outside v) := by
  classical
  unfold Outside
  exact Fintype.ofFinite _

theorem inside_card_le {S : Finset (Fin r → ℝ)} {i : ℕ} (v : Good S i)
    (hSign : ∀ x ∈ S, ∀ j, x j = -1 ∨ x j = 1) :
    Fintype.card (Inside v) ≤ 2 ^ i := by
  classical
  let T := S.filter (fun x => x ∈ priorSpan v)
  have hT : T.card ≤ 2 ^ i := by
    rw [← priorSpan_rank v]
    exact Vu.StubbornProjectionExistence.card_sign_cube_intersection_le
      (priorSpan v) T
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => hSign x (Finset.mem_filter.mp hx).1)
  let hmap : Inside v → T := fun x =>
    ⟨x.val.val, Finset.mem_filter.mpr ⟨x.val.property, x.property⟩⟩
  have hinj : Function.Injective hmap := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : T => z.val) h
  have hcard := Fintype.card_le_of_injective hmap hinj
  rw [Fintype.card_coe] at hcard
  exact hcard.trans hT

theorem outside_card_eq {S : Finset (Fin r → ℝ)} {i : ℕ} (v : Good S i) :
    Fintype.card (Outside v) = S.card - Fintype.card (Inside v) := by
  classical
  exact (@Fintype.card_subtype_compl S _ (fun x : S => (x : Fin r → ℝ) ∈ priorSpan v)
    (insideFintype v) (outsideFintype v)).trans (by
      rw [Fintype.card_coe]
      congr 1)

/-- Ordered independent tuples extend by precisely the choices outside the
current span. Counting via dependent sum records all distinct extensions. -/
def consGood {S : Finset (Fin r → ℝ)} {i : ℕ} :
    (Σ v : Good S i, Outside v) → Good S (i+1) :=
  fun p => ⟨Fin.cons p.2.val p.1.val, by
    have h : (fun j => ((Fin.cons p.2.val p.1.val : Fin (i+1) → S) j : Fin r → ℝ)) =
        Fin.cons (p.2.val.val) (fun j => p.1.val j |>.val) := by
      ext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    rw [h]
    exact p.1.property.finCons p.2.property⟩

theorem consGood_injective {S : Finset (Fin r → ℝ)} {i : ℕ} :
    Function.Injective (consGood (S := S) (i := i)) := by
  intro p q h
  have ht : p.1 = q.1 := by
    apply Subtype.ext
    funext j
    have hh := congrFun (congrArg Subtype.val h) j.succ
    simpa [consGood] using hh
  cases p with
  | mk p x =>
    cases q with
    | mk q y =>
      change p = q at ht
      subst q
      have hx : x = y := by
        apply Subtype.ext
        have hh := congrFun (congrArg Subtype.val h) (0 : Fin (i+1))
        simpa [consGood] using hh
      subst y
      rfl

theorem ordered_tuple_step (S : Finset (Fin r → ℝ)) (i q : ℕ)
    (h : ∀ v : Good S i, q ≤ Fintype.card (Outside v)) :
    Fintype.card (Good S i) * q ≤ Fintype.card (Good S (i+1)) := by
  classical
  have hc := Fintype.card_le_of_injective consGood
    (consGood_injective (S := S) (i := i))
  rw [Fintype.card_sigma] at hc
  apply le_trans _ hc
  calc
    Fintype.card (Good S i) * q = ∑ _v : Good S i, q := by simp
    _ ≤ ∑ v : Good S i, Fintype.card (Outside v) :=
      Finset.sum_le_sum (fun v _ => h v)

theorem good_zero_card_pos (S : Finset (Fin r → ℝ)) :
    1 ≤ Fintype.card (Good S 0) := by
  classical
  have v : Good S 0 := ⟨fun j => Fin.elim0 j, by
    apply linearIndependent_empty_type⟩
  exact Fintype.card_pos_iff.mpr ⟨v⟩

theorem outside_nonempty_of_span_top {S : Finset (Fin r → ℝ)} {i : ℕ}
    (v : Good S i) (hSpan : Submodule.span ℝ (↑S : Set (Fin r → ℝ)) = ⊤)
    (hir : i < r) : Nonempty (Outside v) := by
  classical
  by_contra! h
  have hs : (↑S : Set (Fin r → ℝ)) ⊆ priorSpan v := by
    intro x hx
    by_contra hx'
    exact h.false ⟨⟨x, hx⟩, hx'⟩
  have ht : priorSpan v = ⊤ := by
    have hle := Submodule.span_le.mpr hs
    rw [hSpan] at hle
    exact top_le_iff.mp hle
  have hr := priorSpan_rank v
  rw [ht, finrank_top] at hr
  simp at hr
  omega

theorem ordered_tuple_nondecreasing (S : Finset (Fin r → ℝ))
    (hSpan : Submodule.span ℝ (↑S : Set (Fin r → ℝ)) = ⊤) {i j : ℕ}
    (hij : i ≤ j) (hjr : j ≤ r) :
    Fintype.card (Good S i) ≤ Fintype.card (Good S j) := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have hh := ordered_tuple_step S j 1 (fun v =>
      Fintype.card_pos_iff.mpr (outside_nonempty_of_span_top v hSpan (by omega)))
    rw [Nat.mul_one] at hh
    exact (ih (by omega)).trans hh

/-- In the first m steps, each partial tuple has at least 2^m extensions,
when the sign subset has at least 2^(m+1) points. -/
theorem dense_partial_tuple_count (S : Finset (Fin r → ℝ)) {m : ℕ}
    (hSign : ∀ x ∈ S, ∀ j, x j = -1 ∨ x j = 1)
    (hDense : 2^(m+1) ≤ S.card) :
    ∀ i ≤ m, 2^(m*i) ≤ Fintype.card (Good S i) := by
  intro i
  induction i with
  | zero => simpa using good_zero_card_pos S
  | succ i ih =>
    intro hi
    have hbranch : ∀ v : Good S i, 2^m ≤ Fintype.card (Outside v) := by
      intro v
      have hin := (inside_card_le v hSign).trans
        (Nat.pow_le_pow_right (by decide) (show i ≤ m by omega) : 2^i ≤ 2^m)
      rw [outside_card_eq]
      rw [pow_succ] at hDense
      omega
    have hs := ordered_tuple_step S i (2^m) hbranch
    rw [Nat.mul_succ, pow_add]
    exact (Nat.mul_le_mul_right _ (ih (by omega))).trans hs

/-- A dense spanning sign subset admits at least 2^(m²) ordered bases
where m=r−(u+1), given cardinality at least 2^(r−u). -/
theorem dense_ordered_basis_count (S : Finset (Fin r → ℝ)) (u : ℕ)
    (hSign : ∀ x ∈ S, ∀ j, x j = -1 ∨ x j = 1)
    (hSpan : Submodule.span ℝ (↑S : Set (Fin r → ℝ)) = ⊤)
    (hDense : 2^(r-u) ≤ S.card) :
    2^((r-(u+1))*(r-(u+1))) ≤ Fintype.card (Good S r) := by
  let m := r-(u+1)
  have hmr : m ≤ r := by omega
  have hmono := ordered_tuple_nondecreasing S hSpan hmr (le_refl r)
  change 2^(m*m) ≤ _
  by_cases hm : m = 0
  · simpa [hm] using (good_zero_card_pos S).trans
      (ordered_tuple_nondecreasing S hSpan (Nat.zero_le r) (le_refl r))
  · have hd : m+1 = r-u := by omega
    exact (dense_partial_tuple_count S hSign (hd ▸ hDense) m (le_refl m)).trans hmono

/-- Full ordered-basis multiplicity ratio: all r×r sign arrays divided by
the number of bases cost at most 2^(r(2u+3)). Written without division. -/
theorem dense_ordered_basis_ratio (S : Finset (Fin r → ℝ)) (u : ℕ)
    (hSign : ∀ x ∈ S, ∀ j, x j = -1 ∨ x j = 1)
    (hSpan : Submodule.span ℝ (↑S : Set (Fin r → ℝ)) = ⊤)
    (hDense : 2^(r-u) ≤ S.card) :
    2^(r*r) ≤ Fintype.card (Good S r) * 2^(r*(2*u+3)) := by
  have hb := dense_ordered_basis_count S u hSign hSpan hDense
  let m := r-(u+1)
  have hpow : r*r ≤ m*m + r*(2*u+3) := by
    dsimp [m]
    by_cases h : r ≤ u+1
    · have hz : r-(u+1) = 0 := by omega
      rw [hz]
      nlinarith
    · have hs : r-(u+1)+(u+1) = r := by omega
      nlinarith
  calc
    2^(r*r) ≤ 2^(m*m + r*(2*u+3)) := Nat.pow_le_pow_right (by decide) hpow
    _ = 2^(m*m) * 2^(r*(2*u+3)) := pow_add ..
    _ ≤ Fintype.card (Good S r) * 2^(r*(2*u+3)) := Nat.mul_le_mul_right _ hb

/-- Finite incidence counting. For every graph at least N admissible
bases, and for every basis at most R interpolation outputs; the basis
and output together identify the graph. -/
theorem graph_count_division {G W Y : Type*}
    (graphs : Finset G) (bases : Finset W)
    (good : G → Finset W) (allowed : W → Finset Y) (output : G → W → Y)
    (N R : ℕ)
    (hN : ∀ g ∈ graphs, N ≤ (good g).card)
    (hR : ∀ w ∈ bases, (allowed w).card ≤ R)
    (hgood : ∀ g ∈ graphs, good g ⊆ bases)
    (hout : ∀ g ∈ graphs, ∀ w ∈ good g, output g w ∈ allowed w)
    (hdet : ∀ g ∈ graphs, ∀ h ∈ graphs, ∀ w ∈ good g, w ∈ good h →
      output g w = output h w → g = h) :
    graphs.card * N ≤ bases.card * R := by
  classical
  let P := graphs.sigma good
  let Q := bases.sigma allowed
  let f : (Σ _ : G, W) → (Σ _ : W, Y) := fun p => ⟨p.2, output p.1 p.2⟩
  have hf : ∀ p ∈ P, f p ∈ Q := by
    intro p hp
    obtain ⟨hg,hw⟩ := Finset.mem_sigma.mp hp
    exact Finset.mem_sigma.mpr ⟨hgood p.1 hg hw, hout p.1 hg p.2 hw⟩
  have hinj : Set.InjOn f (↑P : Set (Σ _ : G, W)) := by
    rintro ⟨g,w⟩ hp ⟨h,z⟩ hq he
    obtain ⟨hg,hw⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hh,hz⟩ := Finset.mem_sigma.mp hq
    have hwz : w = z := congrArg (fun p : Σ _ : W, Y => p.1) he
    subst z
    have ho : output g w = output h w :=
      congrArg (fun p : Σ _ : W, Y => p.2) he
    rw [hdet g hg h hh w hw hz ho]
  have hc := Finset.card_le_card_of_injOn f hf hinj
  calc
    graphs.card * N = ∑ _g ∈ graphs, N := by simp
    _ ≤ ∑ g ∈ graphs, (good g).card := Finset.sum_le_sum hN
    _ = P.card := (Finset.card_sigma graphs good).symm
    _ ≤ Q.card := hc
    _ = ∑ w ∈ bases, (allowed w).card := Finset.card_sigma bases allowed
    _ ≤ ∑ _w ∈ bases, R := Finset.sum_le_sum hR
    _ = bases.card * R := by simp

/-- Equality on a full independent coordinate basis determines a linear map. -/
theorem interpolation_unique {d : ℕ}
    (w : Fin r → (Fin r → ℝ)) (hw : LinearIndependent ℝ w)
    (g h : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (he : ∀ i, g (w i) = h (w i)) : g = h := by
  have hSpan : Submodule.span ℝ (Set.range w) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hw]
    simp
  have hsub : Submodule.span ℝ (Set.range w) ≤ LinearMap.ker (g-h) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change w i ∈ LinearMap.ker (g-h)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, he, sub_self]
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span ℝ (Set.range w) := by
    rw [hSpan]
    trivial
  have hx' := hsub hx
  rw [LinearMap.mem_ker, LinearMap.sub_apply] at hx'
  exact sub_eq_zero.mp hx'

/-- All sign coordinate vectors and all r×r ordered sign arrays. -/
def signVectors (r : ℕ) : Finset (Fin r → ℝ) :=
  Fintype.piFinset (fun _ => ({-1, 1} : Finset ℝ))
def signArrays (r : ℕ) : Finset (Fin r → Fin r → ℝ) :=
  Fintype.piFinset (fun _ => signVectors r)

theorem signVectors_card (r : ℕ) : (signVectors r).card = 2^r := by
  classical
  have he : ({-1,1} : Finset ℝ).card = 2 := by norm_num
  rw [signVectors, Fintype.card_piFinset_const, he]

theorem mem_signVectors (x : Fin r → ℝ) :
    x ∈ signVectors r ↔ ∀ i, x i = -1 ∨ x i = 1 := by
  classical
  simp [signVectors, Fintype.mem_piFinset]

theorem signArrays_card (r : ℕ) : (signArrays r).card = 2^(r*r) := by
  rw [signArrays, Fintype.card_piFinset_const, signVectors_card, pow_mul]

def validOrderedBases (S : Finset (Fin r → ℝ)) : Finset (Fin r → Fin r → ℝ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin r => S)).filter
    (fun w : Fin r → Fin r → ℝ => LinearIndependent ℝ w)

theorem mem_validOrderedBases (S : Finset (Fin r → ℝ)) (w : Fin r → Fin r → ℝ) :
    w ∈ validOrderedBases S ↔ (∀ i, w i ∈ S) ∧ LinearIndependent ℝ w := by
  classical
  simp [validOrderedBases, Fintype.mem_piFinset]

theorem validOrderedBases_card_ge (S : Finset (Fin r → ℝ)) :
    Fintype.card (Good S r) ≤ (validOrderedBases S).card := by
  classical
  let f : Good S r → validOrderedBases S := fun v => ⟨
      (fun i => (v.val i : Fin r → ℝ)), (mem_validOrderedBases S _).mpr
        ⟨(fun i => (v.val i).property), v.property⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrFun (congrArg (fun z : validOrderedBases S => z.val) h) i
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem validOrderedBases_subset_signArrays (S : Finset (Fin r → ℝ))
    (hSign : ∀ x ∈ S, ∀ j, x j = -1 ∨ x j = 1) :
    validOrderedBases S ⊆ signArrays r := by
  classical
  intro w hw
  obtain ⟨hs, _⟩ := (mem_validOrderedBases S w).mp hw
  apply Fintype.mem_piFinset.mpr
  intro i
  exact (mem_signVectors (w i)).mpr (hSign (w i) (hs i))

/-- The graph count from §1: given a finite collection of linear graphs with
dense spanning sign sections, and a bound R on allowed interpolation output
arrays per ordered sign array, its size is at most 2^(r(2u+3)) * R.
No assumption of uniqueness of a selected ordered basis is used. -/
theorem dense_sign_graph_count {d : ℕ}
    (graphs : Finset ((Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
    (S : ((Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) → Finset (Fin r → ℝ))
    (allowed : (Fin r → Fin r → ℝ) → Finset (Fin r → Fin d → ℝ))
    (u R : ℕ)
    (hSign : ∀ g ∈ graphs, ∀ x ∈ S g, ∀ j, x j = -1 ∨ x j = 1)
    (hSpan : ∀ g ∈ graphs, Submodule.span ℝ (↑(S g) : Set (Fin r → ℝ)) = ⊤)
    (hDense : ∀ g ∈ graphs, 2^(r-u) ≤ (S g).card)
    (hR : ∀ w ∈ signArrays r, (allowed w).card ≤ R)
    (hAllowed : ∀ g ∈ graphs, ∀ w ∈ validOrderedBases (S g),
      (fun i => g (w i)) ∈ allowed w) :
    graphs.card ≤ 2^(r*(2*u+3)) * R := by
  classical
  let m := r-(u+1)
  let N := 2^(m*m)
  have hi : graphs.card * N ≤ (signArrays r).card * R :=
    graph_count_division graphs (signArrays r)
      (fun g => validOrderedBases (S g)) allowed
      (fun g w i => g (w i)) N R
      (fun g hg => (dense_ordered_basis_count (S g) u (hSign g hg)
        (hSpan g hg) (hDense g hg)).trans (validOrderedBases_card_ge (S g)))
      hR
      (fun g hg => validOrderedBases_subset_signArrays (S g) (hSign g hg))
      hAllowed
      (fun g _ h _ w hw _ he =>
        interpolation_unique w ((mem_validOrderedBases (S g) w).mp hw).2 g h (congrFun he))
  rw [signArrays_card] at hi
  have hpow : r*r ≤ m*m + r*(2*u+3) := by
    dsimp [m]
    by_cases h : r ≤ u+1
    · have hz : r-(u+1) = 0 := by omega
      rw [hz]
      nlinarith
    · have hs : r-(u+1)+(u+1) = r := by omega
      nlinarith
  have hh : 2^(r*r) ≤ N * 2^(r*(2*u+3)) := by
    dsimp [N]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hpow
  have hc : graphs.card * N ≤ (2^(r*(2*u+3))*R) * N := by
    calc
      graphs.card * N ≤ 2^(r*r) * R := hi
      _ ≤ (N * 2^(r*(2*u+3))) * R := Nat.mul_le_mul_right R hh
      _ = (2^(r*(2*u+3))*R) * N := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hc (by dsimp [N]; positivity)

#print axioms dense_ordered_basis_count
#print axioms dense_ordered_basis_ratio
#print axioms graph_count_division
#print axioms interpolation_unique
#print axioms validOrderedBases_card_ge
#print axioms dense_sign_graph_count

end
end Vu.StubbornBasisCounting
