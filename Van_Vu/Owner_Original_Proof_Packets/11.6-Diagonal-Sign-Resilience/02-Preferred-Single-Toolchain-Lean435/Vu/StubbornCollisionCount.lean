module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Vu.PortSupport
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Exact finite sample-count Cauchy--Schwarz, requiring no analytic
Fourier inversion on a torsion-free additive group. -/
namespace Vu.StubbornCollisionCount
open Finset
open scoped BigOperators
noncomputable section

variable {G α β : Type*} [AddCommGroup G] [DecidableEq G]
variable [Fintype α] [Fintype β]

def fiberCount (f : α → G) (a : G) : ℕ :=
  (univ.filter fun x => f x = a).card

def sumMap (f : α → G) (g : β → G) (p : α × β) : G := f p.1 + g p.2

def diffMap (f : α → G) (p : α × α) : G := f p.1 - f p.2

def sumCount (f : α → G) (g : β → G) (a : G) : ℕ :=
  fiberCount (sumMap f g) a

def collisionCount (f : α → G) : ℕ := fiberCount (diffMap f) 0

theorem sumCount_eq_fibers (f : α → G) (g : β → G) (a : G)
    (S : Finset G) (hS : ∀ x : α, f x ∈ S) :
    sumCount f g a = ∑ t ∈ S, fiberCount f t * fiberCount g (a-t) := by
  classical
  let P : Finset (α × β) := univ.filter fun p => f p.1 + g p.2 = a
  have hm : (P : Set (α × β)).MapsTo (fun p => f p.1) S := fun p _ => hS p.1
  change P.card = _
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro t _
  have hP : (P.filter fun p => f p.1 = t) =
      (univ.filter fun x => f x = t) ×ˢ (univ.filter fun y => g y = a-t) := by
    ext p
    rcases p with ⟨x,y⟩
    simp [P, and_comm, and_left_comm, eq_sub_iff_add_eq, add_comm]
    aesop
  rw [hP, card_product]
  rfl

theorem collision_eq_fibers (f : α → G) (S : Finset G)
    (hS : ∀ x : α, f x ∈ S) :
    collisionCount f = ∑ t ∈ S, (fiberCount f t)^2 := by
  have hc : collisionCount f = sumCount f (fun x => -f x) 0 := by
    unfold collisionCount sumCount
    congr 1
    funext p
    simp [diffMap, sumMap, sub_eq_add_neg]
  rw [hc, sumCount_eq_fibers f (fun x => -f x) 0 S hS]
  apply sum_congr rfl
  intro t _
  have h : fiberCount (fun x => -f x) (0-t) = fiberCount f t := by
    unfold fiberCount
    simp only [zero_sub, neg_inj]
  rw [h, pow_two]

theorem sumCount_sq_le_collisions (f : α → G) (g : β → G) (a : G) :
    (sumCount f g a)^2 ≤ collisionCount f * collisionCount g := by
  classical
  let S : Finset G := univ.image f ∪ (univ.image g).image fun t => a-t
  have hf : ∀ x, f x ∈ S := fun x => mem_union_left _ (mem_image_of_mem _ (mem_univ x))
  let e : G ↪ G := ⟨fun t => a-t, fun x y he => by simpa using he⟩
  have hg : ∀ y, g y ∈ S.map e := by
    intro y
    refine mem_map.mpr ⟨a-g y, mem_union_right _ (mem_image.mpr ⟨g y,mem_image_of_mem _ (mem_univ y),rfl⟩),?_⟩
    change a-(a-g y) = g y
    abel
  rw [sumCount_eq_fibers f g a S hf, collision_eq_fibers f S hf,
    collision_eq_fibers g (S.map e) hg, sum_map]
  exact sum_mul_sq_le_sq_mul_sq S (fiberCount f) (fun t => fiberCount g (a-t))


omit [AddCommGroup G] in
theorem fiberCount_equiv (e : α ≃ β) (f : β → G) (a : G) :
    fiberCount (f ∘ e) a = fiberCount f a := by
  classical
  unfold fiberCount
  apply card_bij' (fun x _ => e x) (fun y _ => e.symm y)
  · intro x hx
    simpa [Function.comp_def] using hx
  · intro y hy
    simpa [Function.comp_def] using hy
  · intro x _
    exact e.symm_apply_apply x
  · intro y _
    exact e.apply_symm_apply y

theorem collisionCount_equiv (e : α ≃ β) (f : β → G) :
    collisionCount (f ∘ e) = collisionCount f := by
  unfold collisionCount
  exact fiberCount_equiv (Equiv.prodCongr e e) (diffMap f) 0

def regroup : ((α × β) × (α × β)) ≃ ((α × α) × (β × β)) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv := by intro p; rcases p with ⟨⟨a,b⟩,⟨a',b'⟩⟩; rfl
  right_inv := by intro p; rcases p with ⟨⟨a,a'⟩,⟨b,b'⟩⟩; rfl

omit [DecidableEq G] [Fintype α] [Fintype β] in
theorem diff_sumMap (f : α → G) (g : β → G) :
    diffMap (sumMap f g) = (sumMap (diffMap f) (diffMap g)) ∘ regroup := by
  funext p
  simp [diffMap, sumMap, regroup, Function.comp_def]
  abel

theorem collision_sumMap (f : α → G) (g : β → G) :
    collisionCount (sumMap f g) = sumCount (diffMap f) (diffMap g) 0 := by
  unfold collisionCount sumCount
  rw [diff_sumMap]
  exact fiberCount_equiv regroup _ _

theorem collision_diff_sumMap (f : α → G) (g : β → G) :
    collisionCount (diffMap (sumMap f g)) =
      collisionCount (sumMap (diffMap f) (diffMap g)) := by
  rw [diff_sumMap]
  exact collisionCount_equiv regroup _

theorem collision_sum_sq_le (f : α → G) (g : β → G) :
    (collisionCount (sumMap f g))^2 ≤
      collisionCount (diffMap f) * collisionCount (diffMap g) := by
  rw [collision_sumMap]
  exact sumCount_sq_le_collisions _ _ _


theorem four_collision_bound {α1 α2 α3 α4 : Type*}
    [Fintype α1] [Fintype α2] [Fintype α3] [Fintype α4]
    (f1 : α1 → G) (f2 : α2 → G) (f3 : α3 → G) (f4 : α4 → G) :
    (collisionCount (sumMap (sumMap f1 f2) (sumMap f3 f4)))^4 ≤
      (collisionCount (diffMap (diffMap f1)) * collisionCount (diffMap (diffMap f2))) *
      (collisionCount (diffMap (diffMap f3)) * collisionCount (diffMap (diffMap f4))) := by
  have h0 := collision_sum_sq_le (sumMap f1 f2) (sumMap f3 f4)
  rw [collision_diff_sumMap, collision_diff_sumMap] at h0
  have h1 := collision_sum_sq_le (diffMap f1) (diffMap f2)
  have h2 := collision_sum_sq_le (diffMap f3) (diffMap f4)
  calc
    _ = ((collisionCount (sumMap (sumMap f1 f2) (sumMap f3 f4)))^2)^2 := by ring
    _ ≤ (collisionCount (sumMap (diffMap f1) (diffMap f2)) *
        collisionCount (sumMap (diffMap f3) (diffMap f4)))^2 :=
      Nat.pow_le_pow_left h0 2
    _ = (collisionCount (sumMap (diffMap f1) (diffMap f2)))^2 *
        (collisionCount (sumMap (diffMap f3) (diffMap f4)))^2 := by ring
    _ ≤ _ := Nat.mul_le_mul h1 h2

theorem eight_sum_bound {α1 α2 α3 α4 α5 α6 α7 α8 : Type*}
    [Fintype α1] [Fintype α2] [Fintype α3] [Fintype α4]
    [Fintype α5] [Fintype α6] [Fintype α7] [Fintype α8]
    (f1 : α1 → G) (f2 : α2 → G) (f3 : α3 → G) (f4 : α4 → G)
    (f5 : α5 → G) (f6 : α6 → G) (f7 : α7 → G) (f8 : α8 → G) (a : G) :
    (sumCount (sumMap (sumMap f1 f2) (sumMap f3 f4))
      (sumMap (sumMap f5 f6) (sumMap f7 f8)) a)^8 ≤
      ((collisionCount (diffMap (diffMap f1)) * collisionCount (diffMap (diffMap f2))) *
       (collisionCount (diffMap (diffMap f3)) * collisionCount (diffMap (diffMap f4)))) *
      ((collisionCount (diffMap (diffMap f5)) * collisionCount (diffMap (diffMap f6))) *
       (collisionCount (diffMap (diffMap f7)) * collisionCount (diffMap (diffMap f8)))) := by
  let L := sumMap (sumMap f1 f2) (sumMap f3 f4)
  let R := sumMap (sumMap f5 f6) (sumMap f7 f8)
  change (sumCount L R a)^8 ≤ _
  have h0 := sumCount_sq_le_collisions L R a
  calc
    _ = ((sumCount L R a)^2)^4 := by ring
    _ ≤ (collisionCount L * collisionCount R)^4 := Nat.pow_le_pow_left h0 4
    _ = (collisionCount L)^4 * (collisionCount R)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul (four_collision_bound f1 f2 f3 f4)
      (four_collision_bound f5 f6 f7 f8)


section OneBlock

def bitSign (b : Bool) : ℤ := if b then 1 else -1
abbrev TwoBits := Bool × Bool
abbrev FourBits := TwoBits × TwoBits
abbrev EightBits := FourBits × FourBits

def eightValue : EightBits → ℤ := diffMap (diffMap (diffMap bitSign))

theorem single_coordinate_collision : fiberCount eightValue 0 = 70 := by decide

def signVector (h : ℕ) (b : Fin h → Bool) : Fin h → ℤ := fun i => bitSign (b i)
abbrev TwoVectors (h : ℕ) := (Fin h → Bool) × (Fin h → Bool)
abbrev FourVectors (h : ℕ) := TwoVectors h × TwoVectors h
abbrev EightVectors (h : ℕ) := FourVectors h × FourVectors h

def eightVectorEquiv (h : ℕ) : EightVectors h ≃ (Fin h → EightBits) where
  toFun p i := (((p.1.1.1 i,p.1.1.2 i),(p.1.2.1 i,p.1.2.2 i)),
    ((p.2.1.1 i,p.2.1.2 i),(p.2.2.1 i,p.2.2.2 i)))
  invFun b := (((fun i => (b i).1.1.1, fun i => (b i).1.1.2),
    (fun i => (b i).1.2.1, fun i => (b i).1.2.2)),
    ((fun i => (b i).2.1.1, fun i => (b i).2.1.2),
    (fun i => (b i).2.2.1, fun i => (b i).2.2.2)))
  left_inv := by intro p; rcases p with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩; rfl
  right_inv := by intro b; funext i; simp

theorem pointwise_fiber_count (h : ℕ) {A H : Type*} [Fintype A]
    [AddCommGroup H] [DecidableEq H]
    (f : A → H) :
    fiberCount (fun x : Fin h → A => fun i => f (x i)) (0 : Fin h → H) =
      (fiberCount f 0)^h := by
  classical
  unfold fiberCount
  have he :
      (univ.filter fun x : Fin h → A => (fun i => f (x i)) = (0 : Fin h → H)) =
      Fintype.piFinset (fun _ : Fin h => (univ : Finset A).filter fun x => f x = 0) := by
    ext x
    simp [Fintype.mem_piFinset, funext_iff]
  rw [he, Fintype.card_piFinset_const]

theorem independent_sign_coordinate_collision (h : ℕ) :
    collisionCount (diffMap (diffMap (signVector h))) = 70^h := by
  classical
  unfold collisionCount
  have he : diffMap (diffMap (diffMap (signVector h))) =
      (fun b : Fin h → EightBits => fun i => eightValue (b i)) ∘ eightVectorEquiv h := by
    funext p i
    rfl
  rw [he, fiberCount_equiv, pointwise_fiber_count, single_coordinate_collision]

variable {H : Type*} [AddCommGroup H] [DecidableEq H]
theorem collision_postcompose (L : G →+ H) (hL : Function.Injective L)
    (f : α → G) : collisionCount (L ∘ f) = collisionCount f := by
  classical
  unfold collisionCount fiberCount diffMap
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
  rw [← map_sub, ← map_zero L, hL.eq_iff]

omit [DecidableEq G] [Fintype α] [DecidableEq H] in
theorem diff_postcompose (L : G →+ H) (f : α → G) :
    diffMap (L ∘ f) = L ∘ diffMap f := by
  funext p
  simp [diffMap, Function.comp_def]

theorem independent_block_collision (h : ℕ) (L : (Fin h → ℤ) →+ H)
    (hL : Function.Injective L) :
    collisionCount (diffMap (diffMap (L ∘ signVector h))) = 70^h := by
  rw [diff_postcompose, diff_postcompose, collision_postcompose L hL,
    independent_sign_coordinate_collision]


/-- Any eight independently signed full-rank blocks of h coordinates have
at most 70^h assignments producing a particular sum, regardless of the
relative positions of the eight injective additive linear maps. -/
theorem eight_independent_block_bound (h : ℕ) (L : Fin 8 → ((Fin h → ℤ) →+ H))
    (hL : ∀ i, Function.Injective (L i)) (a : H) :
    sumCount
      (sumMap (sumMap (L 0 ∘ signVector h) (L 1 ∘ signVector h))
        (sumMap (L 2 ∘ signVector h) (L 3 ∘ signVector h)))
      (sumMap (sumMap (L 4 ∘ signVector h) (L 5 ∘ signVector h))
        (sumMap (L 6 ∘ signVector h) (L 7 ∘ signVector h))) a ≤ 70^h := by
  have hc (i : Fin 8) := independent_block_collision h (L i) (hL i)
  have he := eight_sum_bound (L 0 ∘ signVector h) (L 1 ∘ signVector h)
    (L 2 ∘ signVector h) (L 3 ∘ signVector h)
    (L 4 ∘ signVector h) (L 5 ∘ signVector h)
    (L 6 ∘ signVector h) (L 7 ∘ signVector h) a
  simp only [hc] at he
  apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (Nat.zero_le _)
  exact he.trans_eq (by ring)

#print axioms eight_independent_block_bound

#print axioms single_coordinate_collision
#print axioms independent_sign_coordinate_collision
#print axioms independent_block_collision

end OneBlock

#print axioms four_collision_bound
#print axioms eight_sum_bound

#print axioms collision_sumMap
#print axioms collision_diff_sumMap
#print axioms collision_sum_sq_le

#print axioms sumCount_eq_fibers
#print axioms collision_eq_fibers
#print axioms sumCount_sq_le_collisions
end
end Vu.StubbornCollisionCount
