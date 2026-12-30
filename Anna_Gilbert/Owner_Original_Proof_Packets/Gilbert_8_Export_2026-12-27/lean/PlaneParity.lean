import SixLayout
/-! Binary face certificates. A parity check is a linear functional on
edge labels. The common kernel must consist exactly of gradients,
and each edge may occur in at most two checks. This is the dual
formulation of the cycle-space two-basis criterion. -/
namespace Gilbert.PlaneParity
open Gilbert.SixSite Gilbert.SixGraph SimpleGraph Finset
open scoped Classical
abbrev Bit := ZMod 2
abbrev Lab (X : Type*) := Sym2 X → Bit

def Gradient {X : Type*} (G : SimpleGraph X) (w : Lab X) :=
  ∃ p : X → Bit, ∀ x y, G.Adj x y → w s(x,y) = p x + p y

noncomputable def single {X : Type*} (e : Sym2 X) : Lab X :=
  fun a => if a=e then 1 else 0

def Certificate {X : Type*} (G : SimpleGraph X) {J : Type*} (test : Lab X → J → Bit) :=
  (∀ w v i, test (w+v) i = test w i + test v i) ∧
  (∀ w, (∀ i, test w i = 0) ↔ Gradient G w) ∧
  ∀ e i j k, test (single e) i ≠ 0 → test (single e) j ≠ 0 →
    test (single e) k ≠ 0 → i=j ∨ i=k ∨ j=k

def TwoBasis {X : Type} (G : SimpleGraph X) :=
  ∃ J : Type, Nonempty (Fintype J) ∧ ∃ test : Lab X → J → Bit, Certificate G test

lemma twice (a : Bit) : a+a=0 := CharTwo.add_self_eq_zero a
lemma cancel (a b : Bit) : a+(a+b)=b := CharTwo.add_cancel_left a b
lemma sandwich (a b : Bit) : a+b+a=b := by rw [add_comm a b,add_assoc,twice,add_zero]
lemma same {x y : Bit} : x+y = 0 ↔ x=y := by
  constructor
  · intro h; simpa [h] using (cancel x y)
  · rintro rfl; exact twice x

variable {V : Type} [LinearOrder V] {H : SimpleGraph V}
abbrev Loc (V : Type) := V × Slot

def pos (L : Layout H) (d : H.Dart) : Loc V := (d.fst,L.slot d)

omit [LinearOrder V] in
lemma position (L : Layout H) : Function.Injective (pos L) := by
  intro d e a
  exact L.inj _ _ (Prod.mk.inj a).1 (Prod.mk.inj a).2

def prev : Slot ≃ Slot where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def turn : Loc V ≃ Loc V := Equiv.prodCongr (Equiv.refl V) prev

omit [LinearOrder V] in
lemma corner (i : Loc V) : ((turn i).1,right (turn i).2) = (i.1,left i.2) := by
  rcases i with ⟨v,j⟩
  fin_cases j <;> rfl

variable [Fintype V]
noncomputable def check {C : Type} (colour : Loc V → C) (x : Loc V → Bit) (c : C) :=
  ∑ i, if colour i = c then x i else 0

/-- The input contains the face labels of a rotation system, with one
position for each dart and empty positions at vertices of degree < 3.
Empty positions do not change the face. The face equations characterize
the cut space of the input graph. -/
structure Frame (L : Layout H) (C : Type) where
  mate : Loc V ≃ Loc V
  rev : ∀ d, mate (pos L d) = pos L d.symm
  hole : ∀ i, i ∉ Set.range (pos L) → mate i = i
  colour : Loc V → C
  join : ∀ i, colour (mate i) = colour (turn i)
  source : ∀ q : Loc V → Bit, (∀ d, q (pos L d) = q (pos L d.symm)) →
    (∀ i, i ∉ Set.range (pos L) → q i = 0) →
    ((∀ c, check colour q c = 0) ↔ ∃ p : V → Bit, ∀ d : H.Dart, q (pos L d) = p d.fst + p d.snd)

variable {C : Type} {L : Layout H} (P : Frame L C)
noncomputable def shift (p : V × X → Bit) (i : Loc V) :=
  p (i.1,right i.2) + p ((P.mate i).1,left (P.mate i).2)

omit [LinearOrder V] in
lemma back (i : Loc V) : P.mate (P.mate i) = i := by
  by_cases h : i ∈ Set.range (pos L)
  · obtain ⟨d,rfl⟩ := h
    rw [P.rev,P.rev]; rfl
  · rw [P.hole i h,P.hole i h]

omit [LinearOrder V] in
lemma add_check (f : Loc V → C) (x y : Loc V → Bit) (c : C) :
    check f (x+y) c = check f x c + check f y c := by
  unfold check
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [ite_add_ite]

omit [LinearOrder V] in
lemma zero_shift (p : V × X → Bit) (c : C) : check P.colour (shift P p) c = 0 := by
  let f := fun i : Loc V => if P.colour i = c then p (i.1,right i.2) else 0
  let g := fun i : Loc V => if P.colour i = c then p ((P.mate i).1,left (P.mate i).2) else 0
  have eq : (∑ i, g i) = ∑ i, f i := by
    rw [← Equiv.sum_comp P.mate g,← Equiv.sum_comp turn f]
    apply sum_congr rfl
    intro i _
    dsimp only [g,f]
    rw [back,P.join,corner]
  have j := twice (∑ i, f i)
  have e : check P.colour (shift P p) c = (∑ i, f i) + ∑ i, g i := by
    unfold check
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp [f,g,shift,ite_add_ite]
  rwa [e,eq]

end Gilbert.PlaneParity
#print axioms Gilbert.PlaneParity.zero_shift
