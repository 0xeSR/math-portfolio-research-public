import PlaneMatrix
namespace Gilbert.PlaneEuler
open Gilbert.SixSite Gilbert.PlaneParity SimpleGraph Finset
open scoped Classical
variable {V C : Type} {H : SimpleGraph V} {L : Layout H}

structure Rotation (L : Layout H) (C : Type) where
  mate : Loc V ≃ Loc V
  rev : ∀ d, mate (pos L d) = pos L d.symm
  hole : ∀ i, i ∉ Set.range (pos L) → mate i = i
  colour : Loc V → C
  join : ∀ i, colour (mate i) = colour (turn i)
  root : V
  outer : C
  connected : ∀ P : V → Prop, P root → (∀ d : H.Dart, P d.fst → P d.snd) → ∀ v, P v
  dual : ∀ P : C → Prop, P outer →
    (∀ i, P (colour i) → P (colour (mate i))) → ∀ c, P c

variable (R : Rotation L C)

lemma invol (i : Loc V) : R.mate (R.mate i) = i := by
  by_cases h : i ∈ Set.range (pos L)
  · obtain ⟨d,rfl⟩ := h; rw [R.rev,R.rev]; rfl
  · rw [R.hole i h,R.hole i h]

def Legal (q : Loc V → Bit) :=
  (∀ i, q (R.mate i) = q i) ∧ ∀ i, i ∉ Set.range (pos L) → q i = 0

lemma combine {x y} (a : Legal R x) (b : Legal R y) : Legal R (x+y) :=
  ⟨fun i => by simp [a.1,b.1],fun i h => by simp [a.2 i h,b.2 i h]⟩

def grad (p : V → Bit) (i : Loc V) := p i.1 + p (R.mate i).1

lemma grad_ok (p : V → Bit) : Legal R (grad R p) :=
  ⟨fun i => by rw [grad,grad,invol,add_comm],fun i h => by rw [grad,R.hole _ h,twice]⟩

variable [Fintype V]

lemma grad_zero (p : V → Bit) (c : C) : check R.colour (grad R p) c = 0 := by
  let f := fun i : Loc V => if R.colour i = c then p i.1 else 0
  let g := fun i : Loc V => if R.colour i = c then p (R.mate i).1 else 0
  have eq : (∑ i, g i) = ∑ i, f i := by
    rw [← Equiv.sum_comp R.mate g,← Equiv.sum_comp turn f]
    apply sum_congr rfl
    intro i _
    dsimp only [g,f]
    rw [invol,R.join]; rfl
  have h : check R.colour (grad R p) c = (∑ i, f i) + ∑ i, g i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp [f,g,grad,ite_add_ite]
  rw [h,eq,twice]

noncomputable def unit (j : Loc V) (i : Loc V) : Bit := if i = j then 1 else 0

lemma spike (j : Loc V) (c : C) :
    check R.colour (unit j) c = if R.colour j = c then 1 else 0 := by
  unfold check
  rw [Finset.sum_eq_single j]
  · simp [unit]
  · intro i _ h; simp [unit,h]
  · simp

omit [Fintype V] in
lemma pair (i : Loc V) : Legal R (unit i + unit (R.mate i)) := by
  constructor
  · intro j
    have t : R.mate j = i ↔ j = R.mate i := by
      rw [← R.mate.injective.eq_iff (a:=j) (b:=R.mate i),invol]
    simp [unit,t,add_comm]
  · intro j h
    have a : j = R.mate i ↔ j = i := by
      have k := R.mate.injective.eq_iff (a:=j) (b:=i)
      rwa [R.hole _ h] at k
    simp [unit,a,twice]

lemma path (v : C) : ∃ q, Legal R q ∧ ∀ c, check R.colour q c =
    (if R.outer = c then 1 else 0) + (if v = c then 1 else 0) := by
  revert v
  apply R.dual
  · exact ⟨0,⟨fun _ => rfl,fun _ _ => rfl⟩,fun c => by simp [check,twice]⟩
  · rintro i ⟨q,h,t⟩
    refine ⟨q + (unit i + unit (R.mate i)),combine R h (pair R i),?_⟩
    intro c
    rw [add_check,add_check,t,spike,spike,add_assoc,cancel]

open scoped Classical
variable {E : Type}

lemma prescribe (b : C → Bit) (s : Finset C) :
    ∃ q, Legal R q ∧ ∀ c, c ≠ R.outer →
      check R.colour q c = if c ∈ s then b c else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,⟨fun _ => rfl,fun _ _ => rfl⟩,fun c _ => by simp [check]⟩
  | @insert i s hi ih =>
    obtain ⟨q,h,t⟩ := ih
    by_cases k : b i = 0
    · refine ⟨q,h,fun c nc => ?_⟩
      rw [t c nc]
      by_cases e : c = i
      · simp [e,hi,k]
      · simp [e]
    obtain ⟨p,u,y⟩ := path R i
    refine ⟨q+p,combine R h u,fun c nc => ?_⟩
    rw [add_check,t c nc,y c,if_neg (Ne.symm nc),zero_add]
    by_cases e : c = i
    · have one : b i = 1 := by
        have aux : ∀ a : Bit, a ≠ 0 → a = 1 := by decide
        exact aux _ k
      simp [e,hi,one]
    · simp [e,Ne.symm e]

omit [Fintype V] in
lemma separate {x y : Loc V → Bit} (a : Legal R x) (b : Legal R y)
    (d : E → H.Dart) (full : ∀ f, ∃ e, d e = f ∨ d e = f.symm)
    (eq : ∀ e, x (pos L (d e)) = y (pos L (d e))) : x=y := by
  ext i
  by_cases g : i ∈ Set.range (pos L)
  · obtain ⟨f,rfl⟩ := g
    obtain ⟨e,h|h⟩ := full f
    · rw [←h]; exact eq e
    · have z := eq e
      rwa [h,← R.rev,a.1,b.1] at z
  · rw [a.2 i g,b.2 i g]

omit [Fintype V] in
lemma unique {p q : V → Bit} (r : p R.root = q R.root) (e : grad R p = grad R q) :
    p=q := by
  funext v
  apply R.connected (fun x => p x = q x) r _ v
  intro d h
  have z := congrFun e (pos L d)
  simp only [grad,R.rev] at z
  change p d.fst + p d.snd = q d.fst + q d.snd at z
  rw [h] at z
  exact add_left_cancel z

variable [Fintype C] [Fintype E]

theorem exactness (d : E → H.Dart) (full : ∀ f, ∃ e, d e = f ∨ d e = f.symm)
    (eu : Fintype.card V + Fintype.card C = Fintype.card E + 2)
    (x : Loc V → Bit) (l : Legal R x) (z : ∀ c, check R.colour x c = 0) :
    ∃ p, x = grad R p := by
  choose lift hl tl using fun b => prescribe R b univ
  have val (b : C → Bit) (c) (h : c ≠ R.outer) : check R.colour (lift b) c = b c := by
    simpa using tl b c h
  let enc (a : (V → Bit) × (C → Bit)) : (E → Bit) × Bit × Bit :=
    (fun e => (grad R a.1 + lift a.2) (pos L (d e)),a.1 R.root,a.2 R.outer)
  have inj : Function.Injective enc := by
    rintro ⟨p,b⟩ ⟨q,c⟩ h
    obtain ⟨e,k⟩ := Prod.mk.inj h
    obtain ⟨u,v⟩ := Prod.mk.inj k
    have m := separate R (combine R (grad_ok R p) (hl b)) (combine R (grad_ok R q) (hl c))
      d full (congrFun e)
    have bc : b = c := by
      funext i
      by_cases g : i=R.outer
      · rw [g]; exact v
      have j := congrArg (fun w => check R.colour w i) m
      dsimp only at j
      rwa [add_check,add_check,grad_zero,grad_zero,zero_add,zero_add,val b i g,val c i g] at j
    subst c
    exact Prod.ext (unique R u (add_right_cancel m)) rfl
  have size : Fintype.card ((V → Bit) × (C → Bit)) =
      Fintype.card ((E → Bit) × Bit × Bit) := by
    simp only [Fintype.card_prod,Fintype.card_fun,← pow_add]
    rw [eu,pow_add,pow_two]
  have onto := ((Fintype.bijective_iff_injective_and_card enc).mpr ⟨inj,size⟩).2
  obtain ⟨⟨p,b⟩,eq⟩ := onto (fun e => (x+lift 0) (pos L (d e)),0,0)
  obtain ⟨e,k⟩ := Prod.mk.inj eq
  have m := separate R (combine R (grad_ok R p) (hl b)) (combine R l (hl 0))
    d full (congrFun e)
  have b0 : b=0 := by
    funext i
    by_cases g : i=R.outer
    · rw [g]; exact (Prod.mk.inj k).2
    have j := congrArg (fun w => check R.colour w i) m
    dsimp only at j
    rwa [add_check,add_check,grad_zero,z,zero_add,zero_add,val b i g,val 0 i g] at j
  rw [b0] at m
  exact ⟨p,(add_right_cancel m).symm⟩


def frame (d : E → H.Dart) (full : ∀ f, ∃ e, d e = f ∨ d e = f.symm)
    (eu : Fintype.card V + Fintype.card C = Fintype.card E + 2) : Frame L C where
  mate := R.mate
  rev := R.rev
  hole := R.hole
  colour := R.colour
  join := R.join
  source := by
    intro x a b
    have h : Legal R x := by
      refine ⟨?_,b⟩
      intro i
      by_cases t : i ∈ Set.range (pos L)
      · obtain ⟨f,rfl⟩ := t; rw [R.rev,a f]
      · rw [R.hole _ t]
    constructor
    · intro z
      obtain ⟨p,rfl⟩ := exactness R d full eu x h z
      exact ⟨p,fun f => by rw [grad,R.rev]; rfl⟩
    · rintro ⟨p,y⟩ c
      have u := separate R h (grad_ok R p) d full (fun e => by rw [y,grad,R.rev]; rfl)
      rw [u,grad_zero]

include R in
theorem reduction [LinearOrder V] [DecidableRel H.Adj] (d : E → H.Dart)
    (full : ∀ f, ∃ e, d e = f ∨ d e = f.symm)
    (eu : Fintype.card V + Fintype.card C = Fintype.card E + 2) :
    PlaneBasis.SimpleBasis (SixGraph.graph L) ∧
    Fintype.card (SixGraph.Y H) ≤ 13 * Fintype.card V ∧
    ∀ k io, GraphDecision.Repair (SixGraph.graph L) SixGraph.wt (H.edgeFinset.card+k) io ↔
      ∃ S, Bivalued.IsVC H S ∧ S.card ≤ k := by
  exact PlaneBasis.planar_reduction (frame R d full eu)

end Gilbert.PlaneEuler
#print axioms Gilbert.PlaneEuler.exactness
#print axioms Gilbert.PlaneEuler.reduction
