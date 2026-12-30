import Bivalued
/-! Q1 at fixed weights 1 and 6. Label the gadget vertices 0 through 6
along the light chain. The central edge is 01. The three possible port
shortcuts are 13, 36 and 61. Each strip is oriented once. -/
namespace Gilbert.SixSite
open Gilbert.Bivalued SimpleGraph Finset
open scoped Classical

abbrev X := Fin 7
abbrev Slot := Fin 3
def left : Slot → X := ![1,3,6]
def right : Slot → X := ![3,6,1]

abbrev Near (i j : X) := i.val+1 = j.val ∨ j.val+1 = i.val

lemma proper : ∀ a, left a ≠ right a ∧ ¬ Near (left a) (right a) ∧
    left a ≠ 0 ∧ right a ≠ 0 := by decide +kernel

lemma different : ∀ a b, (left a = left b ∧ right a = right b ∨
    left a = right b ∧ right a = left b) → a = b := by decide +kernel

def spike (x y : X) (paid : Bool) (i : X) : ℤ :=
  if i=x then 0 else if i=y ∧ paid then 2 else 1

lemma spike_bound (x y : X) (paid : Bool) (i : X) :
    0 ≤ spike x y paid i ∧ spike x y paid i ≤ 2 := by
  unfold spike; split_ifs <;> omega

lemma slope (x y : X) (paid : Bool) (i j : X)
    (h : (i=x ∧ j=y ∨ i=y ∧ j=x) → paid = false) :
    |spike x y paid i - spike x y paid j| ≤ 1 := by
  unfold spike
  rw [abs_le]
  split_ifs <;> grind

variable {V : Type*} [LinearOrder V] {H : SimpleGraph V}

structure Layout (H : SimpleGraph V) where
  slot : H.Dart → Slot
  inj : ∀ d e, d.fst = e.fst → slot d = slot e → d=e

def A (L : Layout H) (d : H.Dart) : V × X := (d.fst,left (L.slot d))
def B (L : Layout H) (d : H.Dart) : V × X := (d.fst,right (L.slot d))

def Valid (L : Layout H) (P : Ports H) (U : Finset V) (R : Finset (Sym2 V))
    (g : V × X → ℤ) :=
  (∀ x, 0 ≤ g x ∧ g x ≤ 6) ∧
  (∀ v (i : Fin 6), (i.val ≠ 0 ∨ v ∉ U) →
    |g (v,i.castSucc) - g (v,i.succ)| ≤ 1) ∧
  (∀ d, d ∉ P → |g (A L d) - g (B L d)| ≤ 1) ∧
  ∀ d : H.Dart, d.fst < d.snd → d.edge ∉ R →
    |g (B L d) - g (A L d.symm)| ≤ 3

def Local (L : Layout H) (P : Ports H) (U : Finset V) (R : Finset (Sym2 V)) :=
  ∀ v, ∃ g, Valid L P U R g ∧ g (v,0) = 0 ∧ g (v,6) = 6

def Strip (L : Layout H) (P : Ports H) (U : Finset V) (R : Finset (Sym2 V)) :=
  ∀ d : H.Dart, d.fst < d.snd →
    ∃ g, Valid L P U R g ∧ g (A L d) = 0 ∧ g (B L d.symm) = 6

lemma local_forces {L : Layout H} {P : Ports H} {U : Finset V} {R : Finset (Sym2 V)}
    [Fintype V] [DecidableRel H.Adj] (h : Local L P U R) : unpaid H P ⊆ U := by
  intro v k
  obtain ⟨d,e,m⟩ := (mem_filter.mp k).2
  subst v
  by_contra a
  obtain ⟨g,⟨_,z,q,_⟩,l,r⟩ := h d.fst
  have t (i : Fin 6) := z d.fst i (Or.inr a)
  have u := q d m
  unfold A B at u
  let f := fun i : X => g (d.fst,i)
  have b0 : |f 0 - f 1| ≤ 1 := t 0
  have b1 : |f 1 - f 2| ≤ 1 := t 1
  have b2 : |f 2 - f 3| ≤ 1 := t 2
  have b3 : |f 3 - f 4| ≤ 1 := t 3
  have b4 : |f 4 - f 5| ≤ 1 := t 4
  have b5 : |f 5 - f 6| ≤ 1 := t 5
  change f 0 = 0 at l
  change f 6 = 6 at r
  change |f (left (L.slot d)) - f (right (L.slot d))| ≤ 1 at u
  rw [abs_le] at u b0 b1 b2 b3 b4 b5
  generalize L.slot d = i at u
  fin_cases i <;> norm_num [left,right] at u <;> omega

lemma strip_forces {L : Layout H} {P : Ports H} {U : Finset V} {R : Finset (Sym2 V)}
    [Fintype V] [DecidableRel H.Adj] (h : Strip L P U R) : bare H P ⊆ R := by
  have oriented (d : H.Dart) (a : d.fst < d.snd)
      (b : ∀ t ∈ P, SimpleGraph.Dart.edge t ≠ d.edge) : d.edge ∈ R := by
    by_contra ne
    obtain ⟨g,⟨_,_,q,z⟩,l,r⟩ := h d a
    have u := z d a ne
    have k := q d (fun m => b d m rfl)
    have j := q d.symm (fun m => b d.symm m (by simp))
    rw [abs_le] at u k j
    omega
  intro e m
  obtain ⟨p,b⟩ := mem_filter.mp m
  induction e using Sym2.ind with
  | _ u v =>
    have adj : H.Adj u v := mem_edgeFinset.mp p
    rcases lt_or_gt_of_ne adj.ne with k|k
    · exact oriented ⟨(u,v),adj⟩ k b
    · rw [Sym2.eq_swap] at b ⊢
      exact oriented ⟨(v,u),adj.symm⟩ k b

end Gilbert.SixSite
#print axioms Gilbert.SixSite.local_forces
#print axioms Gilbert.SixSite.strip_forces
