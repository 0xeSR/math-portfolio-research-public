import Std
set_option autoImplicit false
namespace R72PauliHeatbath

def validLabels (q : Nat) (xs : List Nat) : Prop := ∀ x∈xs, x<q
def nonzero (xs : List Nat) : Prop := ∃ x∈xs, x≠0

/-- A local pair heatbath update preserves the zero/nonzero sector of
the pair, and can replace any nonzero pair by any other nonzero pair. -/
inductive Move (q : Nat) : List Nat → List Nat → Prop where
| head {a b c d : Nat} {xs : List Nat}
    (ha : a<q) (hb : b<q) (hc : c<q) (hd : d<q)
    (h : (a=0 ∧ b=0) ↔ (c=0 ∧ d=0)) :
    Move q (a::b::xs) (c::d::xs)
| lift {xs ys : List Nat} (x : Nat) : Move q xs ys → Move q (x::xs) (x::ys)

inductive Reach (q : Nat) : List Nat → List Nat → Prop where
| refl (xs : List Nat) : Reach q xs xs
| step {xs ys zs : List Nat} : Move q xs ys → Reach q ys zs → Reach q xs zs

theorem move_symm {q : Nat} {xs ys : List Nat} (h : Move q xs ys) : Move q ys xs := by
  induction h with
  | head ha hb hc hd he => exact .head hc hd ha hb he.symm
  | lift x h ih => exact .lift x ih

theorem reach_trans {q : Nat} {xs ys zs : List Nat} (h : Reach q xs ys)
    (k : Reach q ys zs) : Reach q xs zs := by
  induction h with
  | refl => exact k
  | step hm hr ih => exact .step hm (ih k)

theorem reach_symm {q : Nat} {xs ys : List Nat} (h : Reach q xs ys) : Reach q ys xs := by
  induction h with
  | refl => exact .refl _
  | step hm hr ih => exact reach_trans ih (.step (move_symm hm) (.refl _))

theorem reach_lift {q : Nat} {xs ys : List Nat} (h : Reach q xs ys) (x : Nat) :
    Reach q (x::xs) (x::ys) := by
  induction h with
  | refl => exact .refl _
  | step hm hr ih => exact .step (.lift x hm) ih

theorem move_length {q : Nat} {xs ys : List Nat} (h : Move q xs ys) :
    xs.length=ys.length := by
  induction h with
  | head => rfl
  | lift x h ih => simp [ih]

theorem reach_length {q : Nat} {xs ys : List Nat} (h : Reach q xs ys) :
    xs.length=ys.length := by
  induction h with
  | refl => rfl
  | step hm hr ih => exact (move_length hm).trans ih

theorem move_valid {q : Nat} {xs ys : List Nat} (h : Move q xs ys)
    (hv : validLabels q xs) : validLabels q ys := by
  induction h with
  | @head a b c d xs ha hb hc hd he =>
    intro v hv'
    simp only [List.mem_cons] at hv'
    rcases hv' with h|h|h
    · simpa [h] using hc
    · simpa [h] using hd
    · exact hv v (by simp [h])
  | lift x h ih =>
    intro v hv'
    simp only [List.mem_cons] at hv'
    rcases hv' with h|h
    · subst v; exact hv x (by simp)
    · exact ih (fun z hz=>hv z (by simp [hz])) v h

theorem reach_valid {q : Nat} {xs ys : List Nat} (h : Reach q xs ys)
    (hv : validLabels q xs) : validLabels q ys := by
  induction h with
  | refl => exact hv
  | step hm hr ih => exact ih (move_valid hm hv)

theorem zero_iff_allzero (xs : List Nat) :
    (¬nonzero xs) ↔ ∀ x∈xs, x=0 := by
  unfold nonzero
  constructor
  · intro h x hx
    by_cases hn : x=0
    · exact hn
    · exact False.elim (h ⟨x,hx,hn⟩)
  · intro h hn
    rcases hn with ⟨x,hx,hne⟩
    exact hne (h x hx)

theorem allzero_replicate (xs : List Nat) (h : ∀ x∈xs, x=0) :
    xs=List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy=>h y (by simp [hy]))
    calc
      x::xs = 0::List.replicate xs.length 0 := by rw[←ht,hx]
      _ = _ := by simp [List.replicate_succ]

theorem nonzero_cons (x : Nat) (xs : List Nat) :
    nonzero (x::xs) ↔ x≠0 ∨ nonzero xs := by
  unfold nonzero
  constructor
  · rintro ⟨y,hy,hne⟩
    rcases List.mem_cons.mp hy with h|h
    · left; simpa [h] using hne
    · right; exact ⟨y,h,hne⟩
  · intro h
    rcases h with hx|⟨y,hy,hne⟩
    · exact ⟨x,by simp,hx⟩
    · exact ⟨y,by simp [hy],hne⟩

theorem move_nonzero {q : Nat} {xs ys : List Nat} (h : Move q xs ys) :
    nonzero xs ↔ nonzero ys := by
  induction h with
  | @head a b c d xs ha hb hc hd he =>
    simp only [nonzero_cons]
    by_cases hz : a=0∧b=0
    · have h' := he.mp hz
      simp [hz.1,hz.2,h'.1,h'.2]
    · have h' : ¬(c=0∧d=0) := fun h=>hz (he.mpr h)
      omega
  | lift x h ih => simp [nonzero_cons,ih]

theorem reach_nonzero {q : Nat} {xs ys : List Nat} (h : Reach q xs ys) :
    nonzero xs ↔ nonzero ys := by
  induction h with
  | refl => rfl
  | step hm hr ih => exact (move_nonzero hm).trans ih

def canonical (n : Nat) : List Nat := 1::List.replicate (n-1) 0

/-- Constructively coalesce every nonzero string of length at least two
to the same canonical single excitation using only nearest-neighbor
allowed pair updates, preserving the local alphabet. -/
theorem coalesce (q : Nat) (hq : 1<q) (xs : List Nat)
    (hl : 2≤xs.length) (hv : validLabels q xs) (hn : nonzero xs) :
    Reach q xs (canonical xs.length) := by
  induction xs with
  | nil => simp at hl
  | cons x tail ih =>
    cases tail with
    | nil => simp at hl
    | cons y ys =>
      have hx : x<q := hv x (by simp)
      have hy : y<q := hv y (by simp)
      have h0 : 0<q := by omega
      have hvTail : validLabels q (y::ys) := fun z hz=>hv z (by simp [hz])
      have hcan : canonical (x::y::ys).length=1::0::List.replicate ys.length 0 := by
        simp [canonical,List.replicate_succ]
      rw[hcan]
      cases ys with
      | nil =>
        have hz : ¬(x=0∧y=0) := by
          intro h
          simp [h.1,h.2,nonzero] at hn
        exact .step (.head hx hy hq h0 (by simp [hz])) (.refl _)
      | cons z zs =>
        by_cases htail : nonzero (y::z::zs)
        · have H := ih (by simp) hvTail htail
          have hCan : canonical (y::z::zs).length =
              1::List.replicate (z::zs).length 0 := by simp [canonical]
          rw[hCan] at H
          have H1 := reach_lift H x
          exact reach_trans H1 (.step (.head hx hq hq h0 (by simp)) (.refl _))
        · have hTailZero := allzero_replicate (y::z::zs) ((zero_iff_allzero _).mp htail)
          have hY : y=0 := ((zero_iff_allzero _).mp htail) y (by simp)
          have hX : x≠0 := by
            have HH := (nonzero_cons x (y::z::zs)).mp hn
            exact HH.resolve_right htail
          have hRest := allzero_replicate (z::zs)
            (fun w hw=>((zero_iff_allzero _).mp htail) w (by simp [hw]))
          have HM : Reach q (x::y::z::zs) (1::0::z::zs) :=
            .step (.head hx hy hq h0 (by simp [hX])) (.refl _)
          have Htarget := congrArg (fun l : List Nat=>1::0::l) hRest
          rw [←Htarget]
          exact HM

/-- Exact communication of the nonzero sector for nearest-neighbor
heatbath updates on a path. A ring only adds allowed transitions.
Turning this support relation into physical circuit probabilities requires
the external 2-design moment identity and a schedule embedding. -/
theorem connected_nonzero (q : Nat) (hq : 1<q) (xs ys : List Nat)
    (he : xs.length=ys.length) (hl : 2≤xs.length)
    (hx : validLabels q xs) (hy : validLabels q ys)
    (hnx : nonzero xs) (hny : nonzero ys) : Reach q xs ys := by
  have Hx := coalesce q hq xs hl hx hnx
  have Hy := coalesce q hq ys (by omega) hy hny
  rw [he] at Hx
  exact reach_trans Hx (reach_symm Hy)

end R72PauliHeatbath
