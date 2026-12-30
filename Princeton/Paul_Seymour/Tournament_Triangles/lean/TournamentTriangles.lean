import Mathlib
/-!
# Tournaments with chromatic number four (Nguyen, Scott, Seymour; Barbados 2024, Problem 24)
`main`: if every vertex of a finite tournament has a transitive out- or in-neighbourhood, then the vertex set is the union of three
transitive sets. `answer_is_yes`: so if three transitive sets never cover, some vertex has a cyclic triangle in its out-neighbourhood
and one in its in-neighbourhood.
-/
namespace TournamentTriangles
open Set

variable {V : Type*}

/-- Tournament: `E x y` means that the edge goes from `x` to `y`. -/
structure Tour (E : V → V → Prop) : Prop where
  asym : ∀ {x y}, E x y → ¬ E y x
  tot : ∀ {x y}, x ≠ y → E x y ∨ E y x

/-- A set is transitive if `E` is transitive on it. In a tournament: it contains no cyclic triangle, see `tr_iff`. -/
def Tr (E : V → V → Prop) (S : Set V) : Prop := ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, E x y → E y z → E x z
def Cover (E : V → V → Prop) : Prop := ∃ A B C : Set V, Tr E A ∧ Tr E B ∧ Tr E C ∧ ∀ v, v ∈ A ∨ v ∈ B ∨ v ∈ C

variable {E : V → V → Prop}

theorem Tour.ne (T : Tour E) {x y} (h : E x y) : x ≠ y := by rintro rfl; exact T.asym h h
theorem Tour.not (T : Tour E) {x y} (hn : x ≠ y) (h : ¬ E x y) : E y x := (T.tot hn).resolve_left h

theorem tr_iff (T : Tour E) (S : Set V) : Tr E S ↔ ¬ ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, E x y ∧ E y z ∧ E z x := by
  constructor
  · rintro h ⟨x, hx, y, hy, z, hz, a, b, c⟩; exact T.asym (h x hx y hy z hz a b) c
  · intro h x hx y hy z hz a b
    by_contra c
    have hne : x ≠ z := by rintro rfl; exact T.asym a b
    exact h ⟨x, hx, y, hy, z, hz, a, b, T.not hne c⟩

theorem Tour.flip (T : Tour E) : Tour (flip E) := ⟨fun h h' => T.asym h h', fun h => (T.tot h).symm⟩
theorem Tr.mono {S S' : Set V} (h : Tr E S) (hs : S' ⊆ S) : Tr E S' := fun x hx y hy z hz => h x (hs hx) y (hs hy) z (hs hz)
theorem Tr.flip {S : Set V} (h : Tr E S) : Tr (flip E) S := fun x hx y hy z hz a b => h z hz y hy x hx b a
theorem Cover.flip (h : Cover (flip E)) : Cover E := by
  obtain ⟨A, B, C, a, b, c, d⟩ := h; exact ⟨A, B, C, a.flip, b.flip, c.flip, d⟩

theorem Tr.union (T : Tour E) {A B : Set V} (hA : Tr E A) (hB : Tr E B) (h : ∀ a ∈ A, ∀ b ∈ B, E a b) : Tr E (A ∪ B) := by
  rintro x (hx | hx) y (hy | hy) z (hz | hz) a b
  · exact hA x hx y hy z hz a b
  · exact h x hx z hz
  · exact absurd b (T.asym (h z hz y hy))
  · exact h x hx z hz
  · exact absurd a (T.asym (h y hy x hx))
  · exact absurd a (T.asym (h y hy x hx))
  · exact absurd b (T.asym (h z hz y hy))
  · exact hB x hx y hy z hz a b

/-- A vertex together with a transitive out-neighbourhood is transitive. -/
theorem tr_insert (T : Tour E) {p : V} (h : Tr E {x | E p x}) : Tr E {x | x = p ∨ E p x} := by
  have := Tr.union T (A := {p}) (B := {x | E p x}) (by rintro x rfl y rfl z rfl a; exact absurd a (T.asym a)) h
    (by rintro a rfl b hb; exact hb)
  exact this

def Sink (E : V → V → Prop) (S : Set V) (t : V) : Prop := t ∈ S ∧ ∀ x ∈ S, x ≠ t → E x t

theorem exists_sink [Finite V] (T : Tour E) {S : Set V} (h : Tr E S) (hn : S.Nonempty) : ∃ t, Sink E S t := by
  have key : ∀ S : Set V, S.Finite → Tr E S → S.Nonempty → ∃ t, Sink E S t := by
    intro S hf
    induction S, hf using Set.Finite.induction_on with
    | empty => intro _ h; exact absurd h Set.not_nonempty_empty
    | @insert a s ha _ ih =>
      intro hT _
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨a, by simp, by rintro x hx hne; simp at hx; exact absurd hx hne⟩
      · obtain ⟨t, ht, h2⟩ := ih (hT.mono (subset_insert _ _)) hs
        have hta : t ≠ a := by rintro rfl; exact ha ht
        by_cases hE : E t a
        · refine ⟨a, mem_insert _ _, fun x hx hne => ?_⟩
          have hx' : x ∈ s := hx.resolve_left hne
          by_cases hxt : x = t
          · rw [hxt]; exact hE
          · exact hT x hx t (mem_insert_of_mem _ ht) a (mem_insert _ _) (h2 x hx' hxt) hE
        · refine ⟨t, mem_insert_of_mem _ ht, fun x hx hne => ?_⟩
          rcases hx with rfl | hx
          · exact T.not hta hE
          · exact h2 x hx hne
  exact key S (Set.toFinite S) h hn

theorem exists_source [Finite V] (T : Tour E) {S : Set V} (h : Tr E S) (hn : S.Nonempty) : ∃ t ∈ S, ∀ x ∈ S, x ≠ t → E t x := by
  obtain ⟨t, h1, h2⟩ := exists_sink T.flip h.flip hn; exact ⟨t, h1, h2⟩

/-- Structure of the set `P` of vertices with transitive out-neighbourhood. -/
structure Str (E : V → V → Prop) (P C L : Set V) : Prop where
  cov : ∀ v, v ∈ P ↔ v ∈ C ∨ v ∈ L
  cl : ∀ c ∈ C, ∀ l ∈ L, E c l
  trL : Tr E L
  nin : ∀ c ∈ C, Tr E {x | x ∈ C ∧ E x c}
  conn : ∀ W ⊆ C, W.Nonempty → (∀ w ∈ W, ∀ z ∈ C, E w z → z ∈ W) → W = C
  ntr : ¬ Tr E C

theorem structure_lemma [Finite V] (T : Tour E) {P : Set V} (hP : ∀ p ∈ P, Tr E {x | E p x}) (hn : ¬ Tr E P) :
    ∃ C L, Str E P C L := by
  -- `C` is a smallest nonempty initial part of `P`
  let I : Set (Set V) := {S | S ⊆ P ∧ S.Nonempty ∧ ∀ s ∈ S, ∀ v ∈ P, v ∉ S → E s v}
  have hne : I.Nonempty := ⟨P, Subset.rfl, by
    refine Set.ne_empty_iff_nonempty.1 ?_; rintro rfl; exact hn (fun x hx => absurd hx (notMem_empty x)), fun s _ v hv h => absurd hv h⟩
  obtain ⟨C, hC⟩ := (Set.toFinite I).exists_minimal hne
  obtain ⟨⟨hCP, hC0, hCi⟩, hmin⟩ := hC
  have small : ∀ Z ⊆ C, Z.Nonempty → (∀ z ∈ Z, ∀ v ∈ C, v ∉ Z → E z v) → Z = C := by
    intro Z hZ h0 h
    refine Subset.antisymm hZ (hmin ⟨hZ.trans hCP, h0, fun s hs v hv hvZ => ?_⟩ hZ)
    by_cases hvC : v ∈ C
    · exact h s hs v hvC hvZ
    · exact hCi s (hZ hs) v hv hvC
  have conn : ∀ W ⊆ C, W.Nonempty → (∀ w ∈ W, ∀ z ∈ C, E w z → z ∈ W) → W = C := by
    intro W hW h0 h
    by_contra hne
    have hZ : (C \ W).Nonempty := by
      by_contra h1; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h1; exact hne (Subset.antisymm hW h1)
    have := small (C \ W) sdiff_subset hZ (by
      rintro z ⟨hz, hzW⟩ v hv hv2
      have hvW : v ∈ W := by by_contra h2; exact hv2 ⟨hv, h2⟩
      have hzv : v ≠ z := by rintro rfl; exact hzW hvW
      exact T.not hzv (fun h2 => hzW (h v hvW z hz h2)))
    obtain ⟨w, hw⟩ := h0
    have h3 := hW hw; rw [← this] at h3; exact h3.2 hw
  obtain ⟨c0, hc0⟩ := hC0
  have trL : Tr E (P \ C) := (hP c0 (hCP hc0)).mono fun v hv => hCi c0 hc0 v hv.1 hv.2
  have ntr : ¬ Tr E C := fun h => hn (by
    have := Tr.union T h trL (fun a ha b hb => hCi a ha b hb.1 hb.2)
    rwa [union_sdiff_cancel hCP] at this)
  refine ⟨C, P \ C, ⟨fun v => ?_, fun c hc l hl => hCi c hc l hl.1 hl.2, trL, ?_, conn, ntr⟩⟩
  · by_cases h : v ∈ C
    · simp [h, hCP h]
    · simp [h]
  · intro c hc
    rw [tr_iff T]
    rintro ⟨x, ⟨hx, hxc⟩, y, ⟨hy, hyc⟩, z, ⟨hz, hzc⟩, a, b, d⟩
    -- the vertices dominated by the triangle; everything they point to is dominated as well
    have hW := conn {v | v ∈ C ∧ E x v ∧ E y v ∧ E z v} (fun v hv => hv.1) ⟨c, hc, hxc, hyc, hzc⟩ (by
      rintro v ⟨hv, h1, h2, h3⟩ w hw hvw
      have aux : ∀ s t, s ∈ C → t ∈ C → E s v → E t v → E s t → E s w → E w t → False := by
        intro s t hs ht hsv htv hst hsw hwt
        exact T.asym htv (hP s (hCP hs) v hsv w hsw t hst hvw hwt)
      have ne1 : x ≠ w := by rintro rfl; exact T.asym h1 hvw
      have ne2 : y ≠ w := by rintro rfl; exact T.asym h2 hvw
      have ne3 : z ≠ w := by rintro rfl; exact T.asym h3 hvw
      have s1 : E x w → E y w := fun h => by by_contra h'; exact aux x y hx hy h1 h2 a h (T.not ne2 h')
      have s2 : E y w → E z w := fun h => by by_contra h'; exact aux y z hy hz h2 h3 b h (T.not ne3 h')
      have s3 : E z w → E x w := fun h => by by_contra h'; exact aux z x hz hx h3 h1 d h (T.not ne1 h')
      by_cases hxw : E x w
      · exact ⟨hw, hxw, s1 hxw, s2 (s1 hxw)⟩
      · exfalso
        have k1 := T.not ne1 hxw
        have k3 : E w z := T.not ne3 (fun h => hxw (s3 h))
        have k2 : E w y := T.not ne2 (fun h => hxw (s3 (s2 h)))
        exact T.asym (hP w (hCP hw) x k1 y k2 z k3 a b) d)
    have : x ∈ {v | v ∈ C ∧ E x v ∧ E y v ∧ E z v} := by rw [hW]; exact hx
    exact T.asym this.2.1 this.2.1

set_option linter.unusedSectionVars false
section Main
variable [Finite V] (T : Tour E) {C L M C' : Set V}
  (hP : ∀ p ∈ C, Tr E {x | E p x}) (hQ : ∀ y ∈ C', Tr E {x | E x y})
  (cl : ∀ c ∈ C, ∀ l ∈ L, E c l) (mc : ∀ m ∈ M, ∀ y ∈ C', E m y) (trL : Tr E L)
  (nin : ∀ c ∈ C, Tr E {x | x ∈ C ∧ E x c}) (nout : ∀ y ∈ C', Tr E {x | x ∈ C' ∧ E y x})
  (conn : ∀ W ⊆ C, W.Nonempty → (∀ w ∈ W, ∀ z ∈ C, E w z → z ∈ W) → W = C)
  (nC : ¬ Tr E C) (nC' : ¬ Tr E C')
  (cov : ∀ v, (v ∈ C ∨ v ∈ L) ∨ (v ∈ C' ∨ v ∈ M)) (disj : ∀ v, (v ∈ C ∨ v ∈ L) → v ∉ C')

include hP in
/-- `I(y)` is convex. -/
theorem conv {x w x' y : V} (hx : x ∈ C) (h1 : E x y) (h2 : E x' y) (h3 : E x x') (h4 : E x w) (h5 : E w x') : E w y :=
  hP x hx w h4 x' h3 y h1 h5 h2
include hQ in
/-- `O(x)` is convex. -/
theorem conv' {x y w y' : V} (hy : y' ∈ C') (h1 : E x y) (h2 : E x y') (h3 : E y y') (h4 : E y w) (h5 : E w y') : E x w :=
  hQ y' hy x h2 y h3 w h5 h1 h4

include T hP hQ cl conn nC in
theorem no_L {l y : V} (hl : l ∈ L) (hy : y ∈ C') (h : E l y) : ∀ x ∈ C, ¬ E x y := by
  intro x hx hxy
  have := conn {x | x ∈ C ∧ E x y} (fun v hv => hv.1) ⟨x, hx, hxy⟩ (by
    rintro w ⟨hw, hwy⟩ z hz hwz
    exact ⟨hz, hP w hw z hwz l (cl w hw l hl) y hwy (cl z hz l hl) h⟩)
  exact nC ((hQ y hy).mono fun v hv => by rw [← this] at hv; exact hv.2)

/-- `e` is the sink of `O(p)`. -/
abbrev SO (E : V → V → Prop) (C' : Set V) (p e : V) : Prop := Sink E {y | y ∈ C' ∧ E p y} e

include T hP hQ cl mc trL nout conn nC nC' cov disj in
/-- The sufficient condition. -/
theorem colouring {p : V} (hp : p ∈ C) (U X : Set V) (hU : ∀ u ∈ U, u ∈ C ∧ (u = p ∨ E p u)) (hX : X ⊆ C) (trX : Tr E X)
    (hUX : ∀ c ∈ C, c ∈ U ∨ c ∈ X)
    (cond : ∀ y ∈ C', ¬ E p y → (∃ u ∈ U, E u y) → (∃ x ∈ X, E x y) → ∃ e, SO E C' p e ∧ E e y) : Cover E := by
  have nonempty_out : ∀ y ∈ C', ∃ z ∈ C', E y z := by
    intro y hy
    by_contra h; push Not at h
    refine nC' ((tr_insert T.flip (E := flip E) (p := y) (hQ y hy).flip).flip.mono fun v hv => ?_)
    by_cases e : v = y
    · exact Or.inl e
    · exact Or.inr (T.not (Ne.symm e) (h v hv))
  have hC'0 : C'.Nonempty := by
    refine Set.ne_empty_iff_nonempty.1 ?_; rintro rfl; exact nC' (fun x hx => absurd hx (notMem_empty x))
  obtain ⟨q, hq, hqe⟩ : ∃ q ∈ C', ∀ e, SO E C' p e → ∀ z ∈ C', E e z → z ≠ q → E z q := by
    by_cases h : ∃ e, SO E C' p e
    · obtain ⟨e, he⟩ := h
      obtain ⟨z, hz, hez⟩ := nonempty_out e he.1.1
      obtain ⟨q, hq, hq2⟩ := exists_sink T (nout e he.1.1) ⟨z, hz, hez⟩
      refine ⟨q, hq.1, fun e' he' w hw hew hwq => ?_⟩
      have : e' = e := by by_contra hne; exact T.asym (he.2 e' he'.1 hne) (he'.2 e he.1 (Ne.symm hne))
      subst this; exact hq2 w ⟨hw, hew⟩ hwq
    · obtain ⟨q, hq⟩ := hC'0
      exact ⟨q, hq, fun e he => absurd ⟨e, he⟩ h⟩
  let W : Set V := {x | x ∈ U ∨ x ∈ L ∨ (x ∈ C' ∧ E p x)}
  have trW : Tr E W := (tr_insert T (hP p hp)).mono (by
    rintro x (h | h | h)
    · exact (hU x h).2
    · exact Or.inr (cl p hp x h)
    · exact Or.inr h.2)
  let Y0 : Set V := {y | y ∈ C' ∧ E q y ∧ ∀ w ∈ W, E y w}
  let Y1 : Set V := {y | y ∈ C' ∧ E q y ∧ ¬ E p y ∧ ¬ ∀ w ∈ W, E y w}
  have trY0 : Tr E Y0 := (nout q hq).mono fun y hy => ⟨hy.1, hy.2.1⟩
  have trY1 : Tr E Y1 := (nout q hq).mono fun y hy => ⟨hy.1, hy.2.1⟩
  have key : ∀ y ∈ Y1, ∀ x ∈ X, E y x := by
    rintro y ⟨hy, hqy, hpy, hW⟩ x hx
    have hxy : x ≠ y := by rintro rfl; exact disj x (Or.inl (hX hx)) hy
    refine T.not hxy fun hE => ?_
    push Not at hW
    obtain ⟨u, hu, huy⟩ := hW
    have hne : y ≠ u := by
      rintro rfl
      rcases hu with h | h | h
      · exact disj y (Or.inl (hU y h).1) hy
      · exact disj y (Or.inr h) hy
      · exact hpy h.2
    have huy := T.not hne huy
    obtain ⟨e, he, hey⟩ : ∃ e, SO E C' p e ∧ E e y := by
      rcases hu with h | h | h
      · exact cond y hy hpy ⟨u, h, huy⟩ ⟨x, hx, hE⟩
      · exact absurd hE (no_L T hP hQ cl conn nC h hy huy x (hX hx))
      · obtain ⟨e, he⟩ := exists_sink T (S := {y | y ∈ C' ∧ E p y}) ((hP p hp).mono fun v hv => hv.2) ⟨u, h⟩
        refine ⟨e, he, ?_⟩
        by_cases hue : u = e
        · rw [← hue]; exact huy
        have hye : y ≠ e := by rintro rfl; exact hpy he.1.2
        refine T.not hye fun h' => hpy ?_
        exact hQ e he.1.1 p he.1.2 u (he.2 u h hue) y h' h.2 huy
    have hyq : y ≠ q := (T.ne hqy).symm
    exact T.asym (hqe e he y hy hey hyq) hqy
  refine ⟨Y0 ∪ W, {x | x = q ∨ E x q}, Y1 ∪ X, Tr.union T trY0 trW fun a ha b hb => ha.2.2 b hb, ?_,
    Tr.union T trY1 trX key, fun v => ?_⟩
  · exact (tr_insert T.flip (E := flip E) (p := q) (hQ q hq).flip).flip
  · rcases cov v with (h | h) | (h | h)
    · rcases hUX v h with h | h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · by_cases h1 : v = q
      · exact Or.inr (Or.inl (Or.inl h1))
      by_cases h2 : E v q
      · exact Or.inr (Or.inl (Or.inr h2))
      have h3 := T.not h1 h2
      by_cases h4 : E p v
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨h, h4⟩)))
      by_cases h5 : ∀ w ∈ W, E v w
      · exact Or.inl (Or.inl ⟨h, h3, h5⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, h3, h4, h5⟩))
    · exact Or.inr (Or.inl (Or.inr (mc v h q hq)))

/-- `c'` is the next vertex after `c` in `C`. -/
def Succ (E : V → V → Prop) (C : Set V) (c c' : V) : Prop := c' ∈ C ∧ E c c' ∧ ∀ x ∈ C, E c x → x ≠ c' → E c' x

include T hP nin in
/-- Induction along the out-neighbourhood of `p` in `C`. -/
theorem walk {p : V} (hp : p ∈ C) (J : V → Prop) (h0 : J p)
    (step : ∀ d c, d ∈ C → (d = p ∨ E p d) → E p c → Succ E C d c → J d → J c) : ∀ c ∈ C, E p c → J c := by
  have key : ∀ n : ℕ, ∀ c ∈ C, E p c → {x | x ∈ C ∧ E p x ∧ E x c}.ncard = n → J c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc hpc hn
      let S : Set V := {x | x = p ∨ (x ∈ C ∧ E p x ∧ E x c)}
      have trS : Tr E S := (tr_insert T (hP p hp)).mono (by rintro x (h | h); exacts [Or.inl h, Or.inr h.2.1])
      obtain ⟨d, hd, hd2⟩ := exists_sink T trS ⟨p, Or.inl rfl⟩
      have hdC : d ∈ C := by rcases hd with rfl | h; exacts [hp, h.1]
      have hdc : E d c := by rcases hd with rfl | h; exacts [hpc, h.2.2]
      have hs : Succ E C d c := by
        refine ⟨hc, hdc, fun z hz hdz hzc => T.not hzc fun hzc' => ?_⟩
        by_cases hzp : z = p
        · rcases hd with h | h
          · exact T.ne hdz (by rw [h, hzp])
          · rw [hzp] at hdz; exact T.asym h.2.1 hdz
        by_cases hpz : E p z
        · exact T.asym (hd2 z (Or.inr ⟨hz, hpz, hzc'⟩) (T.ne hdz).symm) hdz
        · have hzp' := T.not (Ne.symm hzp) hpz
          rcases hd with h | h
          · rw [h] at hdz; exact hpz hdz
          · exact T.asym (nin c hc p ⟨hp, hpc⟩ d ⟨hdC, hdc⟩ z ⟨hz, hzc'⟩ h.2.1 hdz) hzp'
      rcases hd with h | h
      · subst h; exact step d c hdC (Or.inl rfl) hpc hs h0
      · refine step d c hdC (Or.inr h.2.1) hpc hs (ih _ ?_ d h.1 h.2.1 rfl)
        rw [← hn]
        refine ncard_lt_ncard ⟨fun x hx => ⟨hx.1, hx.2.1, hP p hp x hx.2.1 d h.2.1 c hpc hx.2.2 h.2.2⟩, fun hsub => ?_⟩ (Set.toFinite _)
        have := (hsub h).2.2
        exact T.asym this this
  exact fun c hc hpc => key _ c hc hpc rfl

include T hP hQ cl mc trL nin nout conn nC nC' cov disj in
theorem core : Cover E := by
  have trO : ∀ c ∈ C, Tr E {y | y ∈ C' ∧ E c y} := fun c hc => (hP c hc).mono fun v hv => hv.2
  have trN : ∀ c ∈ C, Tr E {x | x ∈ C ∧ E c x} := fun c hc => (hP c hc).mono fun v hv => hv.2
  have inC : ∀ c ∈ C, ∃ x ∈ C, E x c := by
    intro c hc; by_contra h; push Not at h
    refine nC ((tr_insert T (hP c hc)).mono fun v hv => ?_)
    by_cases e : v = c
    · exact Or.inl e
    · exact Or.inr (T.not e (h v hv))
  have outC : ∀ c ∈ C, ∃ x ∈ C, E c x := by
    intro c hc; by_contra h; push Not at h
    have h1 : Tr E {x | x = c ∨ (x ∈ C ∧ E x c)} := by
      have := Tr.union T (A := {x | x ∈ C ∧ E x c}) (B := {c}) (nin c hc) (by rintro x rfl y rfl z rfl a; exact absurd a (T.asym a))
        (by rintro a ha b rfl; exact ha.2)
      exact this.mono (by rintro x (h | h); exacts [Or.inr h, Or.inl h])
    refine nC (h1.mono fun v hv => ?_)
    by_cases e : v = c
    · exact Or.inl e
    · exact Or.inr ⟨hv, T.not (Ne.symm e) (h v hv)⟩
  by_cases case1 : ∃ c ∈ C, ∃ c', Succ E C c c' ∧ ∀ y ∈ C', E c y → ¬ E c' y
  · obtain ⟨c, hc, c', ⟨hc', hcc', hsrc⟩, hno⟩ := case1
    obtain ⟨x0, hx0, hx0c⟩ := inC c hc
    obtain ⟨p, ⟨hp, hpc⟩, hps⟩ := exists_source T (nin c hc) ⟨x0, hx0, hx0c⟩
    refine colouring T hP hQ cl mc trL nout conn nC nC' cov disj hp {x | x ∈ C ∧ (x = c ∨ E x c)} {x | x ∈ C ∧ E c x} ?_
      (fun x hx => hx.1) (trN c hc) ?_ ?_
    · rintro u ⟨hu, h | h⟩
      · rw [h]; exact ⟨hc, Or.inr hpc⟩
      · by_cases e : u = p
        · exact ⟨hu, Or.inl e⟩
        · exact ⟨hu, Or.inr (hps u ⟨hu, h⟩ e)⟩
    · intro x hx
      by_cases e : x = c
      · exact Or.inl ⟨hx, Or.inl e⟩
      by_cases h : E x c
      · exact Or.inl ⟨hx, Or.inr h⟩
      · exact Or.inr ⟨hx, T.not e h⟩
    · rintro y hy hpy ⟨u, ⟨hu, huc⟩, huy⟩ ⟨x, ⟨hx, hcx⟩, hxy⟩
      exfalso
      have hcy : E c y := by
        rcases huc with rfl | huc
        · exact huy
        have hux : u ≠ x := by rintro rfl; exact T.asym huc hcx
        rcases T.tot hux with h | h
        · exact conv hP hu huy hxy h huc hcx
        · exfalso
          have hup : u ≠ p := by rintro rfl; exact hpy huy
          have hpu := hps u ⟨hu, huc⟩ hup
          have hxp : p ≠ x := by rintro rfl; exact hpy hxy
          have h2 : E x p := T.not hxp fun hpx =>
            T.asym (hP p hp x hpx u hpu c hpc h huc) hcx
          exact hpy (conv hP hx hxy huy h h2 hpu)
      refine hno y hy hcy ?_
      by_cases e : x = c'
      · rw [← e]; exact hxy
      · exact conv hP hc hcy hxy hcx hcc' (hsrc x hx hcx e)
  · push Not at case1
    have exS : ∀ c ∈ C, ∃ c', Succ E C c c' := by
      intro c hc
      obtain ⟨x, hx, hcx⟩ := outC c hc
      obtain ⟨t, ht, h2⟩ := exists_source T (trN c hc) ⟨x, hx, hcx⟩
      exact ⟨t, ht.1, ht.2, fun x hx h hne => h2 x ⟨hx, h⟩ hne⟩
    have exE : ∀ c ∈ C, ∃ e, SO E C' c e := by
      intro c hc
      obtain ⟨c', hs⟩ := exS c hc
      obtain ⟨y, hy, h1, -⟩ := case1 c hc c' hs
      exact exists_sink T (trO c hc) ⟨y, hy, h1⟩
    have E1 : ∀ c ∈ C, ∀ c' e, Succ E C c c' → SO E C' c e → E c' e := by
      intro c hc c' e hs he
      obtain ⟨y, hy, h1, h2⟩ := case1 c hc c' hs
      by_cases h : y = e
      · rw [← h]; exact h2
      · exact hP c hc c' hs.2.1 y h1 e he.1.2 h2 (he.2 y ⟨hy, h1⟩ h)
    -- if `y` stays in `O` from `a` to `b`, so does everything after `y` in `O(a)`
    have stay : ∀ a ∈ C, ∀ y ∈ C', ∀ z ∈ C', E a y → E a z → E y z → ∀ b ∈ C, E a b → E b y → E b z := by
      intro a ha y hy z hz hay haz hyz
      refine walk T hP nin ha (fun c => E c y → E c z) (fun _ => haz) ?_
      intro d c hd hd2 hac hs ih hcy
      have hdy : E d y := by
        rcases hd2 with rfl | h
        · exact hay
        · exact conv hP ha hay hcy hac h hs.2.1
      have hdz := ih hdy
      obtain ⟨e, he⟩ := exE d hd
      have hce := E1 d hd c e hs he
      by_cases h1 : z = e
      · rw [h1]; exact hce
      have hze := he.2 z ⟨hz, hdz⟩ h1
      have h2 : y ≠ e := by rintro rfl; exact T.asym hyz hze
      exact conv' hQ he.1.1 hcy hce (he.2 y ⟨hy, hdy⟩ h2) hyz hze
    by_contra hcov
    -- the condition fails for every `p`
    have fail : ∀ p ∈ C, ∀ a, Sink E {x | x ∈ C ∧ E p x} a → ∀ ep, SO E C' p ep → ∀ ea, SO E C' a ea → E ea ep ∧ ¬ E a ep := by
      intro p hp a ha ep hep ea hea
      have h : ¬ ∀ y ∈ C', ¬ E p y → (∃ u ∈ {x | x ∈ C ∧ (x = p ∨ E p x)}, E u y) → (∃ x ∈ {x | x ∈ C ∧ E x p}, E x y) →
          ∃ e, SO E C' p e ∧ E e y := by
        intro cond
        refine hcov (colouring T hP hQ cl mc trL nout conn nC nC' cov disj hp {x | x ∈ C ∧ (x = p ∨ E p x)} {x | x ∈ C ∧ E x p}
          (fun u hu => hu) (fun x hx => hx.1) (nin p hp) (fun c hc => ?_) cond)
        by_cases e : c = p
        · exact Or.inl ⟨hc, Or.inl e⟩
        by_cases h : E p c
        · exact Or.inl ⟨hc, Or.inr h⟩
        · exact Or.inr ⟨hc, T.not (Ne.symm e) h⟩
      push Not at h
      obtain ⟨y, hy, hpy, ⟨u, ⟨hu, hup⟩, huy⟩, ⟨x, ⟨hx, hxp⟩, hxy⟩, hno⟩ := h
      have hpu : E p u := hup.resolve_left (by rintro rfl; exact hpy huy)
      have hyep : E y ep := T.not (by rintro rfl; exact hpy hep.1.2) (hno ep hep)
      have hxu : x ≠ u := by rintro rfl; exact T.asym hpu hxp
      have hux : E u x := T.not hxu fun h => hpy (conv hP hx hxy huy h hxp hpu)
      have hay : E a y := by
        by_cases e : u = a
        · rw [← e]; exact huy
        have hua := ha.2 u ⟨hu, hpu⟩ e
        have hxa : x ≠ a := by rintro rfl; exact T.asym ha.1.2 hxp
        refine conv hP hu huy hxy hux hua (T.not hxa fun h => ?_)
        exact T.asym (nin a ha.1.1 p ⟨hp, ha.1.2⟩ u ⟨hu, hua⟩ x ⟨hx, h⟩ hpu hux) hxp
      have haep : ¬ E a ep := fun h => hpy (hQ ep hep.1.1 p hep.1.2 a h y hyep ha.1.2 hay)
      refine ⟨?_, haep⟩
      by_cases e : y = ea
      · rw [← e]; exact hyep
      have hyea := hea.2 y ⟨hy, hay⟩ e
      refine T.not (by rintro rfl; exact haep hea.1.2) fun h => haep ?_
      exact hQ ea hea.1.1 a hea.1.2 y hyea ep h hay hyep
    have hC0 : C.Nonempty := by
      refine Set.ne_empty_iff_nonempty.1 ?_; rintro rfl; exact nC (fun x hx => absurd hx (notMem_empty x))
    obtain ⟨p, hp⟩ := hC0
    have exA : ∀ c ∈ C, ∃ a, Sink E {x | x ∈ C ∧ E c x} a := fun c hc => by
      obtain ⟨x, hx, h⟩ := outC c hc; exact exists_sink T (trN c hc) ⟨x, hx, h⟩
    obtain ⟨a, ha⟩ := exA p hp
    obtain ⟨b, hb⟩ := exA a ha.1.1
    obtain ⟨ep, hep⟩ := exE p hp
    obtain ⟨ea, hea⟩ := exE a ha.1.1
    obtain ⟨y, hy⟩ := exE b hb.1.1
    obtain ⟨h1, h1'⟩ := fail p hp a ha ep hep ea hea
    obtain ⟨h2, h2'⟩ := fail a ha.1.1 b hb ea hea y hy
    have npb : ¬ E p b := fun h => by
      by_cases e : b = a
      · rw [e] at hb; exact T.ne hb.1.2 rfl
      · exact T.asym (ha.2 b ⟨hb.1.1, h⟩ e) hb.1.2
    have hbp : E b p := T.not (by rintro rfl; exact T.asym ha.1.2 hb.1.2) npb
    have nay : ¬ E a y := fun h => h2' (stay a ha.1.1 y hy.1.1 ea hea.1.1 h hea.1.2 h2 b hb.1.1 hb.1.2 hy.1.2)
    have npea : ¬ E p ea := fun h => h1' (stay p hp ea hea.1.1 ep hep.1.1 h hep.1.2 h1 a ha.1.1 ha.1.2 hea.1.2)
    have npy : ¬ E p y := fun h => by
      have hne : y ≠ ep := by rintro rfl; exact T.asym h1 h2
      exact npea (conv' hQ hep.1.1 h hep.1.2 (hep.2 y ⟨hy.1.1, h⟩ hne) h2 h1)
    obtain ⟨c, hc, hpc, hcy⟩ : ∃ c ∈ C, E p c ∧ E c y := by
      by_contra hno; push Not at hno
      have J := walk T hP nin hp (fun c => ∀ e, SO E C' c e → E e y ∨ (E y e ∧ E y ep ∧ (e = ep ∨ E ep e))) (by
        intro e he
        have : e = ep := by by_contra hne; exact T.asym (hep.2 e he.1 hne) (he.2 ep hep.1 (Ne.symm hne))
        subst this
        rcases T.tot (show e ≠ y by rintro rfl; exact npy he.1.2) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, h, Or.inl rfl⟩) (by
        intro d c hd hd2 hpc hs ih e he
        obtain ⟨f, hf⟩ := exE d hd
        have hcf := E1 d hd c f hs hf
        have ncy := hno c hs.1 hpc
        by_cases hfe : f = e
        · rw [← hfe]; exact ih f hf
        have hfe' := he.2 f ⟨hf.1.1, hcf⟩ hfe
        rcases T.tot (show e ≠ y by rintro rfl; exact ncy he.1.2) with h | h
        · exact Or.inl h
        rcases ih f hf with g | ⟨g1, g2, g3⟩
        · exact absurd (conv' hQ he.1.1 hcf he.1.2 hfe' g h) ncy
        · refine Or.inr ⟨h, g2, Or.inr ?_⟩
          rcases g3 with g3 | g3
          · rw [← g3]; exact hfe'
          · exact nout y hy.1.1 ep ⟨hep.1.1, g2⟩ f ⟨hf.1.1, g1⟩ e ⟨he.1.1, h⟩ g3 hfe') a ha.1.1 ha.1.2 ea hea
      rcases J with g | ⟨-, -, g | g⟩
      · exact T.asym g h2
      · rw [g] at h1; exact T.ne h1 rfl
      · exact T.asym g h1
    have hca : E c a := ha.2 c ⟨hc, hpc⟩ (by rintro rfl; exact nay hcy)
    have hcb : c ≠ b := by rintro rfl; exact npb hpc
    rcases T.tot hcb with h | h
    · exact nay (conv hP hc hcy hy.1.2 h hca hb.1.2)
    · exact npy (conv hP hb.1.1 hy.1.2 hcy h hbp hpc)
end Main

theorem easy [Finite V] (T : Tour E) {P : Set V} (hP : ∀ p ∈ P, Tr E {x | E p x}) (hQ : Tr E Pᶜ) : Cover E := by
  by_cases h : Tr E P
  · exact ⟨P, Pᶜ, ∅, h, hQ, fun x hx => absurd hx (notMem_empty x), fun v => by by_cases h : v ∈ P <;> simp [h]⟩
  obtain ⟨C, L, S⟩ := structure_lemma T hP h
  have h0 : C.Nonempty := by
    refine Set.ne_empty_iff_nonempty.1 ?_; rintro rfl; exact S.ntr (fun x hx => absurd hx (notMem_empty x))
  obtain ⟨c, hc⟩ := h0
  refine ⟨{x | x = c ∨ E c x}, {x | x ∈ C ∧ E x c}, Pᶜ, tr_insert T (hP c ((S.cov c).2 (Or.inl hc))), S.nin c hc, hQ, fun v => ?_⟩
  by_cases hv : v ∈ P
  · rcases (S.cov v).1 hv with h | h
    · by_cases e : v = c
      · exact Or.inl (Or.inl e)
      by_cases h' : E v c
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inl (Or.inr (T.not e h'))
    · exact Or.inl (Or.inr (S.cl c hc v h))
  · exact Or.inr (Or.inr hv)

/-- If every vertex of a finite tournament has a transitive out- or in-neighbourhood, three transitive sets cover it. -/
theorem main [Finite V] (T : Tour E) (H : ∀ v, Tr E {x | E v x} ∨ Tr E {x | E x v}) : Cover E := by
  let P : Set V := {v | Tr E {x | E v x}}
  have hP : ∀ p ∈ P, Tr E {x | E p x} := fun p hp => hp
  have hQ : ∀ q ∈ Pᶜ, Tr E {x | E x q} := fun q hq => (H q).resolve_left hq
  have hQ' : ∀ q ∈ Pᶜ, Tr (flip E) {x | flip E q x} := fun q hq => (hQ q hq).flip
  by_cases h1 : Tr E Pᶜ
  · exact easy T hP h1
  by_cases h2 : Tr E P
  · exact (easy T.flip hQ' (by rw [compl_compl]; exact h2.flip)).flip
  obtain ⟨C, L, S⟩ := structure_lemma T hP h2
  obtain ⟨C', M, S'⟩ := structure_lemma T.flip hQ' (fun h => h1 h.flip)
  refine core (C := C) (L := L) (M := M) (C' := C') T (fun p hp => hP p ((S.cov p).2 (Or.inl hp))) (fun y hy => hQ y ((S'.cov y).2 (Or.inl hy)))
    S.cl (fun m hm y hy => S'.cl y hy m hm) S.trL S.nin (fun y hy => (S'.nin y hy).flip) S.conn S.ntr (fun h => S'.ntr h.flip) ?_ ?_
  · intro v
    by_cases h : v ∈ P
    · exact Or.inl ((S.cov v).1 h)
    · exact Or.inr ((S'.cov v).1 h)
  · intro v h h'
    exact (S'.cov v).2 (Or.inl h') ((S.cov v).2 h)

/-- Problem 24: a tournament that is not a union of three transitive sets (chromatic number at least 4) has a vertex with a cyclic
triangle among its out-neighbours and a cyclic triangle among its in-neighbours. -/
theorem answer_is_yes [Finite V] (T : Tour E) (h : ¬ Cover E) : ∃ v,
    (∃ x y z, E v x ∧ E v y ∧ E v z ∧ E x y ∧ E y z ∧ E z x) ∧ (∃ x y z, E x v ∧ E y v ∧ E z v ∧ E x y ∧ E y z ∧ E z x) := by
  by_contra hn
  refine h (main T fun v => ?_)
  by_contra hv; push Not at hv
  refine hn ⟨v, ?_, ?_⟩
  · have := hv.1; rw [tr_iff T, not_not] at this
    obtain ⟨x, hx, y, hy, z, hz, a, b, c⟩ := this; exact ⟨x, y, z, hx, hy, hz, a, b, c⟩
  · have := hv.2; rw [tr_iff T, not_not] at this
    obtain ⟨x, hx, y, hy, z, hz, a, b, c⟩ := this; exact ⟨x, y, z, hx, hy, hz, a, b, c⟩

#print axioms main
#print axioms answer_is_yes
end TournamentTriangles
