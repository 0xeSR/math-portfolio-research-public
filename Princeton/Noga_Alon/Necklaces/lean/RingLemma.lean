import Mathlib

/-!
Inequality part of the lemma on a ring and a swap (Lemma "ring" of the note).

Thieves a, b, c have fixed beads of total value A, B, C. Beads p, q, r (state P) are permuted cyclically to p', q', r'
(state Q). Beads z0 ≤ z1 are exchanged between a and b: in state 0 thief a holds z0 and b holds z1, in state 1 conversely.
"Not EF1" enters only through its consequence: the value without the largest bead of some other bundle exceeds the
poorest value, and that quantity is at most (fixed part) + min of the two moving beads.
-/

namespace RingLemma

/-- labels a,a in swap state 0 and b,c in swap state 1: impossible. -/
theorem case_beta (A B C p q r p' q' r' z0 z1 : ℝ) (hz : 0 ≤ z0) (hz1 : z0 ≤ z1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr' : 0 ≤ r') (hq' : 0 ≤ q')
    -- a poorest in P0 and in Q0
    (h2 : A + p' + z0 ≤ C + r')
    -- not EF1 in P0 (a poorest), P1 (b poorest), Q1 (c poorest)
    (n1 : B + min q z1 > A + p + z0 ∨ C > A + p + z0)
    (n2 : A + min p z1 > B + q + z0 ∨ C > B + q + z0)
    (n3 : A + min p' z1 > C + r' ∨ B + min q' z0 > C + r') : False := by
  have := min_le_left q z1; have := min_le_left p z1; have := min_le_left p' z1; have := min_le_right q' z0
  rcases n3 with h | h
  · linarith
  · rcases n2 with k | k
    · rcases n1 with l | l <;> linarith
    · linarith

/-- labels c,b on side P and a,a on side Q: impossible. -/
theorem case_alpha_a (A B C p q r p' q' z0 z1 : ℝ) (hz : 0 ≤ z0) (hz1 : z0 ≤ z1)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hp' : 0 ≤ p')
    -- not EF1 in P0 (c poorest), P1 (b poorest), Q1 (a poorest)
    (n1 : A + min p z0 > C + r ∨ B + min q z1 > C + r)
    (n2 : A + min p z1 > B + q + z0 ∨ C > B + q + z0)
    (n3 : B + min q' z0 > A + p' + z1 ∨ C > A + p' + z1) : False := by
  have := min_le_right p z0; have := min_le_left q z1; have := min_le_right p z1; have := min_le_right q' z0
  rcases n2 with h | h <;> rcases n1 with k | k <;> rcases n3 with l | l <;> linarith

/-- labels a,b on side P = (y0,y1,y2) and c,c on side Q = (y2,y0,y1): two explicit splittings are EF1.
First: a gets y2, z0; b gets y1, z1; c gets y0. Second: a gets y1, z1; b gets y0, z0; c gets y2. -/
theorem case_alpha_c (A B C y0 y1 y2 z0 z1 : ℝ) (hz : 0 ≤ z0) (hz1 : z0 ≤ z1)
    (h0 : 0 ≤ y0) (h1 : 0 ≤ y1) (h2 : 0 ≤ y2)
    -- c is poorest in Q0 (tight inequalities)
    (c1 : C + y1 ≤ A + y2 + z0) (c2 : C + y1 ≤ B + y0 + z0)
    -- not EF1 in P0 (a poorest), P1 (b poorest), Q0, Q1 (c poorest)
    (n1 : B + min y1 z1 > A + y0 + z0 ∨ C > A + y0 + z0)
    (n2 : A + min y0 z1 > B + y1 + z0 ∨ C > B + y1 + z0)
    (n3 : A + min y2 z0 > C + y1 ∨ B + min y0 z1 > C + y1)
    (n4 : A + min y2 z1 > C + y1 ∨ B + min y0 z0 > C + y1) :
    -- upper bounds for the values without the largest beads are at most all three values
    (max (A + min y2 z0) (max (B + min y1 z1) C) ≤ min (A + y2 + z0) (min (B + y1 + z1) (C + y0))) ∧
    (max (A + min y1 z1) (max (B + min y0 z0) C) ≤ min (A + y1 + z1) (min (B + y0 + z0) (C + y2))) := by
  have := min_le_left y1 z1; have := min_le_right y1 z1; have := min_le_left y0 z1; have := min_le_right y0 z1
  have := min_le_right y2 z0; have := min_le_left y2 z0; have := min_le_right y2 z1; have := min_le_right y0 z0
  have := min_le_left y0 z0
  have iv : C > B + y1 + z0 := by
    rcases n2 with h | h
    · rcases n1 with k | k
      · linarith
      · rcases n3 with l | l <;> linarith
    · exact h
  have ii : C > A + y0 + z0 := by rcases n1 with h | h <;> linarith
  have vi : B + min y0 z1 > C + y1 := by rcases n3 with h | h <;> linarith
  have vii : A + min y2 z1 > C + y1 := by rcases n4 with h | h <;> linarith
  constructor <;> simp only [max_le_iff, le_min_iff] <;> refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith

end RingLemma

#print axioms RingLemma.case_beta
#print axioms RingLemma.case_alpha_a
#print axioms RingLemma.case_alpha_c
