import Mathlib

/-!
Stackings of perfect fcc layers in ℝ⁴ are bar-rigid: every first-order motion that keeps all contact
lengths fixed is a rigid motion of ℝ⁴ (theorem `stacking_rigid`).  Also: every two-sided sequence of
interfaces occurs (`exists_stack`), the spheres do not overlap (`packing`), and no further sphere fits (`saturated`).
Spheres have diameter √2.  Not formalized: force balance, strict jamming, and the number variance.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Stacking

/-- `Q` propagates: a point of `D₃` with three neighbours in `Q` in independent directions is in `Q`. -/
def Good (Q : ℤ → ℤ → ℤ → Prop) : Prop := ∀ a b c a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℤ, Even (a+b+c) →
  (a-a1)^2+(b-b1)^2+(c-c1)^2 = 2 → (a-a2)^2+(b-b2)^2+(c-c2)^2 = 2 → (a-a3)^2+(b-b3)^2+(c-c3)^2 = 2 →
  (a-a1)*((b-b2)*(c-c3)-(b-b3)*(c-c2)) - (b-b1)*((a-a2)*(c-c3)-(a-a3)*(c-c2))
    + (c-c1)*((a-a2)*(b-b3)-(a-a3)*(b-b2)) ≠ 0 →
  Q a1 b1 c1 → Q a2 b2 c2 → Q a3 b3 c3 → Q a b c

/-- the six vertices of the octahedron with centre `(a,b,c)` -/
def Oct (Q : ℤ → ℤ → ℤ → Prop) (a b c : ℤ) : Prop :=
  Q (a+1) b c ∧ Q (a-1) b c ∧ Q a (b+1) c ∧ Q a (b-1) c ∧ Q a b (c+1) ∧ Q a b (c-1)

lemma congrQ {Q : ℤ → ℤ → ℤ → Prop} {a b c a' b' c' : ℤ} (h : Q a b c) (h1 : a = a') (h2 : b = b') (h3 : c = c') :
    Q a' b' c' := by subst h1 h2 h3; exact h

lemma step_xy {Q : ℤ → ℤ → ℤ → Prop} (hQ : Good Q) {a b c : ℤ} (hodd : ¬ Even (a+b+c)) (i j : ℤ)
    (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) (h : Oct Q a b c) : Oct Q (a+i) (b+j) c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have S1 : Q a (b+j) c := by rcases hj with rfl | rfl; exacts [h3, h4]
  have S2 : Q (a+i) b c := by rcases hi with rfl | rfl; exacts [h1, h2]
  have i2 : i^2 = 1 := by rcases hi with rfl | rfl <;> norm_num
  have j2 : j^2 = 1 := by rcases hj with rfl | rfl <;> norm_num
  have ne : i*j ≠ 0 := by rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> norm_num
  have odd : (a+b+c) % 2 = 1 := by rw [Int.not_even_iff] at hodd; exact hodd
  have T1 : Q (a+i) (b+j) (c+1) := by
    refine hQ _ _ _ a b (c+1) a (b+j) c (a+i) b c ?_ ?_ ?_ ?_ ?_ h5 S1 S2
    · rw [Int.even_iff]; omega
    · linear_combination i2 + j2
    · linear_combination i2
    · linear_combination j2
    · intro h; apply ne; have : 2*(i*j) = 0 := by linear_combination -h
      omega
  have T2 : Q (a+i) (b+j) (c-1) := by
    refine hQ _ _ _ a b (c-1) a (b+j) c (a+i) b c ?_ ?_ ?_ ?_ ?_ h6 S1 S2
    · rw [Int.even_iff]; omega
    · linear_combination i2 + j2
    · linear_combination i2
    · linear_combination j2
    · intro h; apply ne; have : 2*(i*j) = 0 := by linear_combination h
      omega
  have A : Q (a+2*i) (b+j) c := by
    refine hQ _ _ _ (a+i) (b+j) (c+1) (a+i) (b+j) (c-1) (a+i) b c ?_ ?_ ?_ ?_ ?_ T1 T2 S2
    · rw [Int.even_iff]; omega
    · linear_combination i2
    · linear_combination i2
    · linear_combination i2 + j2
    · intro h; apply ne; have : 2*(i*j) = 0 := by linear_combination -h
      omega
  have B : Q (a+i) (b+2*j) c := by
    refine hQ _ _ _ (a+i) (b+j) (c+1) (a+i) (b+j) (c-1) a (b+j) c ?_ ?_ ?_ ?_ ?_ T1 T2 S1
    · rw [Int.even_iff]; omega
    · linear_combination j2
    · linear_combination j2
    · linear_combination i2 + j2
    · intro h; apply ne; have : 2*(i*j) = 0 := by linear_combination h
      omega
  refine ⟨?_, ?_, ?_, ?_, T1, T2⟩
  · rcases hi with rfl | rfl
    · exact congrQ A (by ring) rfl rfl
    · exact congrQ S1 (by ring) rfl rfl
  · rcases hi with rfl | rfl
    · exact congrQ S1 (by ring) rfl rfl
    · exact congrQ A (by ring) rfl rfl
  · rcases hj with rfl | rfl
    · exact congrQ B rfl (by ring) rfl
    · exact congrQ S2 rfl (by ring) rfl
  · rcases hj with rfl | rfl
    · exact congrQ S2 rfl (by ring) rfl
    · exact congrQ B rfl (by ring) rfl

lemma good_swap {Q : ℤ → ℤ → ℤ → Prop} (hQ : Good Q) : Good (fun a b c => Q a c b) := by
  intro a b c a1 b1 c1 a2 b2 c2 a3 b3 c3 h0 h1 h2 h3 hd q1 q2 q3
  refine hQ a c b a1 c1 b1 a2 c2 b2 a3 c3 b3 ?_ ?_ ?_ ?_ ?_ q1 q2 q3
  · rw [Int.even_iff] at *; omega
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · intro h; apply hd; linear_combination -h

lemma step_xz {Q : ℤ → ℤ → ℤ → Prop} (hQ : Good Q) {a b c : ℤ} (hodd : ¬ Even (a+b+c)) (i j : ℤ)
    (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) (h : Oct Q a b c) : Oct Q (a+i) b (c+j) := by
  have := step_xy (good_swap hQ) (a := a) (b := c) (c := b) (by rw [Int.even_iff] at *; omega) i j hi hj
    ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩
  exact ⟨this.1, this.2.1, this.2.2.2.2.1, this.2.2.2.2.2, this.2.2.1, this.2.2.2.1⟩

lemma congrOct {Q : ℤ → ℤ → ℤ → Prop} {a b c a' b' c' : ℤ} (h : Oct Q a b c) (h1 : a = a') (h2 : b = b')
    (h3 : c = c') : Oct Q a' b' c' := by subst h1 h2 h3; exact h

lemma oct_all {Q : ℤ → ℤ → ℤ → Prop} (hQ : Good Q) (h0 : Oct Q 1 0 0) :
    ∀ a b c : ℤ, ¬ Even (a+b+c) → Oct Q a b c := by
  have c1 : ∀ n : ℤ, Oct Q (1+2*n) 0 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => exact congrOct h0 (by ring) rfl rfl
    | succ i ih =>
      have s1 := step_xy hQ (by rw [Int.even_iff]; omega) 1 1 (Or.inl rfl) (Or.inl rfl) ih
      have s2 := step_xy hQ (by rw [Int.even_iff]; omega) 1 (-1) (Or.inl rfl) (Or.inr rfl) s1
      exact congrOct s2 (by ring) (by ring) rfl
    | pred i ih =>
      have s1 := step_xy hQ (by rw [Int.even_iff]; omega) (-1) 1 (Or.inr rfl) (Or.inl rfl) ih
      have s2 := step_xy hQ (by rw [Int.even_iff]; omega) (-1) (-1) (Or.inr rfl) (Or.inr rfl) s1
      exact congrOct s2 (by ring) (by ring) rfl
  have c2 : ∀ b s : ℤ, s % 2 = 1 → Oct Q (s-b) b 0 := by
    intro b
    induction b using Int.induction_on with
    | zero => intro s hs; exact congrOct (c1 ((s-1)/2)) (by omega) rfl rfl
    | succ i ih =>
      intro s hs
      exact congrOct (step_xy hQ (by rw [Int.even_iff]; omega) (-1) 1 (Or.inr rfl) (Or.inl rfl) (ih s hs))
        (by ring) (by ring) rfl
    | pred i ih =>
      intro s hs
      exact congrOct (step_xy hQ (by rw [Int.even_iff]; omega) 1 (-1) (Or.inl rfl) (Or.inr rfl) (ih s hs))
        (by ring) (by ring) rfl
  have c3 : ∀ c b s : ℤ, s % 2 = 1 → Oct Q (s-b-c) b c := by
    intro c
    induction c using Int.induction_on with
    | zero => intro b s hs; exact congrOct (c2 b s hs) (by ring) rfl rfl
    | succ i ih =>
      intro b s hs
      exact congrOct (step_xz hQ (by rw [Int.even_iff]; omega) (-1) 1 (Or.inr rfl) (Or.inl rfl) (ih b s hs))
        (by ring) rfl (by ring)
    | pred i ih =>
      intro b s hs
      exact congrOct (step_xz hQ (by rw [Int.even_iff]; omega) 1 (-1) (Or.inl rfl) (Or.inr rfl) (ih b s hs))
        (by ring) rfl (by ring)
  intro a b c h
  rw [Int.not_even_iff] at h
  exact congrOct (c3 c b (a+b+c) h) (by ring) rfl rfl

lemma good_all {Q : ℤ → ℤ → ℤ → Prop} (hQ : Good Q) (h0 : Oct Q 1 0 0) :
    ∀ a b c : ℤ, Even (a+b+c) → Q a b c := by
  intro a b c h
  have := (oct_all hQ h0 (a+1) b c (by rw [Int.even_iff] at *; omega)).2.1
  exact congrQ this (by ring) rfl rfl

/-- Contacts inside a layer keep their length to first order. -/
def BarIn (X Y Z : ℤ → ℤ → ℤ → ℝ) : Prop := ∀ a b c a' b' c' : ℤ, Even (a+b+c) → Even (a'+b'+c') →
  (a'-a)^2+(b'-b)^2+(c'-c)^2 = 2 →
  (X a' b' c' - X a b c) * (a'-a) + (Y a' b' c' - Y a b c) * (b'-b) + (Z a' b' c' - Z a b c) * (c'-c) = 0

lemma parity_of_contact {a b c a' b' c' : ℤ} (h : Even (a+b+c)) (hc : (a-a')^2+(b-b')^2+(c-c')^2 = 2) :
    Even (a'+b'+c') := by
  have h1 : Even ((a-a')^2+(b-b')^2+(c-c')^2) := by rw [hc]; decide
  simp only [Int.even_add, Int.even_pow, Int.even_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_true] at *
  tauto

lemma barIn_zero_good {X Y Z : ℤ → ℤ → ℤ → ℝ} (h : BarIn X Y Z) :
    Good (fun a b c => X a b c = 0 ∧ Y a b c = 0 ∧ Z a b c = 0) := by
  intro a b c a1 b1 c1 a2 b2 c2 a3 b3 c3 h0 h1 h2 h3 hd q1 q2 q3
  have e1 := h a1 b1 c1 a b c (parity_of_contact h0 h1) h0 h1
  have e2 := h a2 b2 c2 a b c (parity_of_contact h0 h2) h0 h2
  have e3 := h a3 b3 c3 a b c (parity_of_contact h0 h3) h0 h3
  rw [q1.1, q1.2.1, q1.2.2] at e1
  rw [q2.1, q2.2.1, q2.2.2] at e2
  rw [q3.1, q3.2.1, q3.2.2] at e3
  have hd' : ((a:ℝ)-a1)*(((b:ℝ)-b2)*(c-c3)-(b-b3)*(c-c2)) - (b-b1)*((a-a2)*(c-c3)-(a-a3)*(c-c2))
    + (c-c1)*((a-a2)*(b-b3)-(a-a3)*(b-b2)) ≠ 0 := by exact_mod_cast hd
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hd'
    linear_combination (((b:ℝ)-b2)*(c-c3)-(b-b3)*(c-c2)) * e1 - (((b:ℝ)-b1)*(c-c3)-(b-b3)*(c-c1)) * e2
      + (((b:ℝ)-b1)*(c-c2)-(b-b2)*(c-c1)) * e3
  · apply mul_left_cancel₀ hd'
    linear_combination -(((a:ℝ)-a2)*(c-c3)-(a-a3)*(c-c2)) * e1 + (((a:ℝ)-a1)*(c-c3)-(a-a3)*(c-c1)) * e2
      - (((a:ℝ)-a1)*(c-c2)-(a-a2)*(c-c1)) * e3
  · apply mul_left_cancel₀ hd'
    linear_combination (((a:ℝ)-a2)*(b-b3)-(a-a3)*(b-b2)) * e1 - (((a:ℝ)-a1)*(b-b3)-(a-a3)*(b-b1)) * e2
      + (((a:ℝ)-a1)*(b-b2)-(a-a2)*(b-b1)) * e3

/-- **Rigidity of a perfect fcc layer**: a first-order motion that keeps all contact lengths is a rigid motion. -/
theorem layer_rigid {X Y Z : ℤ → ℤ → ℤ → ℝ} (h : BarIn X Y Z) :
    ∃ p q r b1 b2 b3 : ℝ, ∀ a b c : ℤ, Even (a+b+c) →
      X a b c = b1 - r*b + q*c ∧ Y a b c = b2 + r*a - p*c ∧ Z a b c = b3 - q*a + p*b := by
  set r := (Y 2 0 0 - Y 0 0 0)/2 with hr
  set q := -(Z 2 0 0 - Z 0 0 0)/2 with hq
  set p := (Z 1 1 0 - Z 1 (-1) 0)/2 with hp
  refine ⟨p, q, r, X 0 0 0, Y 0 0 0, Z 0 0 0, ?_⟩
  have h' : BarIn (fun a b c => X a b c - (X 0 0 0 - r*b + q*c)) (fun a b c => Y a b c - (Y 0 0 0 + r*a - p*c))
      (fun a b c => Z a b c - (Z 0 0 0 - q*a + p*b)) := by
    intro a b c a' b' c' h0 h1 h2
    have := h a b c a' b' c' h0 h1 h2
    linear_combination this
  have e : ∀ a b c a' b' c' : ℤ, Even (a+b+c) → Even (a'+b'+c') → (a'-a)^2+(b'-b)^2+(c'-c)^2 = 2 → _ := h
  have k1 := h 0 0 0 1 1 0 (by decide) (by decide) (by decide)
  have k2 := h 0 0 0 1 (-1) 0 (by decide) (by decide) (by decide)
  have k3 := h 0 0 0 1 0 1 (by decide) (by decide) (by decide)
  have k4 := h 0 0 0 1 0 (-1) (by decide) (by decide) (by decide)
  have k5 := h 2 0 0 1 1 0 (by decide) (by decide) (by decide)
  have k6 := h 2 0 0 1 (-1) 0 (by decide) (by decide) (by decide)
  have k7 := h 2 0 0 1 0 1 (by decide) (by decide) (by decide)
  have k8 := h 2 0 0 1 0 (-1) (by decide) (by decide) (by decide)
  have k9 := h 1 1 0 1 0 1 (by decide) (by decide) (by decide)
  have k10 := h 1 1 0 1 0 (-1) (by decide) (by decide) (by decide)
  have k11 := h 1 (-1) 0 1 0 1 (by decide) (by decide) (by decide)
  have k12 := h 1 (-1) 0 1 0 (-1) (by decide) (by decide) (by decide)
  norm_num at k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12
  have o : Oct (fun a b c => X a b c - (X 0 0 0 - r*b + q*c) = 0 ∧ Y a b c - (Y 0 0 0 + r*a - p*c) = 0 ∧
      Z a b c - (Z 0 0 0 - q*a + p*b) = 0) 1 0 0 := by
    simp only [Oct]
    norm_num
    rw [hp, hq, hr]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> linarith
  intro a b c hab
  have := good_all (barIn_zero_good h') o a b c hab
  exact ⟨by linarith [this.1], by linarith [this.2.1], by linarith [this.2.2]⟩


/-! ### Stackings in ℝ⁴ -/

/-- The hollow in which the next layer rests: octahedral, or one of the two kinds of tetrahedral hollow. -/
inductive Kind | O | Tp | Tm

/-- first coordinate of the offset -/
noncomputable def t1 : Kind → ℝ | .O => 1 | .Tp => 1/2 | .Tm => -(1/2)
/-- second and third coordinate of the offset -/
noncomputable def t2 : Kind → ℝ | .O => 0 | .Tp => 1/2 | .Tm => -(1/2)
/-- height difference -/
noncomputable def ht : Kind → ℝ | .O => 1 | .Tp => Real.sqrt 5 / 2 | .Tm => Real.sqrt 5 / 2

/-- A stacking: an arbitrary two-sided sequence of kinds, with the resulting layer offsets and heights. -/
structure Stack where
  τ : ℤ → Kind
  s1 : ℤ → ℝ
  s2 : ℤ → ℝ
  s3 : ℤ → ℝ
  z : ℤ → ℝ
  h1 : ∀ n, s1 (n+1) = s1 n + t1 (τ n)
  h2 : ∀ n, s2 (n+1) = s2 n + t2 (τ n)
  h3 : ∀ n, s3 (n+1) = s3 n + t2 (τ n)
  hz : ∀ n, z (n+1) = z n + ht (τ n)

/-- the centre with lattice coordinates `(a,b,c)` in layer `n` -/
def pos (S : Stack) (n a b c : ℤ) : Fin 4 → ℝ := ![a + S.s1 n, b + S.s2 n, c + S.s3 n, S.z n]

/-- all sphere centres; spheres have diameter √2 -/
def centres (S : Stack) : Set (Fin 4 → ℝ) := {p | ∃ n a b c : ℤ, Even (a+b+c) ∧ p = pos S n a b c}

/-- `u` keeps the length of every contact (squared distance 2) to first order. -/
def Bar (S : Stack) (u : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : Prop := ∀ p ∈ centres S, ∀ q ∈ centres S,
  ∑ i, (q i - p i)^2 = 2 → ∑ i, (u q i - u p i) * (q i - p i) = 0

/-- the general antisymmetric matrix -/
def skew (a b c d e f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0]

lemma skew_transpose (a b c d e f : ℝ) : (skew a b c d e f).transpose = - skew a b c d e f := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skew, Matrix.transpose]

lemma skew_mulVec (a b c d e f : ℝ) (p : Fin 4 → ℝ) : (skew a b c d e f).mulVec p =
    ![a*p 1+b*p 2+c*p 3, -a*p 0+d*p 2+e*p 3, -b*p 0-d*p 1+f*p 3, -c*p 0-e*p 1-f*p 2] := by
  ext i; fin_cases i <;> simp [skew, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

lemma bar_sub {S : Stack} {u : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (h : Bar S u) (a b c d e f : ℝ) (k : Fin 4 → ℝ) :
    Bar S (fun p => u p - ((skew a b c d e f).mulVec p + k)) := by
  intro p hp q hq hc
  have := h p hp q hq hc
  simp only [skew_mulVec, Fin.sum_univ_four, Pi.sub_apply, Pi.add_apply] at *
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  linear_combination this

lemma bar_in {S : Stack} {u : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (h : Bar S u) (n : ℤ) :
    BarIn (fun a b c => u (pos S n a b c) 0) (fun a b c => u (pos S n a b c) 1) (fun a b c => u (pos S n a b c) 2) := by
  intro a b c a' b' c' h0 h1 hc
  have hc' : ((a':ℝ)-a)^2+(b'-b)^2+(c'-c)^2 = 2 := by exact_mod_cast hc
  have := h _ ⟨n, a, b, c, h0, rfl⟩ _ ⟨n, a', b', c', h1, rfl⟩ (by
    simp only [Fin.sum_univ_four, pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hc')
  simp only [Fin.sum_univ_four] at this
  have e0 : pos S n a' b' c' 0 - pos S n a b c 0 = a' - a := by simp [pos]
  have e1 : pos S n a' b' c' 1 - pos S n a b c 1 = b' - b := by simp [pos]
  have e2 : pos S n a' b' c' 2 - pos S n a b c 2 = c' - c := by simp [pos]
  have e3 : pos S n a' b' c' 3 - pos S n a b c 3 = 0 := by simp [pos]
  rw [e0, e1, e2, e3] at this
  simp only
  linear_combination this

/-- contacts between consecutive layers -/
lemma bar_up {S : Stack} {u : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (h : Bar S u) (n a b c a' b' c' : ℤ)
    (h0 : Even (a+b+c)) (h1 : Even (a'+b'+c'))
    (hc : ((a':ℝ)-a+t1 (S.τ n))^2+(b'-b+t2 (S.τ n))^2+(c'-c+t2 (S.τ n))^2+(ht (S.τ n))^2 = 2) :
    (u (pos S (n+1) a' b' c') 0 - u (pos S n a b c) 0) * (a'-a+t1 (S.τ n))
    + (u (pos S (n+1) a' b' c') 1 - u (pos S n a b c) 1) * (b'-b+t2 (S.τ n))
    + (u (pos S (n+1) a' b' c') 2 - u (pos S n a b c) 2) * (c'-c+t2 (S.τ n))
    + (u (pos S (n+1) a' b' c') 3 - u (pos S n a b c) 3) * ht (S.τ n) = 0 := by
  have e0 : pos S (n+1) a' b' c' 0 - pos S n a b c 0 = a'-a+t1 (S.τ n) := by simp [pos, S.h1]; ring
  have e1 : pos S (n+1) a' b' c' 1 - pos S n a b c 1 = b'-b+t2 (S.τ n) := by simp [pos, S.h2]; ring
  have e2 : pos S (n+1) a' b' c' 2 - pos S n a b c 2 = c'-c+t2 (S.τ n) := by simp [pos, S.h3]; ring
  have e3 : pos S (n+1) a' b' c' 3 - pos S n a b c 3 = ht (S.τ n) := by simp [pos, S.hz]
  have := h _ ⟨n, a, b, c, h0, rfl⟩ _ ⟨n+1, a', b', c', h1, rfl⟩ (by
    rw [Fin.sum_univ_four, e0, e1, e2, e3]; exact hc)
  rw [Fin.sum_univ_four, e0, e1, e2, e3] at this
  exact this

lemma ht_pos (k : Kind) : 0 < ht k := by cases k <;> simp [ht]
lemma ht_sq_O : ht .O ^ 2 = 1 := by simp [ht]
lemma ht_sq_Tp : ht .Tp ^ 2 = 5/4 := by simp only [ht]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
lemma ht_sq_Tm : ht .Tm ^ 2 = 5/4 := by simp only [ht]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- `u` vanishes on layer `n` -/
def Zero (S : Stack) (u : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (n : ℤ) : Prop := ∀ a b c : ℤ, Even (a+b+c) →
  u (pos S n a b c) 0 = 0 ∧ u (pos S n a b c) 1 = 0 ∧ u (pos S n a b c) 2 = 0 ∧ u (pos S n a b c) 3 = 0

/-- four vectors span ℝ⁴ -/
lemma span_T {x y z w h : ℝ} (hh : 0 < h) (e1 : x*(1/2)+y*(1/2)+z*(1/2)+w*h = 0) (e2 : x*(1/2)-y*(1/2)-z*(1/2)+w*h = 0)
    (e3 : -(x*(1/2))+y*(1/2)-z*(1/2)+w*h = 0) (e4 : -(x*(1/2))-y*(1/2)+z*(1/2)+w*h = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have hw : w*h = 0 := by linarith
  have w0 : w = 0 := by rcases mul_eq_zero.mp hw with h | h; exact h; linarith
  exact ⟨by linarith, by linarith, by linarith, w0⟩

lemma zero_up {S : Stack} {u : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (h : Bar S u) {n : ℤ} (h0 : Zero S u n) :
    Zero S u (n+1) := by
  intro a b c hp
  have key : ∀ i j l : ℤ, Even (i+j+l) →
      (((a:ℝ)-(a-i:ℤ)+t1 (S.τ n))^2+(b-(b-j:ℤ)+t2 (S.τ n))^2+(c-(c-l:ℤ)+t2 (S.τ n))^2+(ht (S.τ n))^2 = 2) →
      u (pos S (n+1) a b c) 0 * (i+t1 (S.τ n)) + u (pos S (n+1) a b c) 1 * (j+t2 (S.τ n))
      + u (pos S (n+1) a b c) 2 * (l+t2 (S.τ n)) + u (pos S (n+1) a b c) 3 * ht (S.τ n) = 0 := by
    intro i j l hij hc
    have ev : Even ((a-i)+(b-j)+(c-l)) := by rw [Int.even_iff] at *; omega
    have z0 := h0 _ _ _ ev
    have := bar_up h n (a-i) (b-j) (c-l) a b c ev hp hc
    rw [z0.1, z0.2.1, z0.2.2.1, z0.2.2.2] at this
    push_cast at this
    linear_combination this
  have hpos := ht_pos (S.τ n)
  cases hk : S.τ n with
  | O =>
    rw [hk] at key
    have k1 := key 0 0 0 (by decide) (by rw [ht_sq_O]; push_cast; simp [t1, t2]; norm_num)
    have k2 := key (-2) 0 0 (by decide) (by rw [ht_sq_O]; push_cast; simp only [t1, t2]; ring)
    have k3 := key (-1) 1 0 (by decide) (by rw [ht_sq_O]; push_cast; simp only [t1, t2]; ring)
    have k5 := key (-1) 0 1 (by decide) (by rw [ht_sq_O]; push_cast; simp only [t1, t2]; ring)
    have k4 := key (-1) (-1) 0 (by decide) (by rw [ht_sq_O]; push_cast; simp only [t1, t2]; ring)
    simp only [t1, t2, ht] at k1 k2 k3 k4 k5
    push_cast at k1 k2 k3 k4 k5
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  | Tp =>
    rw [hk] at key hpos
    have k1 := key 0 0 0 (by decide) (by rw [ht_sq_Tp]; push_cast; simp only [t1, t2]; ring)
    have k2 := key 0 (-1) (-1) (by decide) (by rw [ht_sq_Tp]; push_cast; simp only [t1, t2]; ring)
    have k3 := key (-1) 0 (-1) (by decide) (by rw [ht_sq_Tp]; push_cast; simp only [t1, t2]; ring)
    have k4 := key (-1) (-1) 0 (by decide) (by rw [ht_sq_Tp]; push_cast; simp only [t1, t2]; ring)
    simp only [t1, t2] at k1 k2 k3 k4
    push_cast at k1 k2 k3 k4
    exact span_T hpos (by linarith) (by linarith) (by linarith) (by linarith)
  | Tm =>
    rw [hk] at key hpos
    have k1 := key 0 0 0 (by decide) (by rw [ht_sq_Tm]; push_cast; simp only [t1, t2]; ring)
    have k2 := key 0 1 1 (by decide) (by rw [ht_sq_Tm]; push_cast; simp only [t1, t2]; ring)
    have k3 := key 1 0 1 (by decide) (by rw [ht_sq_Tm]; push_cast; simp only [t1, t2]; ring)
    have k4 := key 1 1 0 (by decide) (by rw [ht_sq_Tm]; push_cast; simp only [t1, t2]; ring)
    simp only [t1, t2] at k1 k2 k3 k4
    push_cast at k1 k2 k3 k4
    have := span_T (x := -u (pos S (n+1) a b c) 0) (y := -u (pos S (n+1) a b c) 1) (z := -u (pos S (n+1) a b c) 2)
      (w := u (pos S (n+1) a b c) 3) hpos (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨by linarith [this.1], by linarith [this.2.1], by linarith [this.2.2.1], this.2.2.2⟩

lemma zero_down {S : Stack} {u : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (h : Bar S u) {n : ℤ} (h0 : Zero S u (n+1)) :
    Zero S u n := by
  intro a b c hp
  have key : ∀ i j l : ℤ, Even (i+j+l) →
      ((((a+i:ℤ):ℝ)-a+t1 (S.τ n))^2+((b+j:ℤ)-b+t2 (S.τ n))^2+((c+l:ℤ)-c+t2 (S.τ n))^2+(ht (S.τ n))^2 = 2) →
      u (pos S n a b c) 0 * (i+t1 (S.τ n)) + u (pos S n a b c) 1 * (j+t2 (S.τ n))
      + u (pos S n a b c) 2 * (l+t2 (S.τ n)) + u (pos S n a b c) 3 * ht (S.τ n) = 0 := by
    intro i j l hij hc
    have ev : Even ((a+i)+(b+j)+(c+l)) := by rw [Int.even_iff] at *; omega
    have z0 := h0 _ _ _ ev
    have := bar_up h n a b c (a+i) (b+j) (c+l) hp ev hc
    rw [z0.1, z0.2.1, z0.2.2.1, z0.2.2.2] at this
    push_cast at this
    linear_combination -this
  have hpos := ht_pos (S.τ n)
  cases hk : S.τ n with
  | O =>
    rw [hk] at key
    have k1 := key 0 0 0 (by decide) (by rw [ht_sq_O]; push_cast; simp only [t1, t2]; ring)
    have k2 := key (-2) 0 0 (by decide) (by rw [ht_sq_O]; push_cast; simp only [t1, t2]; ring)
    have k3 := key (-1) 1 0 (by decide) (by rw [ht_sq_O]; push_cast; simp only [t1, t2]; ring)
    have k5 := key (-1) 0 1 (by decide) (by rw [ht_sq_O]; push_cast; simp only [t1, t2]; ring)
    have k4 := key (-1) (-1) 0 (by decide) (by rw [ht_sq_O]; push_cast; simp only [t1, t2]; ring)
    simp only [t1, t2, ht] at k1 k2 k3 k4 k5
    push_cast at k1 k2 k3 k4 k5
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  | Tp =>
    rw [hk] at key hpos
    have k1 := key 0 0 0 (by decide) (by rw [ht_sq_Tp]; push_cast; simp only [t1, t2]; ring)
    have k2 := key 0 (-1) (-1) (by decide) (by rw [ht_sq_Tp]; push_cast; simp only [t1, t2]; ring)
    have k3 := key (-1) 0 (-1) (by decide) (by rw [ht_sq_Tp]; push_cast; simp only [t1, t2]; ring)
    have k4 := key (-1) (-1) 0 (by decide) (by rw [ht_sq_Tp]; push_cast; simp only [t1, t2]; ring)
    simp only [t1, t2] at k1 k2 k3 k4
    push_cast at k1 k2 k3 k4
    exact span_T hpos (by linarith) (by linarith) (by linarith) (by linarith)
  | Tm =>
    rw [hk] at key hpos
    have k1 := key 0 0 0 (by decide) (by rw [ht_sq_Tm]; push_cast; simp only [t1, t2]; ring)
    have k2 := key 0 1 1 (by decide) (by rw [ht_sq_Tm]; push_cast; simp only [t1, t2]; ring)
    have k3 := key 1 0 1 (by decide) (by rw [ht_sq_Tm]; push_cast; simp only [t1, t2]; ring)
    have k4 := key 1 1 0 (by decide) (by rw [ht_sq_Tm]; push_cast; simp only [t1, t2]; ring)
    simp only [t1, t2] at k1 k2 k3 k4
    push_cast at k1 k2 k3 k4
    have := span_T (x := -u (pos S n a b c) 0) (y := -u (pos S n a b c) 1) (z := -u (pos S n a b c) 2)
      (w := u (pos S n a b c) 3) hpos (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨by linarith [this.1], by linarith [this.2.1], by linarith [this.2.2.1], this.2.2.2⟩

lemma zero_all {S : Stack} {u : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (h : Bar S u) (h0 : Zero S u 0) : ∀ n, Zero S u n := by
  intro n
  induction n using Int.induction_on with
  | zero => exact h0
  | succ i ih => exact zero_up h ih
  | pred i ih => exact zero_down h (by simpa using ih)

/-- a function on `D₃` which is invariant under four generating steps is constant -/
lemma inv_even {φ : ℤ → ℤ → ℤ → ℝ}
    (h1 : ∀ a b c : ℤ, Even (a+b+c) → φ (a+1) (b+1) c = φ a b c)
    (h2 : ∀ a b c : ℤ, Even (a+b+c) → φ (a+1) (b-1) c = φ a b c)
    (h4 : ∀ a b c : ℤ, Even (a+b+c) → φ (a+1) b (c-1) = φ a b c) :
    ∀ a b c : ℤ, Even (a+b+c) → φ a b c = φ 0 0 0 := by
  have cg : ∀ {a b c a' b' c' : ℤ}, a = a' → b = b' → c = c' → φ a b c = φ a' b' c' := by
    intro a b c a' b' c' e1 e2 e3; rw [e1, e2, e3]
  have c1 : ∀ n : ℤ, φ (2*n) 0 0 = φ 0 0 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => exact cg (by ring) rfl rfl
    | succ i ih =>
      rw [← ih, ← h1 (2*i) 0 0 (by rw [Int.even_iff]; omega), ← h2 (2*i+1) (0+1) 0 (by rw [Int.even_iff]; omega)]
      exact cg (by ring) (by ring) rfl
    | pred i ih =>
      rw [← ih]
      have e1 := h1 (2*(-(i:ℤ)-1)) 0 0 (by rw [Int.even_iff]; omega)
      have e2 := h2 (2*(-(i:ℤ)-1)+1) (0+1) 0 (by rw [Int.even_iff]; omega)
      rw [← e1, ← e2]; exact cg (by ring) (by ring) rfl
  have c2 : ∀ b s : ℤ, s % 2 = 0 → φ (s-b) b 0 = φ 0 0 0 := by
    intro b
    induction b using Int.induction_on with
    | zero => intro s hs; rw [← c1 (s/2)]; exact cg (by omega) rfl rfl
    | succ i ih =>
      intro s hs
      rw [← ih s hs, ← h2 (s-((i:ℤ)+1)) (i+1) 0 (by rw [Int.even_iff]; omega)]; exact cg (by ring) (by ring) rfl
    | pred i ih =>
      intro s hs
      rw [← ih s hs, ← h2 (s-(-(i:ℤ))) (-i) 0 (by rw [Int.even_iff]; omega)]; exact cg (by ring) (by ring) rfl
  have c3 : ∀ c b s : ℤ, s % 2 = 0 → φ (s-b-c) b c = φ 0 0 0 := by
    intro c
    induction c using Int.induction_on with
    | zero => intro b s hs; rw [← c2 b s hs]; exact cg (by ring) rfl rfl
    | succ i ih =>
      intro b s hs
      rw [← ih b s hs, ← h4 (s-b-((i:ℤ)+1)) b (i+1) (by rw [Int.even_iff]; omega)]; exact cg (by ring) rfl (by ring)
    | pred i ih =>
      intro b s hs
      rw [← ih b s hs, ← h4 (s-b-(-(i:ℤ))) b (-i) (by rw [Int.even_iff]; omega)]; exact cg (by ring) rfl (by ring)
  intro a b c h
  rw [← c3 c b (a+b+c) (by rw [Int.even_iff] at h; exact h)]; exact cg (by ring) rfl rfl

set_option maxHeartbeats 2000000 in
/-- If the horizontal part of `u` vanishes on layer `0`, then the vertical part is affine there. -/
lemma vertical_affine {S : Stack} {u : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (h : Bar S u)
    (h0 : ∀ a b c : ℤ, Even (a+b+c) → u (pos S 0 a b c) 0 = 0 ∧ u (pos S 0 a b c) 1 = 0 ∧ u (pos S 0 a b c) 2 = 0) :
    ∃ g1 g2 g3 : ℝ, ∀ a b c : ℤ, Even (a+b+c) →
      u (pos S 0 a b c) 3 = u (pos S 0 0 0 0) 3 + g1*a + g2*b + g3*c := by
  obtain ⟨p, q, r, b1, b2, b3, hl⟩ := layer_rigid (bar_in h (0+1))
  -- contact between `(a,b,c)` in layer 1 and `(a-i,b-j,c-l)` in layer 0
  have key : ∀ a b c i j l : ℤ, Even (a+b+c) → Even (i+j+l) →
      ((i+t1 (S.τ 0))^2+(j+t2 (S.τ 0))^2+(l+t2 (S.τ 0))^2+(ht (S.τ 0))^2 = 2) →
      (b1 - r*b + q*c) * (i+t1 (S.τ 0)) + (b2 + r*a - p*c) * (j+t2 (S.τ 0)) + (b3 - q*a + p*b) * (l+t2 (S.τ 0))
      + (u (pos S (0+1) a b c) 3 - u (pos S 0 (a-i) (b-j) (c-l)) 3) * ht (S.τ 0) = 0 := by
    intro a b c i j l e1 e2 hc
    have ev : Even ((a-i)+(b-j)+(c-l)) := by rw [Int.even_iff] at *; omega
    have z0 := h0 _ _ _ ev
    have y0 := hl a b c e1
    have := bar_up h 0 (a-i) (b-j) (c-l) a b c ev e1 (by push_cast; linear_combination hc)
    rw [z0.1, z0.2.1, z0.2.2, y0.1, y0.2.1, y0.2.2] at this
    generalize u (pos S (0+1) a b c) 3 = V at this ⊢
    push_cast at this
    linear_combination this
  have hpos := ht_pos (S.τ 0)
  -- it is enough to know that the layer above does not rotate, and the four step equations
  have fin : (∀ a b c : ℤ, Even (a+b+c) →
        (u (pos S 0 (a+1) (b+1) c) 3 - u (pos S 0 a b c) 3) * ht (S.τ 0) = -(b1+b2) ∧
        (u (pos S 0 (a+1) (b-1) c) 3 - u (pos S 0 a b c) 3) * ht (S.τ 0) = -(b1-b2) ∧
        (u (pos S 0 (a+1) b (c-1)) 3 - u (pos S 0 a b c) 3) * ht (S.τ 0) = -(b1-b3)) →
      ∃ g1 g2 g3 : ℝ, ∀ a b c : ℤ, Even (a+b+c) →
        u (pos S 0 a b c) 3 = u (pos S 0 0 0 0) 3 + g1*a + g2*b + g3*c := by
    intro st
    have inv := inv_even (φ := fun a b c => u (pos S 0 a b c) 3 * ht (S.τ 0) + b1*a + b2*b + b3*c)
      (by intro a b c e; have := (st a b c e).1; push_cast; linear_combination this)
      (by intro a b c e; have := (st a b c e).2.1; push_cast; linear_combination this)
      (by intro a b c e; have := (st a b c e).2.2; push_cast; linear_combination this)
    refine ⟨-b1/ht (S.τ 0), -b2/ht (S.τ 0), -b3/ht (S.τ 0), ?_⟩
    intro a b c e
    have := inv a b c e
    simp only [Int.cast_zero, mul_zero, add_zero] at this
    field_simp
    linarith
  apply fin
  clear fin
  cases hk : S.τ 0 with
  | O =>
    rw [hk] at key
    have C1 : ((0:ℤ)+t1 .O)^2+((0:ℤ)+t2 .O)^2+((0:ℤ)+t2 .O)^2+(ht .O)^2 = 2 := by rw [ht_sq_O]; simp only [t1, t2]; norm_num
    have C2 : (((-2:ℤ):ℝ)+t1 .O)^2+((0:ℤ)+t2 .O)^2+((0:ℤ)+t2 .O)^2+(ht .O)^2 = 2 := by rw [ht_sq_O]; simp only [t1, t2]; norm_num
    have C3 : (((-1:ℤ):ℝ)+t1 .O)^2+((1:ℤ)+t2 .O)^2+((0:ℤ)+t2 .O)^2+(ht .O)^2 = 2 := by rw [ht_sq_O]; simp only [t1, t2]; norm_num
    have C4 : (((-1:ℤ):ℝ)+t1 .O)^2+((-1:ℤ)+t2 .O)^2+((0:ℤ)+t2 .O)^2+(ht .O)^2 = 2 := by rw [ht_sq_O]; simp only [t1, t2]; norm_num
    have C5 : (((-1:ℤ):ℝ)+t1 .O)^2+((0:ℤ)+t2 .O)^2+((1:ℤ)+t2 .O)^2+(ht .O)^2 = 2 := by rw [ht_sq_O]; simp only [t1, t2]; norm_num
    have C6 : (((-1:ℤ):ℝ)+t1 .O)^2+((0:ℤ)+t2 .O)^2+((-1:ℤ)+t2 .O)^2+(ht .O)^2 = 2 := by rw [ht_sq_O]; simp only [t1, t2]; norm_num
    have r0 : r = 0 := by
      have e1 := key 0 0 0 0 0 0 (by decide) (by decide) C1
      have e2 := key 0 0 0 (-1) (-1) 0 (by decide) (by decide) C4
      have e3 := key (-1) 1 0 (-1) 1 0 (by decide) (by decide) C3
      have e4 := key (-1) 1 0 (-2) 0 0 (by decide) (by decide) C2
      norm_num [t1, t2, ht] at e1 e2 e3 e4
      linarith
    have q0 : q = 0 := by
      have e1 := key 0 0 0 0 0 0 (by decide) (by decide) C1
      have e2 := key 0 0 0 (-1) 0 (-1) (by decide) (by decide) C6
      have e3 := key (-1) 0 1 (-1) 0 1 (by decide) (by decide) C5
      have e4 := key (-1) 0 1 (-2) 0 0 (by decide) (by decide) C2
      norm_num [t1, t2, ht] at e1 e2 e3 e4
      linarith
    have p0 : p = 0 := by
      have e1 := key (-1) 1 0 (-1) 1 0 (by decide) (by decide) C3
      have e2 := key (-1) 1 0 (-1) 0 (-1) (by decide) (by decide) C6
      have e3 := key (-1) 0 1 (-1) 0 1 (by decide) (by decide) C5
      have e4 := key (-1) 0 1 (-1) (-1) 0 (by decide) (by decide) C4
      norm_num [t1, t2, ht] at e1 e2 e3 e4
      linarith
    subst r0 q0 p0
    intro a b c e
    have k1 := key a b c 0 0 0 e (by decide) C1
    have k2 := key a b c (-1) (-1) 0 e (by decide) C4
    have k3 := key a b c (-1) 1 0 e (by decide) C3
    have k4 := key a b c (-1) 0 1 e (by decide) C5
    simp only [t1, t2, sub_neg_eq_add, sub_zero] at k1 k2 k3 k4
    push_cast at k1 k2 k3 k4
    exact ⟨by linarith, by linarith, by linarith⟩
  | Tp =>
    rw [hk] at key hpos
    have C1 : ((0:ℤ)+t1 .Tp)^2+((0:ℤ)+t2 .Tp)^2+((0:ℤ)+t2 .Tp)^2+(ht .Tp)^2 = 2 := by rw [ht_sq_Tp]; simp only [t1, t2]; norm_num
    have C2 : ((0:ℤ)+t1 .Tp)^2+((-1:ℤ)+t2 .Tp)^2+((-1:ℤ)+t2 .Tp)^2+(ht .Tp)^2 = 2 := by rw [ht_sq_Tp]; simp only [t1, t2]; norm_num
    have C3 : (((-1:ℤ):ℝ)+t1 .Tp)^2+((0:ℤ)+t2 .Tp)^2+((-1:ℤ)+t2 .Tp)^2+(ht .Tp)^2 = 2 := by rw [ht_sq_Tp]; simp only [t1, t2]; norm_num
    have C4 : (((-1:ℤ):ℝ)+t1 .Tp)^2+((-1:ℤ)+t2 .Tp)^2+((0:ℤ)+t2 .Tp)^2+(ht .Tp)^2 = 2 := by rw [ht_sq_Tp]; simp only [t1, t2]; norm_num
    have hz : p = 0 ∧ q = 0 ∧ r = 0 := by
      have a1 := key 0 0 0 0 0 0 (by decide) (by decide) C1
      have a2 := key 0 0 0 0 (-1) (-1) (by decide) (by decide) C2
      have a3 := key 0 0 0 (-1) 0 (-1) (by decide) (by decide) C3
      have a4 := key 0 0 0 (-1) (-1) 0 (by decide) (by decide) C4
      have c1 := key 0 1 1 0 0 0 (by decide) (by decide) C1
      have c2 := key 0 1 1 0 (-1) (-1) (by decide) (by decide) C2
      have c3 := key 0 1 1 (-1) 0 (-1) (by decide) (by decide) C3
      have c4 := key 0 1 1 (-1) (-1) 0 (by decide) (by decide) C4
      have d1 := key 1 0 1 0 0 0 (by decide) (by decide) C1
      have d2 := key 1 0 1 0 (-1) (-1) (by decide) (by decide) C2
      have d3 := key 1 0 1 (-1) 0 (-1) (by decide) (by decide) C3
      have d4 := key 1 0 1 (-1) (-1) 0 (by decide) (by decide) C4
      have f1 := key 1 1 0 0 0 0 (by decide) (by decide) C1
      have f2 := key 1 1 0 0 (-1) (-1) (by decide) (by decide) C2
      have f3 := key 1 1 0 (-1) 0 (-1) (by decide) (by decide) C3
      have f4 := key 1 1 0 (-1) (-1) 0 (by decide) (by decide) C4
      norm_num [t1, t2] at a1 a2 a3 a4 c1 c2 c3 c4 d1 d2 d3 d4 f1 f2 f3 f4
      refine ⟨by linarith, by linarith, by linarith⟩
    obtain ⟨rfl, rfl, rfl⟩ := hz
    intro a b c e
    have a1 := key a b c 0 0 0 (by rw [Int.even_iff] at *; omega) (by decide) C1
    have a2 := key a b c 0 (-1) (-1) (by rw [Int.even_iff] at *; omega) (by decide) C2
    have a3 := key a b c (-1) 0 (-1) (by rw [Int.even_iff] at *; omega) (by decide) C3
    have a4 := key a b c (-1) (-1) 0 (by rw [Int.even_iff] at *; omega) (by decide) C4
    have c1 := key a (b-1) (c-1) 0 0 0 (by rw [Int.even_iff] at *; omega) (by decide) C1
    have c2 := key a (b-1) (c-1) 0 (-1) (-1) (by rw [Int.even_iff] at *; omega) (by decide) C2
    have c3 := key a (b-1) (c-1) (-1) 0 (-1) (by rw [Int.even_iff] at *; omega) (by decide) C3
    have c4 := key a (b-1) (c-1) (-1) (-1) 0 (by rw [Int.even_iff] at *; omega) (by decide) C4
    simp only [t1, t2, sub_neg_eq_add, sub_zero, sub_add_cancel] at a1 a2 a3 a4 c1 c2 c3 c4
    push_cast at a1 a2 a3 a4 c1 c2 c3 c4
    exact ⟨by linarith, by linarith, by linarith⟩
  | Tm =>
    rw [hk] at key hpos
    have C1 : ((0:ℤ)+t1 .Tm)^2+((0:ℤ)+t2 .Tm)^2+((0:ℤ)+t2 .Tm)^2+(ht .Tm)^2 = 2 := by rw [ht_sq_Tm]; simp only [t1, t2]; norm_num
    have C2 : ((0:ℤ)+t1 .Tm)^2+((1:ℤ)+t2 .Tm)^2+((1:ℤ)+t2 .Tm)^2+(ht .Tm)^2 = 2 := by rw [ht_sq_Tm]; simp only [t1, t2]; norm_num
    have C3 : ((1:ℤ)+t1 .Tm)^2+((0:ℤ)+t2 .Tm)^2+((1:ℤ)+t2 .Tm)^2+(ht .Tm)^2 = 2 := by rw [ht_sq_Tm]; simp only [t1, t2]; norm_num
    have C4 : ((1:ℤ)+t1 .Tm)^2+((1:ℤ)+t2 .Tm)^2+((0:ℤ)+t2 .Tm)^2+(ht .Tm)^2 = 2 := by rw [ht_sq_Tm]; simp only [t1, t2]; norm_num
    have hz : p = 0 ∧ q = 0 ∧ r = 0 := by
      have a1 := key 0 0 0 0 0 0 (by decide) (by decide) C1
      have a2 := key 0 0 0 0 1 1 (by decide) (by decide) C2
      have a3 := key 0 0 0 1 0 1 (by decide) (by decide) C3
      have a4 := key 0 0 0 1 1 0 (by decide) (by decide) C4
      have c1 := key 0 (-1) (-1) 0 0 0 (by decide) (by decide) C1
      have c2 := key 0 (-1) (-1) 0 1 1 (by decide) (by decide) C2
      have c3 := key 0 (-1) (-1) 1 0 1 (by decide) (by decide) C3
      have c4 := key 0 (-1) (-1) 1 1 0 (by decide) (by decide) C4
      have d1 := key (-1) 0 (-1) 0 0 0 (by decide) (by decide) C1
      have d2 := key (-1) 0 (-1) 0 1 1 (by decide) (by decide) C2
      have d3 := key (-1) 0 (-1) 1 0 1 (by decide) (by decide) C3
      have d4 := key (-1) 0 (-1) 1 1 0 (by decide) (by decide) C4
      have f1 := key (-1) (-1) 0 0 0 0 (by decide) (by decide) C1
      have f2 := key (-1) (-1) 0 0 1 1 (by decide) (by decide) C2
      have f3 := key (-1) (-1) 0 1 0 1 (by decide) (by decide) C3
      have f4 := key (-1) (-1) 0 1 1 0 (by decide) (by decide) C4
      norm_num [t1, t2] at a1 a2 a3 a4 c1 c2 c3 c4 d1 d2 d3 d4 f1 f2 f3 f4
      refine ⟨by linarith, by linarith, by linarith⟩
    obtain ⟨rfl, rfl, rfl⟩ := hz
    intro a b c e
    have a1 := key (a+1) (b+1) c 0 0 0 (by rw [Int.even_iff] at *; omega) (by decide) C1
    have a2 := key (a+1) (b+1) c 0 1 1 (by rw [Int.even_iff] at *; omega) (by decide) C2
    have a3 := key (a+1) (b+1) c 1 0 1 (by rw [Int.even_iff] at *; omega) (by decide) C3
    have a4 := key (a+1) (b+1) c 1 1 0 (by rw [Int.even_iff] at *; omega) (by decide) C4
    have c1 := key (a+1) b (c+1) 0 0 0 (by rw [Int.even_iff] at *; omega) (by decide) C1
    have c2 := key (a+1) b (c+1) 0 1 1 (by rw [Int.even_iff] at *; omega) (by decide) C2
    have c3 := key (a+1) b (c+1) 1 0 1 (by rw [Int.even_iff] at *; omega) (by decide) C3
    have c4 := key (a+1) b (c+1) 1 1 0 (by rw [Int.even_iff] at *; omega) (by decide) C4
    simp only [t1, t2, sub_zero, add_sub_cancel_right] at a1 a2 a3 a4 c1 c2 c3 c4
    push_cast at a1 a2 a3 a4 c1 c2 c3 c4
    exact ⟨by linarith, by linarith, by linarith⟩

/-- **Main theorem.** For every sequence of octahedral and tetrahedral interfaces, the stacking of perfect fcc
layers in ℝ⁴ is bar-rigid: a velocity field that keeps every contact length fixed to first order is a rigid motion. -/
theorem stacking_rigid (S : Stack) (u : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (h : Bar S u) :
    ∃ (W : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → ℝ), W.transpose = -W ∧ ∀ p ∈ centres S, u p = W.mulVec p + k := by
  obtain ⟨p, q, r, b1, b2, b3, hl⟩ := layer_rigid (bar_in h 0)
  set k1 : Fin 4 → ℝ := ![b1 + r*S.s2 0 - q*S.s3 0, b2 - r*S.s1 0 + p*S.s3 0, b3 + q*S.s1 0 - p*S.s2 0, 0] with hk1
  have B1 := bar_sub h (-r) q 0 (-p) 0 0 k1
  obtain ⟨g1, g2, g3, hv⟩ := vertical_affine B1 (by
    intro a b c e
    have := hl a b c e
    simp only [skew_mulVec, Pi.sub_apply, Pi.add_apply, hk1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [this.1, this.2.1, this.2.2]
    simp only [pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by ring, by ring, by ring⟩)
  set u1 := fun x => u x - ((skew (-r) q 0 (-p) 0 0).mulVec x + k1) with hu1
  set w0 := u1 (pos S 0 0 0 0) 3 with hw0
  set k2 : Fin 4 → ℝ := ![g1*S.z 0, g2*S.z 0, g3*S.z 0, w0 - (g1*S.s1 0 + g2*S.s2 0 + g3*S.s3 0)] with hk2
  have B2 := bar_sub B1 0 0 (-g1) 0 (-g2) (-g3) k2
  have Z0 : Zero S (fun x => u1 x - ((skew 0 0 (-g1) 0 (-g2) (-g3)).mulVec x + k2)) 0 := by
    intro a b c e
    have H := hl a b c e
    have V : u1 (pos S 0 a b c) 3 = w0 + g1*a + g2*b + g3*c := hv a b c e
    simp only [skew_mulVec, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [hu1, skew_mulVec, Pi.sub_apply, Pi.add_apply, hk1, hk2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [H.1]; simp only [pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [hu1, skew_mulVec, Pi.sub_apply, Pi.add_apply, hk1, hk2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [H.2.1]; simp only [pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [hu1, skew_mulVec, Pi.sub_apply, Pi.add_apply, hk1, hk2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [H.2.2]; simp only [pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · rw [V]; simp only [hk2, pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have ZA := zero_all B2 Z0
  refine ⟨skew (-r) q (-g1) (-p) (-g2) (-g3), k1 + k2, skew_transpose _ _ _ _ _ _, ?_⟩
  rintro x ⟨n, a, b, c, e, rfl⟩
  have Z := ZA n a b c e
  simp only [hu1, skew_mulVec, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at Z
  rw [skew_mulVec]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.add_apply, Matrix.cons_val_zero]; linarith [Z.1]
  · simp only [Fin.mk_one, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [Z.2.1]
  · simp only [Fin.reduceFinMk, Pi.add_apply, Matrix.cons_val]; linarith [Z.2.2.1]
  · simp only [Fin.reduceFinMk, Pi.add_apply, Matrix.cons_val]; linarith [Z.2.2.2]

/-! ### Every sequence of kinds occurs, spheres do not overlap, and there is no room for another sphere -/

lemma exists_sum (f : ℤ → ℝ) : ∃ g : ℤ → ℝ, ∀ n, g (n+1) = g n + f n := by
  refine ⟨fun n => match n with
    | Int.ofNat k => ∑ i ∈ Finset.range k, f i
    | Int.negSucc k => -∑ i ∈ Finset.range (k+1), f (-(i:ℤ)-1), ?_⟩
  intro n
  match n with
  | Int.ofNat k => exact Finset.sum_range_succ (fun i : ℕ => f i) k
  | Int.negSucc 0 => simp [show Int.negSucc 0 + 1 = Int.ofNat 0 from rfl]
  | Int.negSucc (k+1) =>
    rw [show Int.negSucc (k+1) + 1 = Int.negSucc k from rfl]
    simp only
    rw [Finset.sum_range_succ _ (k+1)]
    have : (-((k+1:ℕ):ℤ) - 1) = Int.negSucc (k+1) := by rw [Int.negSucc_eq]; push_cast; ring
    rw [this]; ring

/-- every two-sided sequence of kinds gives a stacking -/
theorem exists_stack (τ : ℤ → Kind) : ∃ S : Stack, S.τ = τ := by
  obtain ⟨s1, h1⟩ := exists_sum (fun n => t1 (τ n))
  obtain ⟨s2, h2⟩ := exists_sum (fun n => t2 (τ n))
  obtain ⟨z, hz⟩ := exists_sum (fun n => ht (τ n))
  exact ⟨⟨τ, s1, s2, s2, z, h1, h2, h2, hz⟩, rfl⟩

lemma ht_ge_one (k : Kind) : 1 ≤ ht k := by
  have : (2:ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  cases k <;> simp only [ht] <;> linarith

lemma z_mono (S : Stack) (n : ℤ) (k : ℕ) : S.z n + k ≤ S.z (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := S.hz (n+k); have h1 := ht_ge_one (S.τ (n+k))
    push_cast; rw [show n + ((k:ℤ)+1) = n + k + 1 by ring, this]; linarith

lemma int_sq_ge {a : ℤ} (h : a ≠ 0) : (1:ℝ) ≤ (a:ℝ)^2 := by
  have : 1 ≤ a^2 := by have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; omega
  exact_mod_cast this

lemma half_sq (a : ℤ) : (1/4:ℝ) ≤ ((a:ℝ)+1/2)^2 := by
  have : 0 ≤ a*(a+1) := by rcases le_or_gt 0 a with h | h <;> nlinarith
  have : (0:ℝ) ≤ a*(a+1) := by exact_mod_cast this
  nlinarith

lemma half_sq' (a : ℤ) : (1/4:ℝ) ≤ ((a:ℝ)+-(1/2))^2 := by
  have := half_sq (-a); push_cast at this; nlinarith

/-- distance between consecutive layers -/
lemma next_layer (k : Kind) (a b c : ℤ) (h : Even (a+b+c)) :
    2 ≤ ((a:ℝ)+t1 k)^2+(b+t2 k)^2+(c+t2 k)^2+(ht k)^2 := by
  cases k with
  | O =>
    rw [ht_sq_O]; simp only [t1, t2, add_zero]
    have : a + 1 ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
      by_contra hh; push_neg at hh; rw [Int.even_iff] at h; omega
    rcases this with h | h | h
    · have := int_sq_ge h; push_cast at this; nlinarith [sq_nonneg (b:ℝ), sq_nonneg (c:ℝ)]
    · have := int_sq_ge h; nlinarith [sq_nonneg ((a:ℝ)+1), sq_nonneg (c:ℝ)]
    · have := int_sq_ge h; nlinarith [sq_nonneg ((a:ℝ)+1), sq_nonneg (b:ℝ)]
  | Tp => rw [ht_sq_Tp]; simp only [t1, t2]; linarith [half_sq a, half_sq b, half_sq c]
  | Tm => rw [ht_sq_Tm]; simp only [t1, t2]; linarith [half_sq' a, half_sq' b, half_sq' c]

set_option maxHeartbeats 4000000 in
lemma sep_aux (S : Stack) (n : ℤ) (k : ℕ) (a b c a' b' c' : ℤ) (h : Even (a+b+c)) (h' : Even (a'+b'+c'))
    (hne : ¬ (k = 0 ∧ a = a' ∧ b = b' ∧ c = c')) :
    2 ≤ ∑ i, (pos S (n+k) a' b' c' i - pos S n a b c i)^2 := by
  rw [Fin.sum_univ_four]
  match k with
  | 0 =>
    simp only [pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_zero, add_zero]
    have : 2 ≤ (a'-a)^2+(b'-b)^2+(c'-c)^2 := by
      have hpos : 0 < (a'-a)^2+(b'-b)^2+(c'-c)^2 := by
        by_contra hh
        have x1 := sq_nonneg (a'-a); have x2 := sq_nonneg (b'-b); have x3 := sq_nonneg (c'-c)
        have y1 : a'-a = 0 := by apply pow_eq_zero_iff (two_ne_zero) |>.mp; omega
        have y2 : b'-b = 0 := by apply pow_eq_zero_iff (two_ne_zero) |>.mp; omega
        have y3 : c'-c = 0 := by apply pow_eq_zero_iff (two_ne_zero) |>.mp; omega
        exact hne ⟨rfl, by omega, by omega, by omega⟩
      have hev : Even ((a'-a)^2+(b'-b)^2+(c'-c)^2) := by
        have sq : ∀ x : ℤ, (x^2 - x) % 2 = 0 := fun x => by
          have := Int.even_mul_pred_self x; rw [Int.even_iff] at this; rwa [show x^2 - x = x*(x-1) by ring]
        have q1 := sq (a'-a); have q2 := sq (b'-b); have q3 := sq (c'-c)
        rw [Int.even_iff] at h h' ⊢; omega
      rw [Int.even_iff] at hev; omega
    have : (2:ℝ) ≤ ((a':ℝ)-a)^2+(b'-b)^2+(c'-c)^2 := by exact_mod_cast this
    exact this.trans (le_of_eq (by ring))
  | 1 =>
    have := next_layer (S.τ n) (a'-a) (b'-b) (c'-c) (by rw [Int.even_iff] at *; omega)
    simp only [pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_one, S.h1, S.h2, S.h3, S.hz]
    push_cast at this
    exact this.trans (le_of_eq (by ring))
  | k+2 =>
    have z1 := z_mono S n (k+2)
    simp only [pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast at z1 ⊢
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have z2 : 2 ≤ S.z (n+(k+2)) - S.z n := by linarith
    have z3 : 4 ≤ (S.z (n+(k+2)) - S.z n)^2 := by nlinarith
    linarith [sq_nonneg ((a':ℝ)+S.s1 (n+(k+2))-(a+S.s1 n)), sq_nonneg ((b':ℝ)+S.s2 (n+(k+2))-(b+S.s2 n)),
      sq_nonneg ((c':ℝ)+S.s3 (n+(k+2))-(c+S.s3 n))]

/-- **Packing.** Distinct centres have distance at least √2. -/
theorem packing (S : Stack) : ∀ p ∈ centres S, ∀ q ∈ centres S, p ≠ q → 2 ≤ ∑ i, (q i - p i)^2 := by
  rintro p ⟨n, a, b, c, h, rfl⟩ q ⟨m, a', b', c', h', rfl⟩ hne
  rcases le_total n m with hnm | hnm
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hnm)
    obtain rfl : m = n + k := by omega
    refine sep_aux S n k a b c a' b' c' h h' ?_
    rintro ⟨rfl, rfl, rfl, rfl⟩; exact hne (by simp)
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hnm)
    obtain rfl : n = m + k := by omega
    have := sep_aux S m k a' b' c' a b c h' h (by rintro ⟨rfl, rfl, rfl, rfl⟩; exact hne (by simp))
    refine this.trans (le_of_eq ?_)
    exact Finset.sum_congr rfl (fun i _ => by ring)

set_option maxHeartbeats 4000000 in
/-- every point of ℝ³ is within distance 1 of a point of `D₃` -/
lemma cover3 (x y w : ℝ) : ∃ a b c : ℤ, Even (a+b+c) ∧ (x-a)^2+(y-b)^2+(w-c)^2 ≤ 1 := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = round x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = round y := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = round w := ⟨_, rfl⟩
  have h1 := abs_le.mp (abs_sub_round x)
  have h2 := abs_le.mp (abs_sub_round y)
  have h3 := abs_le.mp (abs_sub_round w)
  rw [← ha] at h1; rw [← hb] at h2; rw [← hc] at h3
  have q1 : (x-a)^2 ≤ 1/4 := by nlinarith [h1.1, h1.2]
  have q2 : (y-b)^2 ≤ 1/4 := by nlinarith [h2.1, h2.2]
  have q3 : (w-c)^2 ≤ 1/4 := by nlinarith [h3.1, h3.2]
  by_cases hp : Even (a+b+c)
  · exact ⟨a, b, c, hp, by linarith⟩
  rw [Int.even_iff] at hp
  -- move the coordinate with the largest rounding error to the other neighbour
  have flip : ∀ (v : ℝ) (d : ℤ), -(1/2) ≤ v-d → v-d ≤ 1/2 → ∃ e : ℤ, (e = d+1 ∨ e = d-1) ∧ (v-e)^2 = (1-|v-d|)^2 := by
    intro v d l1 l2
    rcases le_total 0 (v-d) with h | h
    · exact ⟨d+1, Or.inl rfl, by rw [abs_of_nonneg h]; push_cast; ring⟩
    · exact ⟨d-1, Or.inr rfl, by rw [abs_of_nonpos h]; push_cast; ring⟩
  have bound : ∀ m s t : ℝ, 0 ≤ m → m ≤ 1/2 → s ≤ m^2 → t ≤ m^2 → (1-m)^2+s+t ≤ 1 := by
    intro m s t m0 m1 hs ht; nlinarith
  have A1 : |x-a| ≤ 1/2 := abs_le.mpr h1
  have A2 : |y-b| ≤ 1/2 := abs_le.mpr h2
  have A3 : |w-c| ≤ 1/2 := abs_le.mpr h3
  have S1 := sq_abs (x-a); have S2 := sq_abs (y-b); have S3 := sq_abs (w-c)
  have N1 := abs_nonneg (x-a); have N2 := abs_nonneg (y-b); have N3 := abs_nonneg (w-c)
  rcases le_total |x-a| |y-b| with g | g <;> rcases le_total |y-b| |w-c| with g' | g' <;> rcases le_total |x-a| |w-c| with g'' | g''
  all_goals first
    | (obtain ⟨e, he, hq⟩ := flip w c h3.1 h3.2
       refine ⟨a, b, e, by rw [Int.even_iff]; omega, ?_⟩
       have := bound |w-c| ((x-a)^2) ((y-b)^2) N3 A3 (by rw [← S1]; exact pow_le_pow_left₀ N1 (by linarith) 2) (by rw [← S2]; exact pow_le_pow_left₀ N2 (by linarith) 2)
       linarith)
    | (obtain ⟨e, he, hq⟩ := flip y b h2.1 h2.2
       refine ⟨a, e, c, by rw [Int.even_iff]; omega, ?_⟩
       have := bound |y-b| ((x-a)^2) ((w-c)^2) N2 A2 (by rw [← S1]; exact pow_le_pow_left₀ N1 (by linarith) 2) (by rw [← S3]; exact pow_le_pow_left₀ N3 (by linarith) 2)
       linarith)
    | (obtain ⟨e, he, hq⟩ := flip x a h1.1 h1.2
       refine ⟨e, b, c, by rw [Int.even_iff]; omega, ?_⟩
       have := bound |x-a| ((y-b)^2) ((w-c)^2) N1 A1 (by rw [← S2]; exact pow_le_pow_left₀ N2 (by linarith) 2) (by rw [← S3]; exact pow_le_pow_left₀ N3 (by linarith) 2)
       linarith)

lemma ht_le (k : Kind) : (ht k)^2 ≤ 5/4 := by
  cases k
  · rw [ht_sq_O]; norm_num
  · rw [ht_sq_Tp]
  · rw [ht_sq_Tm]

/-- **Saturation.** Every point of ℝ⁴ has squared distance at most 21/16 < 2 from some centre, so no further
sphere of diameter √2 fits. -/
theorem saturated (S : Stack) (p : Fin 4 → ℝ) : ∃ q ∈ centres S, ∑ i, (q i - p i)^2 ≤ 21/16 := by
  -- a layer below and a layer above
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℤ, S.z n ≤ p 3 ∧ p 3 < S.z (n+1) := by
    have hb : ∃ b : ℤ, ∀ m : ℤ, S.z m ≤ p 3 → m ≤ b := by
      obtain ⟨k, hk⟩ := exists_nat_gt (p 3 - S.z 0)
      refine ⟨k, fun m hm => ?_⟩
      by_contra hlt; push_neg at hlt
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m - k)
      have z1 := z_mono S 0 k; have z2 := z_mono S (0+k) j
      rw [show (0:ℤ)+k+j = m by omega] at z2
      have : (0:ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hi : ∃ m : ℤ, S.z m ≤ p 3 := by
      obtain ⟨k, hk⟩ := exists_nat_gt (S.z 0 - p 3)
      refine ⟨-k, ?_⟩
      have z1 := z_mono S (-k) k
      rw [show -(k:ℤ)+k = 0 by ring] at z1
      linarith
    obtain ⟨n, h1, h2⟩ := Int.exists_greatest_of_bdd hb hi
    refine ⟨n, h1, ?_⟩
    by_contra hh; push_neg at hh
    have := h2 _ hh; omega
  -- the nearer of the two
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (S.z m - p 3)^2 ≤ 5/16 := by
    have hz := S.hz n; have hh := ht_le (S.τ n); have hp := ht_pos (S.τ n)
    rcases le_total (p 3 - S.z n) (ht (S.τ n)/2) with g | g
    · exact ⟨n, by nlinarith⟩
    · exact ⟨n+1, by rw [hz]; nlinarith⟩
  obtain ⟨a, b, c, he, hc⟩ := cover3 (p 0 - S.s1 m) (p 1 - S.s2 m) (p 2 - S.s3 m)
  refine ⟨pos S m a b c, ⟨m, a, b, c, he, rfl⟩, ?_⟩
  rw [Fin.sum_univ_four]
  simp only [pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith

end Stacking

#print axioms Stacking.stacking_rigid
#print axioms Stacking.packing
#print axioms Stacking.exists_stack
#print axioms Stacking.saturated
