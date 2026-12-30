/-
The Pentagram Rigidity Conjecture (R. E. Schwartz, arXiv:2111.08358, Conjecture 1.1) is false.

We state the conjecture for all coprime (n, k) with n ≥ 7 and 3 ≤ k < n/2 and refute it with an explicit
convex 10-gon over ℚ(√3634), for k = 3.  Its orbit under the 3-diagonal map has only two projective shapes,
both convex, and the 10-gon is not inscribed in a conic, so it is not Poncelet.
-/
import Mathlib

open Matrix

namespace PentagramRigidity

/-! ## Definitions and the conjecture -/

/-- Homogeneous coordinates of a point of the real projective plane (used only for nonzero vectors). -/
abbrev V := Fin 3 → ℝ

/-- Two vectors represent the same projective point. -/
def ProjEq (u v : V) : Prop := ∃ c : ℝ, c ≠ 0 ∧ u = c • v

/-- Twice the signed area of the triangle `p q r` in the plane. -/
def orient (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- A planar polygon is strictly convex: every side line has all the other vertices strictly on one side,
the same side for all sides. -/
def PlanarConvex {n : ℕ} (Q : ZMod n → ℝ × ℝ) : Prop :=
  (∀ i j, j ≠ i → j ≠ i + 1 → 0 < orient (Q i) (Q (i + 1)) (Q j)) ∨
  (∀ i j, j ≠ i → j ≠ i + 1 → orient (Q i) (Q (i + 1)) (Q j) < 0)

/-- A projective polygon is convex if it is projectively equivalent to a planar convex polygon. -/
def ConvexPolygon {n : ℕ} (P : ZMod n → V) : Prop :=
  ∃ (M : GL (Fin 3) ℝ) (Q : ZMod n → ℝ × ℝ), PlanarConvex Q ∧
    ∀ i, ProjEq ((M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ P i) ![(Q i).1, (Q i).2, 1]

/-- The `k`-diagonal map: vertex `i` of the image is the intersection of the lines
`P i P (i+k)` and `P (i+1) P (i+1+k)`. -/
def diagonalMap {n : ℕ} (k : ℕ) (P : ZMod n → V) : ZMod n → V := fun i =>
  crossProduct (crossProduct (P i) (P (i + k))) (crossProduct (P (i + 1)) (P (i + 1 + k)))

/-- A two-sided orbit of the `k`-diagonal map. -/
def IsOrbit {n : ℕ} (k : ℕ) (P : ℤ → ZMod n → V) : Prop :=
  ∀ j i, ProjEq (P (j + 1) i) (diagonalMap k (P j) i)

/-- `P` is inscribed in a nondegenerate conic `C`, and its side lines are tangent to a nondegenerate conic
(given by its dual conic `E`). -/
def Poncelet {n : ℕ} (P : ZMod n → V) : Prop :=
  ∃ C E : Matrix (Fin 3) (Fin 3) ℝ, C.IsSymm ∧ C.det ≠ 0 ∧ E.IsSymm ∧ E.det ≠ 0 ∧
    (∀ i, P i ⬝ᵥ C *ᵥ P i = 0) ∧
    (∀ i, crossProduct (P i) (P (i + 1)) ⬝ᵥ E *ᵥ crossProduct (P i) (P (i + 1)) = 0)

/-- The Pentagram Rigidity Conjecture (the open direction). -/
def Conjecture : Prop :=
  ∀ n k : ℕ, Nat.Coprime n k → 7 ≤ n → 3 ≤ k → 2 * k < n →
    ∀ P : ℤ → ZMod n → V, IsOrbit k P → (∀ j, ConvexPolygon (P j)) → Poncelet (P 0)

/-! ## Projective equality -/

lemma ProjEq.symm {u v : V} (h : ProjEq u v) : ProjEq v u := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero hc, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

lemma ProjEq.trans {u v w : V} (h : ProjEq u v) (h' : ProjEq v w) : ProjEq u w := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨d, hd, rfl⟩ := h'
  exact ⟨c * d, mul_ne_zero hc hd, by rw [smul_smul]⟩

lemma ProjEq.mulVec {u v : V} (h : ProjEq u v) (M : Matrix (Fin 3) (Fin 3) ℝ) : ProjEq (M *ᵥ u) (M *ᵥ v) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc, by rw [Matrix.mulVec_smul]⟩

/-- Generic cross product, computable over any ring. -/
def cr {R : Type*} [CommRing R] (u v : Fin 3 → R) : Fin 3 → R :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Generic determinant of three vectors. -/
def dt {R : Type*} [CommRing R] (u v w : Fin 3 → R) : R :=
  u 0 * (v 1 * w 2 - v 2 * w 1) + u 1 * (v 2 * w 0 - v 0 * w 2) + u 2 * (v 0 * w 1 - v 1 * w 0)

lemma cross_eq_cr (u v : V) : crossProduct u v = cr u v := by
  rw [cross_apply]; rfl

lemma projEq_of_cr {u v : V} (h : cr u v = 0) (hu : u ≠ 0) (hv : v ≠ 0) : ProjEq u v := by
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := congrFun h 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := congrFun h 1
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := congrFun h 2
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hv
  have ht' : v t ≠ 0 := ht
  have key : u = (u t / v t) • v := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff ht']
    fin_cases t <;> fin_cases s <;> simp <;> linarith
  refine ⟨u t / v t, ?_, key⟩
  intro hc
  apply hu
  rw [key, hc, zero_smul]

/-! ## Equivariance under projective maps -/

lemma cr_mulVec (B : Matrix (Fin 3) (Fin 3) ℝ) (x y : V) :
    cr (B *ᵥ x) (B *ᵥ y) = (B.adjugate)ᵀ *ᵥ cr x y := by
  ext s
  fin_cases s <;>
    simp [cr, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.adjugate_fin_three] <;> ring

lemma cr_mulVec_twice (B : Matrix (Fin 3) (Fin 3) ℝ) (a b c d : V) :
    cr (cr (B *ᵥ a) (B *ᵥ b)) (cr (B *ᵥ c) (B *ᵥ d)) = B.det • B *ᵥ cr (cr a b) (cr c d) := by
  rw [cr_mulVec, cr_mulVec, cr_mulVec, Matrix.adjugate_transpose, Matrix.transpose_transpose,
    Matrix.adjugate_adjugate _ (by simp), Matrix.smul_mulVec]
  simp

lemma diagonalMap_equivariant {n : ℕ} (k : ℕ) (B : GL (Fin 3) ℝ) (P : ZMod n → V) (s i : ZMod n) :
    ProjEq (diagonalMap k (fun l => (B : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ P (l + s)) i)
      ((B : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ diagonalMap k P (i + s)) := by
  refine ⟨(B : Matrix (Fin 3) (Fin 3) ℝ).det, ?_, ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).mp B.isUnit |>.ne_zero
  · simp only [diagonalMap, cross_eq_cr]
    rw [cr_mulVec_twice]
    have e1 : i + (k : ZMod n) + s = i + s + k := by ring
    have e2 : i + 1 + s = i + s + 1 := by ring
    have e3 : i + 1 + (k : ZMod n) + s = i + s + 1 + k := by ring
    rw [e1, e2, e3]

/-! ## Arithmetic in ℤ[√3634] -/

abbrev R := ℤ√3634

noncomputable def φ : R →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt 3634, by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3634 by norm_num)
    push_cast; exact this⟩

lemma φ_apply (z : R) : φ z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 3634 := by
  simp [φ, Zsqrtd.lift]

/-- A rational lower bound for `10^12 * φ z`. -/
def lo (z : R) : ℤ := z.re * 1000000000000 + (if 0 ≤ z.im then z.im * 60282667492406 else z.im * 60282667492407)

lemma sqrt_lo : (60.282667492406 : ℝ) < Real.sqrt 3634 := by
  apply Real.lt_sqrt_of_sq_lt; norm_num

lemma sqrt_hi : Real.sqrt 3634 < (60.282667492407 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma pos_of_lo {z : R} (h : 0 < lo z) : 0 < φ z := by
  rw [φ_apply]
  have h' : (0 : ℝ) < (lo z : ℝ) := by exact_mod_cast h
  unfold lo at h'
  have l := sqrt_lo
  have u := sqrt_hi
  split_ifs at h' with c
  · have c' : (0 : ℝ) ≤ (z.im : ℝ) := by exact_mod_cast c
    push_cast at h'
    nlinarith
  · have c' : (z.im : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp c).le
    push_cast at h'
    nlinarith

/-- Transport of vectors from `ℤ[√3634]` to `ℝ`. -/
noncomputable def ι (v : Fin 3 → R) : V := fun t => φ (v t)

lemma ι_cr (u v : Fin 3 → R) : ι (cr u v) = cr (ι u) (ι v) := by
  ext s; fin_cases s <;> simp [ι, cr]

lemma ι_dt (u v w : Fin 3 → R) : φ (dt u v w) = dt (ι u) (ι v) (ι w) := by
  simp [ι, dt]

/-! ## The explicit polygons -/

/-- The counterexample. -/
def P0 : Fin 10 → Fin 3 → R := ![
  ![⟨53728, 292⟩, ⟨40296, 219⟩, ⟨31723, 76⟩],
  ![⟨37490, 368⟩, ⟨40296, 219⟩, ⟨47961, 0⟩],
  ![⟨18745, 184⟩, ⟨40296, 219⟩, ⟨95922, 0⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩],
  ![⟨18745, -184⟩, ⟨-40296, 219⟩, ⟨95922, 0⟩],
  ![⟨37490, -368⟩, ⟨-40296, 219⟩, ⟨47961, 0⟩],
  ![⟨53728, -292⟩, ⟨-40296, 219⟩, ⟨31723, -76⟩],
  ![⟨101689, -292⟩, ⟨-40296, 219⟩, ⟨12978, 108⟩],
  ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
  ![⟨101689, 292⟩, ⟨40296, 219⟩, ⟨12978, -108⟩]]

/-- Its image under the 3-diagonal map, rescaled. -/
def P1 : Fin 10 → Fin 3 → R := ![
  ![⟨420808, 2944⟩, ⟨315606, 2208⟩, ⟨740368, -461⟩],
  ![⟨23, 0⟩, ⟨0, 0⟩, ⟨73, 0⟩],
  ![⟨420808, -2944⟩, ⟨-315606, 2208⟩, ⟨740368, 461⟩],
  ![⟨4398926272, -46736644⟩, ⟨-3299194704, 35052483⟩, ⟨4229615475, -21179880⟩],
  ![⟨5152664194, -45087088⟩, ⟨-3299194704, 35052483⟩, ⟨3475877553, -22829436⟩],
  ![⟨798512, -1826⟩, ⟨-315606, 2208⟩, ⟨362664, -657⟩],
  ![⟨73, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩],
  ![⟨798512, 1826⟩, ⟨315606, 2208⟩, ⟨362664, 657⟩],
  ![⟨5152664194, 45087088⟩, ⟨3299194704, 35052483⟩, ⟨3475877553, 22829436⟩],
  ![⟨4398926272, 46736644⟩, ⟨3299194704, 35052483⟩, ⟨4229615475, 21179880⟩]]

/-- The projective map with `T₃² P = A P` up to a shift of labels. -/
def AZ : Fin 3 → Fin 3 → R := ![
  ![⟨4576908, 0⟩, ⟨0, -58618⟩, ⟨6974520, 0⟩],
  ![⟨0, 28566⟩, ⟨-6427350, 0⟩, ⟨0, 28566⟩],
  ![⟨6222282, 0⟩, ⟨0, -29417⟩, ⟨3824670, 0⟩]]

def mvZ (A : Fin 3 → Fin 3 → R) (v : Fin 3 → R) : Fin 3 → R :=
  fun s => A s 0 * v 0 + A s 1 * v 1 + A s 2 * v 2

/-- The 3-diagonal map over `ℤ[√3634]`. -/
def TZ (P : Fin 10 → Fin 3 → R) (i : Fin 10) : Fin 3 → R :=
  cr (cr (P i) (P (i + 3))) (cr (P (i + 1)) (P (i + 1 + 3)))

/-! ### Finite checks, by kernel computation -/

lemma check_step0 : ∀ i s, cr (P1 i) (TZ P0 i) s = 0 := by decide +kernel
lemma check_step1 : ∀ i s, cr (mvZ AZ (P0 (i + 9))) (TZ P1 i) s = 0 := by decide +kernel
lemma check_ne0 : ∀ i, ∃ s, 0 < lo (TZ P0 i s * TZ P0 i s) := by decide +kernel
lemma check_ne1 : ∀ i, ∃ s, 0 < lo (TZ P1 i s * TZ P1 i s) := by decide +kernel
lemma check_ne2 : ∀ i, ∃ s, 0 < lo (mvZ AZ (P0 i) s * mvZ AZ (P0 i) s) := by decide +kernel
lemma check_w0 : ∀ i, 0 < lo (P0 i 0 + P0 i 2) := by decide +kernel
lemma check_w1 : ∀ i, 0 < lo (P1 i 0 + P1 i 2) := by decide +kernel
lemma check_convex0 : ∀ i j : Fin 10, j ≠ i → j ≠ i + 1 → 0 < lo (dt (P0 i) (P0 (i + 1)) (P0 j)) := by
  decide +kernel
lemma check_convex1 : ∀ i j : Fin 10, j ≠ i → j ≠ i + 1 → 0 < lo (dt (P1 i) (P1 (i + 1)) (P1 j)) := by
  decide +kernel
lemma check_det : 0 < lo (dt (AZ 0) (AZ 1) (AZ 2) * dt (AZ 0) (AZ 1) (AZ 2)) := by decide +kernel

/-! ## Passing to the reals -/

noncomputable def p0 : ZMod 10 → V := fun i => ι (P0 i)
noncomputable def p1 : ZMod 10 → V := fun i => ι (P1 i)

noncomputable def AR : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun s t => φ (AZ s t)

lemma ne_zero_of_sq {v : Fin 3 → R} (h : ∃ s, 0 < lo (v s * v s)) : ι v ≠ 0 := by
  obtain ⟨s, hs⟩ := h
  intro h0
  have h1 : φ (v s) = 0 := congrFun h0 s
  have h2 := pos_of_lo hs
  rw [map_mul, h1, mul_zero] at h2
  exact lt_irrefl _ h2

lemma ne_zero_of_w {v : Fin 3 → R} (h : 0 < lo (v 0 + v 2)) : ι v ≠ 0 := by
  intro h0
  have h1 : φ (v 0) = 0 := congrFun h0 0
  have h2 : φ (v 2) = 0 := congrFun h0 2
  have h3 := pos_of_lo h
  rw [map_add, h1, h2, add_zero] at h3
  exact lt_irrefl _ h3

lemma AR_det : AR.det ≠ 0 := by
  have h := pos_of_lo check_det
  rw [map_mul] at h
  have e : AR.det = φ (dt (AZ 0) (AZ 1) (AZ 2)) := by
    simp only [Matrix.det_fin_three, AR, Matrix.of_apply, dt, map_add, map_sub, map_mul]; ring
  rw [e]
  intro h0
  rw [h0, mul_zero] at h
  exact lt_irrefl _ h

noncomputable def A : GL (Fin 3) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero AR AR_det

lemma A_coe : (A : Matrix (Fin 3) (Fin 3) ℝ) = AR := rfl

lemma ι_mvZ (v : Fin 3 → R) : ι (mvZ AZ v) = AR *ᵥ ι v := by
  ext s
  simp [ι, mvZ, AR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma ι_TZ (P : Fin 10 → Fin 3 → R) (i : ZMod 10) :
    ι (TZ P i) = diagonalMap (n := 10) 3 (fun l => ι (P l)) i := by
  simp only [diagonalMap, cross_eq_cr, TZ, ι_cr]
  rfl

lemma step0 (i : ZMod 10) : ProjEq (p1 i) (diagonalMap 3 p0 i) := by
  have h : diagonalMap 3 p0 i = ι (TZ P0 i) := (ι_TZ P0 i).symm
  rw [h]
  refine projEq_of_cr ?_ (ne_zero_of_w (check_w1 i)) (ne_zero_of_sq (check_ne0 i))
  change cr (ι (P1 i)) (ι (TZ P0 i)) = 0
  rw [← ι_cr]
  ext s
  simp [ι, check_step0 i s]

lemma sub_one_label : ∀ i : Fin 10, ((show ZMod 10 from i) - 1 : ZMod 10) = (i + 9 : Fin 10) := by
  intro i; fin_cases i <;> rfl

lemma step1 (i : ZMod 10) : ProjEq (AR *ᵥ p0 (i - 1)) (diagonalMap 3 p1 i) := by
  have h : diagonalMap 3 p1 i = ι (TZ P1 i) := (ι_TZ P1 i).symm
  let l : Fin 10 := i
  have hi : (i - 1 : ZMod 10) = (l + 9 : Fin 10) := by
    exact sub_one_label i
  rw [h, hi]
  have e : AR *ᵥ p0 (l + 9 : Fin 10) = ι (mvZ AZ (P0 (l + 9))) := (ι_mvZ _).symm
  rw [e]
  refine projEq_of_cr ?_ (ne_zero_of_sq (check_ne2 _)) (ne_zero_of_sq (check_ne1 i))
  rw [← ι_cr]
  ext s
  have := check_step1 i s
  simp only [ι, Pi.zero_apply]
  exact (congrArg φ this).trans (map_zero φ)

/-! ## The two-sided orbit -/

/-- The whole orbit: `P (2m) = Aᵐ p0` and `P (2m+1) = Aᵐ p1`, with labels shifted by `m`. -/
noncomputable def orbit (j : ℤ) : ZMod 10 → V := fun i =>
  ((A ^ (j / 2) : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
    (if j % 2 = 0 then p0 else p1) (i + ((-(j / 2) : ℤ) : ZMod 10))

lemma orbit_isOrbit : IsOrbit 3 orbit := by
  intro j i
  rcases Int.emod_two_eq_zero_or_one j with hj | hj
  · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
    have a1 : (2 * m + 1) / 2 = m := by omega
    have a2 : (2 * m + 1) % 2 = 1 := by omega
    have a3 : (2 * m) / 2 = m := by omega
    have a4 : (2 * m) % 2 = 0 := by omega
    have L : orbit (2 * m + 1) i = ((A ^ m : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        p1 (i + ((-m : ℤ) : ZMod 10)) := by
      simp only [orbit, a1, a2]; rfl
    have Rr : orbit (2 * m) = fun l => ((A ^ m : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        p0 (l + ((-m : ℤ) : ZMod 10)) := by
      funext l; simp only [orbit, a3, a4]; rfl
    rw [L, Rr]
    exact ((step0 _).mulVec _).trans (diagonalMap_equivariant 3 (A ^ m) p0 _ i).symm
  · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
    have a1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have a2 : (2 * m + 1 + 1) % 2 = 0 := by omega
    have a3 : (2 * m + 1) / 2 = m := by omega
    have a4 : (2 * m + 1) % 2 = 1 := by omega
    have L : orbit (2 * m + 1 + 1) i = ((A ^ m : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (AR *ᵥ p0 (i + ((-m : ℤ) : ZMod 10) - 1)) := by
      have e : (i + ((-(m + 1) : ℤ) : ZMod 10)) = i + ((-m : ℤ) : ZMod 10) - 1 := by
        push_cast; ring
      simp only [orbit, a1, a2, if_true]
      rw [e, _root_.zpow_add_one, Matrix.GeneralLinearGroup.coe_mul, A_coe, ← Matrix.mulVec_mulVec]
    have Rr : orbit (2 * m + 1) = fun l => ((A ^ m : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        p1 (l + ((-m : ℤ) : ZMod 10)) := by
      funext l; simp only [orbit, a3, a4]; rfl
    rw [L, Rr]
    exact ((step1 _).mulVec _).trans (diagonalMap_equivariant 3 (A ^ m) p1 _ i).symm

/-! ## Convexity -/

noncomputable def chart : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, -1; 0, 2, 0; 1, 0, 1]

lemma chart_det : chart.det ≠ 0 := by
  simp [chart, Matrix.det_fin_three]

noncomputable def toPlane (v : V) : ℝ × ℝ := ((v 0 - v 2) / (v 0 + v 2), 2 * v 1 / (v 0 + v 2))

lemma orient_toPlane (p q r : V) (hp : p 0 + p 2 ≠ 0) (hq : q 0 + q 2 ≠ 0) (hr : r 0 + r 2 ≠ 0) :
    orient (toPlane p) (toPlane q) (toPlane r) =
      4 * dt p q r / ((p 0 + p 2) * (q 0 + q 2) * (r 0 + r 2)) := by
  simp only [orient, toPlane, dt]
  field_simp
  ring

lemma convex_of_checks (P : ZMod 10 → V) (hw : ∀ i, 0 < P i 0 + P i 2)
    (hd : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < dt (P i) (P (i + 1)) (P j)) : ConvexPolygon P := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero chart chart_det, fun i => toPlane (P i), Or.inl ?_, ?_⟩
  · intro i j h1 h2
    rw [orient_toPlane _ _ _ (hw _).ne' (hw _).ne' (hw _).ne']
    have := hd i j h1 h2
    have a := hw i; have b := hw (i + 1); have c := hw j
    positivity
  · intro i
    refine ⟨P i 0 + P i 2, (hw i).ne', ?_⟩
    have h := (hw i).ne'
    change chart *ᵥ P i = _
    ext s
    fin_cases s
    · simp [chart, toPlane, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; field_simp; ring
    · simp [chart, toPlane, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; field_simp
    · simp [chart, toPlane, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma convex_p0 : ConvexPolygon p0 := by
  refine convex_of_checks _ (fun i => ?_) (fun i j h1 h2 => ?_)
  · have := pos_of_lo (check_w0 i); rwa [map_add] at this
  · have := pos_of_lo (check_convex0 i j h1 h2); rwa [ι_dt] at this

lemma convex_p1 : ConvexPolygon p1 := by
  refine convex_of_checks _ (fun i => ?_) (fun i j h1 h2 => ?_)
  · have := pos_of_lo (check_w1 i); rwa [map_add] at this
  · have := pos_of_lo (check_convex1 i j h1 h2); rwa [ι_dt] at this

/-- Convexity does not change under a projective map and a cyclic shift of labels. -/
lemma ConvexPolygon.transport {n : ℕ} {P : ZMod n → V} (h : ConvexPolygon P) (B : GL (Fin 3) ℝ) (s : ZMod n) :
    ConvexPolygon (fun i => (B : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ P (i + s)) := by
  obtain ⟨M, Q, hQ, hM⟩ := h
  refine ⟨M * B⁻¹, fun i => Q (i + s), ?_, ?_⟩
  · have e : ∀ i : ZMod n, i + 1 + s = i + s + 1 := fun i => by ring
    rcases hQ with hQ | hQ
    · refine Or.inl fun i j h1 h2 => ?_
      simp only [e]
      exact hQ _ _ (fun h => h1 (add_right_cancel h)) (fun h => h2 (add_right_cancel (h.trans (e i).symm)))
    · refine Or.inr fun i j h1 h2 => ?_
      simp only [e]
      exact hQ _ _ (fun h => h1 (add_right_cancel h)) (fun h => h2 (add_right_cancel (h.trans (e i).symm)))
  · intro i
    have : ((M * B⁻¹ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        ((B : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ P (i + s)) = (M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ P (i + s) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel_right]
    rw [this]
    exact hM (i + s)

lemma orbit_convex (j : ℤ) : ConvexPolygon (orbit j) := by
  unfold orbit
  split_ifs
  · exact convex_p0.transport _ _
  · exact convex_p1.transport _ _

/-! ## The polygon is not Poncelet -/

lemma p0_not_inscribed (C : Matrix (Fin 3) (Fin 3) ℝ) (hs : C.IsSymm) (h : ∀ i, p0 i ⬝ᵥ C *ᵥ p0 i = 0) :
    C = 0 := by
  have s01 : C 1 0 = C 0 1 := hs.apply 0 1
  have s02 : C 2 0 = C 0 2 := hs.apply 0 2
  have s12 : C 2 1 = C 1 2 := hs.apply 1 2
  have w2 : Real.sqrt 3634 * Real.sqrt 3634 = 3634 := Real.mul_self_sqrt (by norm_num)
  have wl := sqrt_lo
  have wu := sqrt_hi
  set w := Real.sqrt 3634 with hw
  have ex : ∀ i : ZMod 10, C 0 0 * (p0 i 0) ^ 2 + C 1 1 * (p0 i 1) ^ 2 + C 2 2 * (p0 i 2) ^ 2 +
      2 * C 0 1 * (p0 i 0 * p0 i 1) + 2 * C 0 2 * (p0 i 0 * p0 i 2) + 2 * C 1 2 * (p0 i 1 * p0 i 2) = 0 := by
    intro i
    have := h i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, s01, s02, s12] at this
    linarith
  have h30 : p0 (3 : Fin 10) 0 = ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * w := φ_apply ⟨0, 0⟩
  have h31 : p0 (3 : Fin 10) 1 = ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * w := φ_apply ⟨0, 0⟩
  have h32 : p0 (3 : Fin 10) 2 = ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * w := φ_apply ⟨1, 0⟩
  have e3 := ex (3 : Fin 10)
  rw [h30, h31, h32] at e3
  push_cast at e3
  have c22 : C 2 2 = 0 := by linear_combination e3
  have h80 : p0 (8 : Fin 10) 0 = ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * w := φ_apply ⟨1, 0⟩
  have h81 : p0 (8 : Fin 10) 1 = ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * w := φ_apply ⟨0, 0⟩
  have h82 : p0 (8 : Fin 10) 2 = ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * w := φ_apply ⟨0, 0⟩
  have e8 := ex (8 : Fin 10)
  rw [h80, h81, h82] at e8
  push_cast at e8
  have c00 : C 0 0 = 0 := by linear_combination e8
  have h00 : p0 (0 : Fin 10) 0 = ((53728 : ℤ) : ℝ) + ((292 : ℤ) : ℝ) * w := φ_apply ⟨53728, 292⟩
  have h01 : p0 (0 : Fin 10) 1 = ((40296 : ℤ) : ℝ) + ((219 : ℤ) : ℝ) * w := φ_apply ⟨40296, 219⟩
  have h02 : p0 (0 : Fin 10) 2 = ((31723 : ℤ) : ℝ) + ((76 : ℤ) : ℝ) * w := φ_apply ⟨31723, 76⟩
  have e0 := ex (0 : Fin 10)
  rw [h00, h01, h02] at e0
  push_cast at e0
  rw [c00, c22] at e0
  have h10 : p0 (1 : Fin 10) 0 = ((37490 : ℤ) : ℝ) + ((368 : ℤ) : ℝ) * w := φ_apply ⟨37490, 368⟩
  have h11 : p0 (1 : Fin 10) 1 = ((40296 : ℤ) : ℝ) + ((219 : ℤ) : ℝ) * w := φ_apply ⟨40296, 219⟩
  have h12 : p0 (1 : Fin 10) 2 = ((47961 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * w := φ_apply ⟨47961, 0⟩
  have e1 := ex (1 : Fin 10)
  rw [h10, h11, h12] at e1
  push_cast at e1
  rw [c00, c22] at e1
  have h20 : p0 (2 : Fin 10) 0 = ((18745 : ℤ) : ℝ) + ((184 : ℤ) : ℝ) * w := φ_apply ⟨18745, 184⟩
  have h21 : p0 (2 : Fin 10) 1 = ((40296 : ℤ) : ℝ) + ((219 : ℤ) : ℝ) * w := φ_apply ⟨40296, 219⟩
  have h22 : p0 (2 : Fin 10) 2 = ((95922 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * w := φ_apply ⟨95922, 0⟩
  have e2 := ex (2 : Fin 10)
  rw [h20, h21, h22] at e2
  push_cast at e2
  rw [c00, c22] at e2
  have h40 : p0 (4 : Fin 10) 0 = ((18745 : ℤ) : ℝ) + ((-184 : ℤ) : ℝ) * w := φ_apply ⟨18745, -184⟩
  have h41 : p0 (4 : Fin 10) 1 = ((-40296 : ℤ) : ℝ) + ((219 : ℤ) : ℝ) * w := φ_apply ⟨-40296, 219⟩
  have h42 : p0 (4 : Fin 10) 2 = ((95922 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * w := φ_apply ⟨95922, 0⟩
  have e4 := ex (4 : Fin 10)
  rw [h40, h41, h42] at e4
  push_cast at e4
  rw [c00, c22] at e4
  have z0 : C 0 1 = 0 := by
    linear_combination (0) * e0 + (10412/14230243805085 - 5231*w/654591215033910) * e1 + (w/200027873196 - 815/1600222985568) * e2 + (-w/1992667321260 - 2129/15941338570080) * e4 - (-18296*C 0 1*w/21659427405 - 766543*C 0 1/4331885481 - 2287*C 1 1*w/13648406310 - 512*C 1 1/12900195 - 5216*C 0 2/59340897 + 73*C 1 2/3462305) * w2
  have z1 : C 1 1 = 0 := by
    linear_combination (14737*w/229876235361135 - 49/253028327310) * e0 + (163241/54198667709802 - 6653015*w/49239489614355117) * e1 + (1485187*w/27685457873311968 - 3115/1904613227388) * e2 + (176004133*w/20133480197869647840 + 421849/1385077063694940) * e4 - (-162280817*C 0 1*w/16292597979735 - 23899766624*C 0 1/16292597979735 - 16*C 1 1*w/38700585 - 3997710511*C 1 1/10266568589970 + 8960096*C 0 2*w/3148989525495 - 555269427826*C 0 2/374729753533905 + 2240024*C 1 2*w/1049663175165 + 5755284944*C 1 2/5430865993245) * w2
  have z2 : C 0 2 = 0 := by
    linear_combination (49/506056654620 - 14737*w/459752470722270) * e0 + (3513331*w/54710544015950130 - 1902191/1385077063694940) * e1 + (16/17635307661 - 815*w/32043354020037) * e2 + (19751/692538531847470 - 1776613*w/629171256183426495) * e4 - (110641988*C 0 1*w/24981983568927 + 3590631784*C 0 1/5430865993245 + 1352*C 1 1*w/7219809135 + 1258496*C 1 1/8266158285 - 4480048*C 0 2*w/3148989525495 + 231337958788*C 0 2/374729753533905 - 1120012*C 1 2*w/1049663175165 - 59547590768*C 1 2/124909917844635) * w2
  have z3 : C 1 2 = 0 := by
    linear_combination (0) * e0 + (5231*w/4155231191084820 - 5206/45165556424835) * e1 + (815/5078968606368 - w/634871075796) * e2 + (-32*w/45165556424835 - 1967711/33241849528678560) * e4 - (9148*C 0 1*w/68745139155 + 372781*C 0 1/82494166986 - 2129*C 1 1*w/43318854810 + 5888*C 1 1/941714235 + 2608*C 0 2/188342847 - 13747*C 1 2/197802990) * w2
  ext s r
  fin_cases s <;> fin_cases r <;> simp [c00, c22, z0, z1, z2, z3, s01, s02, s12]

theorem p0_not_poncelet : ¬ Poncelet p0 := by
  rintro ⟨C, E, hC, hdet, -, -, h, -⟩
  apply hdet
  rw [p0_not_inscribed C hC h]
  simp

/-! ## Main theorem -/

theorem orbit_zero : orbit 0 = p0 := by
  funext i
  simp [orbit]

/-- There is a convex, non-Poncelet 10-gon whose two-sided orbit under the 3-diagonal map is convex forever. -/
theorem counterexample : ∃ P : ℤ → ZMod 10 → V, IsOrbit 3 P ∧ (∀ j, ConvexPolygon (P j)) ∧ ¬ Poncelet (P 0) :=
  ⟨orbit, orbit_isOrbit, orbit_convex, by rw [orbit_zero]; exact p0_not_poncelet⟩

/-- The Pentagram Rigidity Conjecture is false. -/
theorem conjecture_false : ¬ Conjecture := by
  intro h
  obtain ⟨P, h1, h2, h3⟩ := counterexample
  exact h3 (h 10 3 (by decide) (by norm_num) le_rfl (by norm_num) P h1 h2)

end PentagramRigidity

#print axioms PentagramRigidity.conjecture_false
