import Mathlib

/-!
A planar bipartite graph (three nested squares joined by spokes) with non-real edge weights that have
exactly the same edge probabilities as the weights which are all equal to 1.

This answers the question in Section 3 of R. Kenyon, "Some combinatorial problems arising in the dimer
model" (arXiv 2401.01876): are all preimages of a point of the matching polytope real?  No.

Vertices are pairs (r, i): r = 0 (inner square), 1 (middle), 2 (outer); i in Z/4 the position.
A vertex is white when r + i is even.
-/

open Equiv

namespace KenyonReality

/-- Probability of the edge `(i, j)` for a random dimer cover with weights `w` (absent edges have weight 0). -/
noncomputable def edgeProb (w : Fin 6 → Fin 6 → ℂ) (i j : Fin 6) : ℂ :=
  (∑ σ : Perm (Fin 6), if σ i = j then ∏ k, w k (σ k) else 0) / ∑ σ : Perm (Fin 6), ∏ k, w k (σ k)

/-- The partition function. -/
noncomputable def Z (w : Fin 6 → Fin 6 → ℂ) : ℂ := ∑ σ : Perm (Fin 6), ∏ k, w k (σ k)

/-- Positions of the six white vertices. -/
def white : Fin 6 → Fin 3 × Fin 4 := ![(0, 0), (0, 2), (1, 1), (1, 3), (2, 0), (2, 2)]
/-- Positions of the six black vertices. -/
def black : Fin 6 → Fin 3 × Fin 4 := ![(0, 1), (0, 3), (1, 0), (1, 2), (2, 1), (2, 3)]

/-- Adjacency in three nested squares: neighbours on one square, or same position on consecutive squares. -/
def Adj (u v : Fin 3 × Fin 4) : Prop :=
  (u.1 = v.1 ∧ (u.2 = v.2 + 1 ∨ v.2 = u.2 + 1)) ∨
  (u.2 = v.2 ∧ (u.1.val = v.1.val + 1 ∨ v.1.val = u.1.val + 1))

instance (u v) : Decidable (Adj u v) := by unfold Adj; infer_instance

/-- The non-real weights, with entries in ℤ[√-5]; `⟨a, b⟩` is `a + b √-5`. -/
def W : Fin 6 → Fin 6 → ℤ√(-5) :=
  ![![⟨-1, -1⟩, ⟨1, -1⟩, 2, 0, 0, 0],
    ![⟨1, -1⟩, ⟨-1, -1⟩, 0, 2, 0, 0],
    ![2, 0, 1, -1, 2, 0],
    ![0, 2, -1, 1, 0, 2],
    ![0, 0, 2, 0, ⟨-1, 1⟩, ⟨1, 1⟩],
    ![0, 0, 0, 2, ⟨1, 1⟩, ⟨-1, 1⟩]]

/-- All weights equal to 1 on the edges of the graph. -/
def U : Fin 6 → Fin 6 → ℤ√(-5) := fun i j => if Adj (white i) (black j) then 1 else 0

/-- The vertex lists are correct: every vertex occurs once, white iff `r + i` is even. -/
theorem colours : (∀ v : Fin 3 × Fin 4, ((v.1.val + v.2.val) % 2 = 0 ↔ ∃ i, white i = v) ∧
    ((v.1.val + v.2.val) % 2 = 1 ↔ ∃ j, black j = v)) ∧
    Function.Injective white ∧ Function.Injective black := by decide

theorem W_support : ∀ i j, W i j ≠ 0 ↔ Adj (white i) (black j) := by decide

def ZZ (w : Fin 6 → Fin 6 → ℤ√(-5)) : ℤ√(-5) := ∑ σ : Perm (Fin 6), ∏ k, w k (σ k)
def SS (w : Fin 6 → Fin 6 → ℤ√(-5)) (i j : Fin 6) : ℤ√(-5) :=
  ∑ σ : Perm (Fin 6), if σ i = j then ∏ k, w k (σ k) else 0

theorem ZW : ZZ W = 512 := by decide +kernel
theorem ZU : ZZ U = 32 := by decide +kernel
theorem SWU : ∀ i j, SS W i j = 16 * SS U i j := by decide +kernel

/-- `√-5` in ℂ. -/
noncomputable def φ : ℤ√(-5) →+* ℂ :=
  Zsqrtd.lift ⟨(Real.sqrt 5 : ℂ) * Complex.I, by
    have h : ((Real.sqrt 5 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) = 5 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    calc ((Real.sqrt 5 : ℝ) : ℂ) * Complex.I * (((Real.sqrt 5 : ℝ) : ℂ) * Complex.I)
        = (((Real.sqrt 5 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ)) * (Complex.I * Complex.I) := by ring
      _ = ((-5 : ℤ) : ℂ) := by rw [h, Complex.I_mul_I]; norm_num⟩

theorem φ_mk (a b : ℤ) : φ ⟨a, b⟩ = a + b * ((Real.sqrt 5 : ℂ) * Complex.I) := by
  simp [φ, Zsqrtd.lift]

/-- The non-real weights as complex numbers. -/
noncomputable def w (i j : Fin 6) : ℂ := φ (W i j)
/-- The all-ones weights as complex numbers. -/
noncomputable def u (i j : Fin 6) : ℂ := if Adj (white i) (black j) then 1 else 0

theorem u_eq (i j) : u i j = φ (U i j) := by
  unfold u U; split_ifs <;> simp

theorem Z_map (A : Fin 6 → Fin 6 → ℤ√(-5)) : Z (fun i j => φ (A i j)) = φ (ZZ A) := by
  simp [Z, ZZ, map_sum, map_prod]

theorem S_map (A : Fin 6 → Fin 6 → ℤ√(-5)) (i j) :
    (∑ σ : Perm (Fin 6), if σ i = j then ∏ k, φ (A k (σ k)) else 0) = φ (SS A i j) := by
  unfold SS; rw [map_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp [map_prod]

theorem Zw : Z w = 512 := by
  have h := Z_map W; rw [ZW, map_ofNat] at h; exact h
theorem Zu : Z u = 32 := by
  have h : u = fun i j => φ (U i j) := by funext i j; exact u_eq i j
  rw [h, Z_map, ZU, map_ofNat]

theorem edgeProb_eq (A : Fin 6 → Fin 6 → ℂ) (i j) :
    edgeProb A i j = (∑ σ : Perm (Fin 6), if σ i = j then ∏ k, A k (σ k) else 0) / Z A := by
  simp only [edgeProb, Z]

theorem same_prob (i j) : edgeProb w i j = edgeProb u i j := by
  have hw : w = fun i j => φ (W i j) := by funext i j; simp only [w]
  have h : u = fun i j => φ (U i j) := by funext i j; exact u_eq i j
  have e1 : edgeProb w i j = φ (SS W i j) / 512 := by
    rw [edgeProb_eq, Zw, hw, S_map]
  have e2 : edgeProb u i j = φ (SS U i j) / 32 := by
    rw [edgeProb_eq, Zu, h, S_map]
  rw [e1, e2, SWU]; simp only [map_mul, map_ofNat]; ring

/-- `w` is not gauge equivalent to any real weights. -/
theorem not_real : ¬ ∃ (a b : Fin 6 → ℂ) (r : Fin 6 → Fin 6 → ℝ), ∀ i j, w i j = a i * r i j * b j := by
  rintro ⟨a, b, r, h⟩
  -- the face with corners (0,0) (0,1) (1,1) (1,0): opposite products are -1 - √-5 and 4
  have h00 : a 0 * r 0 0 * b 0 = -1 - (Real.sqrt 5 : ℂ) * Complex.I := by
    rw [← h]; change φ ⟨-1, -1⟩ = _; rw [φ_mk]; push_cast; ring
  have h22 : a 2 * r 2 2 * b 2 = 1 := by rw [← h]; change φ 1 = _; simp
  have h02 : a 0 * r 0 2 * b 2 = 2 := by rw [← h]; exact map_ofNat φ 2
  have h20 : a 2 * r 2 0 * b 0 = 2 := by rw [← h]; exact map_ofNat φ 2
  have key : (-1 - (Real.sqrt 5 : ℂ) * Complex.I) * ((r 0 2 * r 2 0 : ℝ) : ℂ)
      = 4 * ((r 0 0 * r 2 2 : ℝ) : ℂ) := by
    push_cast
    calc (-1 - (Real.sqrt 5 : ℂ) * Complex.I) * ((r 0 2 : ℂ) * r 2 0)
        = (a 0 * r 0 0 * b 0) * (a 2 * r 2 2 * b 2) * ((r 0 2 : ℂ) * r 2 0) := by rw [h00, h22]; ring
      _ = (a 0 * r 0 2 * b 2) * (a 2 * r 2 0 * b 0) * ((r 0 0 : ℂ) * r 2 2) := by ring
      _ = 4 * ((r 0 0 : ℂ) * r 2 2) := by rw [h02, h20]; ring
  have im := congrArg Complex.im key
  simp [Complex.mul_im] at im
  have s5 : Real.sqrt 5 ≠ 0 := by positivity
  have r02 : r 0 2 ≠ 0 := by rintro h0; rw [h0] at h02; simp at h02
  have r20 : r 2 0 ≠ 0 := by rintro h0; rw [h0] at h20; simp at h20
  tauto

/-- Main statement.  On the nested-squares graph there are weights, non-zero exactly on the edges, with
non-zero partition function, whose edge probabilities all agree with those of the all-ones weights, and
which are not gauge equivalent to real weights. -/
theorem main : ∃ w' : Fin 6 → Fin 6 → ℂ,
    (∀ i j, w' i j ≠ 0 ↔ Adj (white i) (black j)) ∧ Z w' ≠ 0 ∧
    (∀ i j, edgeProb w' i j = edgeProb u i j) ∧
    ¬ ∃ (a b : Fin 6 → ℂ) (r : Fin 6 → Fin 6 → ℝ), ∀ i j, w' i j = a i * r i j * b j := by
  refine ⟨w, fun i j => ?_, by rw [Zw]; norm_num, same_prob, not_real⟩
  have inj : ∀ z : ℤ√(-5), φ z = 0 → z = 0 := by
    rintro ⟨a, b⟩ hz
    rw [φ_mk] at hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp at hre him
    ext <;> simp [hre, him]
  rw [← W_support]; exact ⟨fun h h0 => h (by simp [w, h0]), fun h h0 => h (inj _ h0)⟩

end KenyonReality

#print axioms KenyonReality.main
