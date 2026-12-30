import Mathlib
/-!
# Two strictly convex braced octagons (Connelly, Jackson, Tanigawa, Zhang, arXiv 2409.09465, Questions 4.2 and 4.7)
`question_4_2`: a strictly convex realisation of the braced octagon graph that is not globally rigid.
`question_4_7`: a strictly convex braced octagon with 13 bars that moves through strictly convex octagons with all bar lengths fixed,
while the distance of two nodes changes.
Strict convexity of an octagon `p` is stated as: every other node is strictly to the left of every side `p i, p (i+1)`.
-/
namespace ConvexOctagon

abbrev Pt := ℝ × ℝ
def sq (a b : Pt) : ℝ := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2
def det (a b c : Pt) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
/-- Nodes in counterclockwise order around a strictly convex octagon. -/
def StrictlyConvex (p : Fin 8 → Pt) : Prop := ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det (p i) (p (i + 1)) (p j)
def SameLengths (E : List (Fin 8 × Fin 8)) (p q : Fin 8 → Pt) : Prop := ∀ e ∈ E, sq (p e.1) (p e.2) = sq (q e.1) (q e.2)
def Congruent (p q : Fin 8 → Pt) : Prop := ∀ i j, sq (p i) (p j) = sq (q i) (q j)

def sides : List (Fin 8 × Fin 8) := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0)]
/-- The graph of the paper, nodes `1,…,8` written as `0,…,7`. -/
def E42 : List (Fin 8 × Fin 8) := sides ++ [(0,3),(4,7),(3,7),(1,5),(1,6),(2,5)]
def P : Fin 8 → Pt := ![(364,-130),(364,0),(351,104),(288,120),(-364,130),(-364,0),(-351,-104),(-288,-120)]
def Q : Fin 8 → Pt := ![(286,-104),(364,0),(351,104),(312,156),(-286,-104),(-364,0),(-351,104),(-312,156)]

theorem question_4_2 : StrictlyConvex P ∧ SameLengths E42 P Q ∧ ¬ Congruent P Q := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h1 h2
    fin_cases i <;> fin_cases j <;> first | (exact absurd rfl h1) | (exact absurd rfl h2) | (norm_num [det, P])
  · intro e he
    fin_cases he <;> simp [sq, P, Q] <;> norm_num
  · intro h
    have := h 0 4
    simp [sq, P, Q] at this
    norm_num at this

/-! ### The flexible octagon -/
def E47 : List (Fin 8 × Fin 8) := sides ++ [(0,3),(1,4),(1,6),(3,6),(4,7)]
noncomputable def T (c : ℝ) : ℝ := 20 - c ^ 2 - 9 / c ^ 2
noncomputable def d (c : ℝ) : ℝ := Real.sqrt ((T c + Real.sqrt (T c ^ 2 - 36)) / 2)
noncomputable def a (c : ℝ) : ℝ := 3 / c
noncomputable def b (c : ℝ) : ℝ := 3 / d c
noncomputable def x (c : ℝ) : ℝ := d c + Real.sqrt (5 / 4 - c ^ 2)
noncomputable def y (c : ℝ) : ℝ := a c + Real.sqrt (5 / 4 - b c ^ 2)
/-- The moving octagon. -/
noncomputable def M (c : ℝ) : Fin 8 → Pt :=
  ![(a c, b c), (c, d c), (0, x c), (-c, d c), (-a c, b c), (-y c, 0), (-a c, -b c), (-c, -d c)]

theorem d_one : d 1 = 3 := by
  have h : T 1 = 10 := by norm_num [T]
  have h2 : Real.sqrt ((10:ℝ) ^ 2 - 36) = 8 := by
    rw [show ((10:ℝ) ^ 2 - 36) = 8 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [d, h, h2, show ((10:ℝ) + 8) / 2 = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
theorem b_one : b 1 = 1 := by rw [b, d_one]; norm_num
theorem a_one : a 1 = 3 := by norm_num [a]
theorem half : Real.sqrt ((5:ℝ) / 4 - 1 ^ 2) = 1 / 2 := by
  rw [show ((5:ℝ) / 4 - 1 ^ 2) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
theorem x_one : x 1 = 7 / 2 := by rw [x, d_one, half]; norm_num
theorem y_one : y 1 = 7 / 2 := by rw [y, a_one, b_one, half]; norm_num

theorem T_cont : ContinuousAt T 1 := by
  unfold T; exact (continuousAt_const.sub (continuousAt_id.pow 2)).sub (continuousAt_const.div (continuousAt_id.pow 2) (by show (1:ℝ) ^ 2 ≠ 0; norm_num))
theorem d_cont : ContinuousAt d 1 := by
  unfold d
  exact ((T_cont.add ((T_cont.pow 2).sub continuousAt_const).sqrt).div_const 2).sqrt
theorem a_cont : ContinuousAt a 1 := by unfold a; exact continuousAt_const.div continuousAt_id (by norm_num)
theorem b_cont : ContinuousAt b 1 := by
  exact continuousAt_const.div d_cont (by show d 1 ≠ 0; rw [d_one]; norm_num)
theorem x_cont : ContinuousAt x 1 := by unfold x; exact d_cont.add (continuousAt_const.sub (continuousAt_id.pow 2)).sqrt
theorem y_cont : ContinuousAt y 1 := by unfold y; exact a_cont.add (continuousAt_const.sub (b_cont.pow 2)).sqrt

/-- Dixon's relations and the two short bars. -/
theorem relations : ∀ᶠ c in nhds (1:ℝ), 0 < c ∧ a c * c = 3 ∧ b c * d c = 3 ∧ a c ^ 2 + b c ^ 2 + c ^ 2 + d c ^ 2 = 20 ∧
    c ^ 2 + (x c - d c) ^ 2 = 5 / 4 ∧ b c ^ 2 + (y c - a c) ^ 2 = 5 / 4 := by
  have e1 : ∀ᶠ c in nhds (1:ℝ), 0 < c := lt_mem_nhds (by norm_num)
  have e2 : ∀ᶠ c in nhds (1:ℝ), 6 < T c := T_cont.eventually (lt_mem_nhds (by norm_num [T]))
  have e3 : ∀ᶠ c in nhds (1:ℝ), c ^ 2 < 5 / 4 := (continuousAt_id.pow 2).eventually (gt_mem_nhds (by norm_num))
  have e4 : ∀ᶠ c in nhds (1:ℝ), b c ^ 2 < 5 / 4 := (b_cont.pow 2).eventually (gt_mem_nhds (by show b 1 ^ 2 < 5 / 4; rw [b_one]; norm_num))
  filter_upwards [e1, e2, e3, e4] with c h1 h2 h3 h4
  have hs : Real.sqrt (T c ^ 2 - 36) ^ 2 = T c ^ 2 - 36 := Real.sq_sqrt (by nlinarith)
  have hs0 := Real.sqrt_nonneg (T c ^ 2 - 36)
  have hd2 : d c ^ 2 = (T c + Real.sqrt (T c ^ 2 - 36)) / 2 := Real.sq_sqrt (by linarith)
  have hd : 0 < d c := Real.sqrt_pos.2 (by linarith)
  have q : d c ^ 2 * d c ^ 2 - T c * d c ^ 2 + 9 = 0 := by rw [hd2]; nlinarith
  refine ⟨h1, by rw [a]; field_simp, by rw [b]; field_simp, ?_, ?_, ?_⟩
  · have hb : b c ^ 2 = T c - d c ^ 2 := by
      rw [b, div_pow, div_eq_iff (by positivity)]; nlinarith
    have ha : a c ^ 2 = 9 / c ^ 2 := by rw [a, div_pow]; norm_num
    rw [hb, ha, T]; ring
  · rw [x, add_sub_cancel_left, Real.sq_sqrt (by linarith)]; ring
  · rw [y, add_sub_cancel_left, Real.sq_sqrt (by linarith)]; ring

theorem M_one : M 1 = ![(3,1),(1,3),(0,7/2),(-1,3),(-3,1),(-(7/2),0),(-3,-1),(-1,-3)] := by
  simp [M, a_one, b_one, d_one, x_one, y_one]

theorem M_cont (i : Fin 8) : ContinuousAt (fun c => M c i) 1 := by
  fin_cases i
  · exact a_cont.prodMk b_cont
  · exact (continuousAt_id (x := (1:ℝ))).prodMk d_cont
  · exact (continuousAt_const (y := (0:ℝ))).prodMk x_cont
  · exact (continuousAt_id (x := (1:ℝ))).neg.prodMk d_cont
  · exact a_cont.neg.prodMk b_cont
  · exact y_cont.neg.prodMk (continuousAt_const (y := (0:ℝ)))
  · exact a_cont.neg.prodMk b_cont.neg
  · exact (continuousAt_id (x := (1:ℝ))).neg.prodMk d_cont.neg

theorem det_cont (i j k : Fin 8) : ContinuousAt (fun c => det (M c i) (M c j) (M c k)) 1 := by
  have f := fun i => (M_cont i).fst
  have g := fun i => (M_cont i).snd
  exact (((f j).sub (f i)).mul ((g k).sub (g i))).sub (((g j).sub (g i)).mul ((f k).sub (f i)))

theorem convex_near : ∀ᶠ c in nhds (1:ℝ), StrictlyConvex (M c) := by
  unfold StrictlyConvex
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  by_cases h1 : j = i
  · exact Filter.Eventually.of_forall fun c h => absurd h1 h
  by_cases h2 : j = i + 1
  · exact Filter.Eventually.of_forall fun c _ h => absurd h2 h
  have h : 0 < det (M 1 i) (M 1 (i + 1)) (M 1 j) := by
    rw [M_one]
    fin_cases i <;> fin_cases j <;> first | (exact absurd rfl h1) | (exact absurd rfl h2) | (norm_num [det])
  filter_upwards [(det_cont i (i + 1) j).eventually (lt_mem_nhds h)] with c hc _ _ using hc

/-- A strictly convex octagon with 13 bars and a motion that keeps all bar lengths and strict convexity but changes the distance of
nodes 2 and 4. (The graph is `K_{3,3}` with two added nodes of degree two, so it is generically rigid; that part is not formalised.) -/
theorem question_4_7 : ∃ δ > 0, ContinuousAt M 1 ∧ ∀ c, |c - 1| < δ → StrictlyConvex (M c) ∧ SameLengths E47 (M c) (M 1) ∧
    sq (M c 1) (M c 3) = 4 * c ^ 2 := by
  have h := convex_near.and relations
  obtain ⟨δ, h0, hδ⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ, h0, continuousAt_pi.2 M_cont, fun c hc => ?_⟩
  obtain ⟨hconv, -, r1, r2, r3, r4, r5⟩ := hδ (by simpa [Real.dist_eq] using hc)
  refine ⟨hconv, ?_, by simp [sq, M]; ring⟩
  intro e he
  rw [M_one]
  fin_cases he <;> simp [sq, M] <;> nlinarith [r1, r2, r3, r4, r5]

#print axioms question_4_2
#print axioms question_4_7
end ConvexOctagon
