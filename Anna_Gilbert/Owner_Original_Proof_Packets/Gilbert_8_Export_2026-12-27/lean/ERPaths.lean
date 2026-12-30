import ERComplete
/-! Every connected sample has a system of shortest walks. The conclusion
also holds after any finite randomization of the chosen paths. -/
namespace Gilbert.ERPaths
open Gilbert.ERLaw Gilbert.Fat Gilbert.GiantLimit Gilbert.TriangleMeans
open Gilbert.ERTransfer Gilbert.SphereDecay SimpleGraph Finset Real

variable {V : Type*} {G : SimpleGraph V}

lemma geodesic (c : G.Connected) {x y : V} (p : G.Walk x y)
    (h : p.length = G.dist x y) (i j : ℕ) (ij : i ≤ j) (jy : j ≤ G.dist x y) :
    G.dist (p.getVert i) (p.getVert j) = j-i := by
  have a := dist_le (p.take i)
  have b := dist_le (p.drop j)
  have d := dist_le ((p.drop i).take (j-i))
  rw [Walk.take_length,inf_eq_left.mpr (by omega)] at a
  rw [Walk.drop_length] at b
  rw [Walk.take_length,Walk.drop_length,inf_eq_left.mpr (by omega),Walk.drop_getVert,
    Nat.add_sub_of_le ij] at d
  have g : G.dist x y ≤ G.dist x (p.getVert i) + G.dist (p.getVert i) y := c.dist_triangle
  have u : G.dist (p.getVert i) y ≤
    G.dist (p.getVert i) (p.getVert j) + G.dist (p.getVert j) y := c.dist_triangle
  omega

theorem exists_system (c : G.Connected) : Nonempty (PathSystem G) := by
  choose p h using c.exists_walk_length_eq_dist
  exact ⟨⟨fun x y => (p x y).getVert,fun x y => (p x y).getVert_zero,
    fun x y => (p x y).getVert_of_length_le (h x y).le,
    fun x y => geodesic c _ (h x y)⟩⟩

def Randomized (L η : ℝ) (s : Sample) : Prop :=
  Nonempty (PathSystem s.G) ∧
  ∀ (m : ℕ) (Q : Fin m → PathSystem s.G) (w : Fin m → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (1/2-η)*L ≤ ∑ i, w i * mean (MinsizeLE (Q i)) ∧
    (1/2-η)*L ≤ ∑ i, w i * mean (SlimLE (Q i)) ∧
    ∑ i, w i * mean (SlimLE (Q i)) ≤ (1/2+η)*L

theorem average (lam : ℝ) (hl : 1 < lam) (η : ℝ) (he : 0 < η) :
    Whp (law lam) (fun n => Randomized (scale (log lam) n) η) := by
  apply whp_mono (ERComplete.sparse lam hl η he)
  apply Filter.Eventually.of_forall
  intro n s h
  refine ⟨exists_system s.con,?_⟩
  intro m Q w pos norm
  have g (x : ℝ) : ∑ i, w i * x = x := by rw [← sum_mul,norm,one_mul]
  exact ⟨(g _).symm.trans_le (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h (Q i)).1 (pos i)),
    (g _).symm.trans_le (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h (Q i)).2.1 (pos i)),
    (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h (Q i)).2.2 (pos i)).trans_eq (g _)⟩

end Gilbert.ERPaths
#print axioms Gilbert.ERPaths.exists_system
#print axioms Gilbert.ERPaths.average
