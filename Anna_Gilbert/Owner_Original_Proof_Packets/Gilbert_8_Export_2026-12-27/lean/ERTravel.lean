import ERScale
import ERMeet
/-! Deterministic passage from lower growth and meeting of two large
layers to an upper distance bound. -/
namespace Gilbert.ERTravel
open Gilbert.ERLaw Gilbert.ERClosure Gilbert.ERGrowth Gilbert.ERExpansion
open Gilbert.ERScale Gilbert.ERMeet Gilbert.ERForest Gilbert.ERFrontier Gilbert.ERGeometry
open Finset Filter Real
open scoped Classical
variable {lam γ : ℝ} {n : ℕ} (S : Stage lam)

def good (b : SampleSpace n) (v : Fin n) :=
  ∀ r < steps S n, ¬ slow S.rate {v} r (S.t*log n) b

lemma growth_lower (b : SampleSpace n) (v : Fin n)
    (h : Ready S γ n) (size : warm S n ≤ (grow b {v} (warm S n)).card)
    (fast : good S b v) :
    goal S n ≤ ((seen b v (steps S n+1)).card:ℝ) := by
  let g (r : ℕ) := ((grow b {v} r).card:ℝ)
  have m : Monotone g := fun _ _ a => by
    unfold g; exact_mod_cast card_le_card (increasing b {v} a)
  have t : S.t*log n ≤ g (warm S n) :=
    (Nat.le_ceil _).trans (by unfold g; exact_mod_cast size)
  have a : (1:ℝ) ≤ g (warm S n) := by unfold g; exact_mod_cast h.count.trans size
  rw [← ERForest.one]
  change goal S n ≤ g (steps S n)
  by_contra! d
  have f : ∀ r, warm S n ≤ r → r < steps S n → S.θ*g r < g (r+1) := by
    intro r l u
    by_contra! x
    exact fast r u ⟨t.trans (m l),(m u).trans (d.le.trans h.small),x⟩
  have k : ∀ j, warm S n+j ≤ steps S n → S.θ^j ≤ g (warm S n+j) := by
    intro j
    induction j with
    | zero => simpa using (fun _ : warm S n + 0 ≤ steps S n => a)
    | succ j ih =>
      intro z
      rw [pow_succ',← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (zero_lt_one.trans S.rate.gt).le).trans
        (f (warm S n+j) (Nat.le_add_right _ _) z).le
  have e := k (steps S n-warm S n) (by have := h.prior; omega)
  rw [Nat.add_sub_of_le h.prior] at e
  exact d.not_ge (h.past.trans e)

lemma big_layer (b : SampleSpace n) (v : Fin n) (h : Ready S γ n)
    (large : γ*n ≤ ((giant b).N:ℝ))
    (fast : good S b v) (component : ∃ e : Fin (giant b).N ↪ Fin n,
      ∀ i, (graph b).Reachable (e i) v) :
    ∃ i ≤ steps S n, goal S n ≤ ((steps S n:ℝ)+1)*(layer b v i).card := by
  obtain ⟨e,r⟩ := component
  have k : warm S n ≤ (giant b).N := by exact_mod_cast h.enough.trans large
  let j := (Fin.castLEEmb k).trans e
  have l := lower b v le_rfl j (fun i => r (Fin.castLE k i))
  obtain ⟨i,u,m⟩ := layer_large b v (steps S n)
  exact ⟨i,u,(growth_lower S b v h l fast).trans (by exact_mod_cast m)⟩

theorem travel (b : SampleSpace n) (h : Ready S γ n) (large : γ*n ≤ ((giant b).N:ℝ))
    (meet : Meeting n b)
    (e : Fin (giant b).N ↪ Fin n)
    (z : ∀ x y, (graph b).Reachable (e x) (e y) ∧
      (giant b).G.dist x y = (graph b).dist (e x) (e y))
    (x y : Fin (giant b).N) (u : good S b (e x)) (v : good S b (e y)) :
    (giant b).G.dist x y ≤ 2*steps S n+1 := by
  obtain ⟨i,a,l⟩ := big_layer S b _ h large u ⟨e,fun j => (z j x).1⟩
  obtain ⟨j,c,k⟩ := big_layer S b _ h large v ⟨e,fun j => (z j y).1⟩
  have gp : 0 < goal S n := exp_pos _
  have q := mul_le_mul l k gp.le (gp.le.trans l)
  rw [← sq (goal S n),mul_mul_mul_comm,← sq] at q
  have m := h.connect.trans q
  have g : 12*(n:ℝ)*log n ≤ ((layer b (e x) i).card:ℝ)*(layer b (e y) j).card := by
    apply (mul_le_mul_iff_left₀ (show 0 < ((steps S n:ℝ)+1)^2 by positivity)).mp
    exact m.trans_eq (mul_comm _ _)
  rw [(z x y).2]
  exact (meet _ _ i j (a.trans_lt h.steps_lt) (c.trans_lt h.steps_lt) g).trans (by omega)

end Gilbert.ERTravel
#print axioms Gilbert.ERTravel.travel
