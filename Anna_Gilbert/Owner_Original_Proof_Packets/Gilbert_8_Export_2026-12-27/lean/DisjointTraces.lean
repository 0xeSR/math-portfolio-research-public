import TraceLink
/-! Corrected Lemma 1 directly on the time-indexed update equations.
A simultaneous exchange is counted once. No action sequence is excluded. -/
namespace Gilbert.DisjointTraces
open Gilbert.TraceCaps Gilbert.TraceLink Gilbert.SwapBound Finset

def flip (a : Order3) : Order3 := ⟨a.y,a.x,a.z,a.xy.symm,a.yz,a.xz⟩

def events (a : ℕ → Order3) (n : ℕ) :=
  ∑ i ∈ range n, min (moves (a i) (a (i+1))) 1

lemma mixed_run (p : ℕ → Mixed) (m : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, MixedStep (p i) (p (i+1)) (m i)) :
    Run (p 0) (p n) (∑ i ∈ range n, m i) (∑ i ∈ range n, min (m i) 1) := by
  induction n generalizing p m with
  | zero => simp; exact .nil _
  | succ n ih =>
    have r := ih (fun i => p (i+1)) (fun i => m (i+1))
      (fun i l => step _ (Nat.succ_lt_succ l))
    rw [sum_range_succ',sum_range_succ' (fun i => min (m i) 1),Nat.add_comm _ (m 0),
      Nat.add_comm _ (min (m 0) 1)]
    exact .cons (step 0 (by omega)) r

lemma demand_run (p : ℕ → RR) (m : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, RRStep (p i) (p (i+1)) (m i)) :
    RRRun (p 0) (p n) (∑ i ∈ range n, m i) := by
  induction n generalizing p m with
  | zero => simp; exact .nil _
  | succ n ih =>
    have r := ih (fun i => p (i+1)) (fun i => m (i+1))
      (fun i l => step _ (Nat.succ_lt_succ l))
    rw [sum_range_succ',Nat.add_comm _ (m 0)]
    exact .cons (step 0 (by omega)) r

variable {K : ℝ} {p : ℕ → State} {op : ℕ → Action} {n : ℕ}

lemma opposite (a : ℕ → Order3)
    (tr : ∀ i < n, Triangle (p i))
    (eq : ∀ i < n, Equations K (p i) (p (i+1)) (op i))
    (pos : ∀ i, 0 < (p i).r (a i).y)
    (x : ∀ i < n, Follows (p i) (p (i+1)) (op i) true (a i).x (a (i+1)).x)
    (y : ∀ i < n, Follows (p i) (p (i+1)) (op i) false (a i).y (a (i+1)).y) :
    events a n ≤ 1 := by
  have h := mixed_run (fun i => mix (p i) (a i) (pos i))
    (fun i => moves (a i) (a (i+1))) n
    (fun i l => mixed (a:=a i) (b:=a (i+1)) (tr i l) (eq i l) (pos i) (pos _)
      (x i l) (y i l))
  exact (mixed_bound h).2.1

/-- All four sign choices. A and B indicate distance (true) or demand
(false). Frames after time n may repeat the last frame. -/
theorem corrected (a : ℕ → Order3) (A B : Bool)
    (tr : ∀ i < n, Triangle (p i))
    (eq : ∀ i < n, Equations K (p i) (p (i+1)) (op i))
    (px : A = false → ∀ i, 0 < (p i).r (a i).x)
    (py : B = false → ∀ i, 0 < (p i).r (a i).y)
    (x : ∀ i < n, Follows (p i) (p (i+1)) (op i) A (a i).x (a (i+1)).x)
    (y : ∀ i < n, Follows (p i) (p (i+1)) (op i) B (a i).y (a (i+1)).y) :
    events a n ≤ 1 := by
  cases A <;> cases B
  · have h := demand_run (fun i => rr (p i) (a i) (px rfl i) (py rfl i))
      (fun i => moves (a i) (a (i+1))) n
      (fun i l => demands (a:=a i) (b:=a (i+1)) (tr i l) (eq i l)
        (px rfl i) (py rfl i) (px rfl _) (py rfl _) (x i l) (y i l))
    exact le_trans (sum_le_sum (fun i _ => min_le_left _ _)) (two_demands h).1
  · have h := opposite (fun i => flip (a i)) tr eq (px rfl) y x
    have e : events (fun i => flip (a i)) n = events a n := by
      unfold events
      apply sum_congr rfl
      intro i _
      simp only [moves,flip,add_comm]
    rwa [e] at h
  · exact opposite a tr eq (py rfl) x y
  · have z : events a n = 0 := by
      apply sum_eq_zero
      intro i hi
      have l := mem_range.mp hi
      rw [distances (a:=a i) (b:=a (i+1)) (tr i l) (eq i l) (x i l) (y i l)]
      rfl
    omega

end Gilbert.DisjointTraces
#print axioms Gilbert.DisjointTraces.corrected
