import FourPoint
open Finset BigOperators

/-! Q7. For every `N ≥ 1` there are `n = 2N+2` points in a graph such that for every choice of geodesics
the average slimness is at most `24N/n³`, while every tree metric has average error at least `4N/n²`. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Gilbert.Ladder

/-- Leaves `A j` at `r 0`, leaves `B j` at `l 0`, two sides `l`, `r`, and midpoints `c i` of the rungs
joining `l (i+1)` to `r (i+1)`. The bottom rung `l 0 – r 0` is a single edge. -/
inductive Vx (N : ℕ)
  | A (j : Fin N) | B (j : Fin N) | l (i : ℕ) | r (i : ℕ) | c (i : ℕ)
open Vx

variable {N : ℕ}

def Adj : Vx N → Vx N → Prop
  | A _, r i => i = 0
  | r i, A _ => i = 0
  | B _, l i => i = 0
  | l i, B _ => i = 0
  | l i, l j => i + 1 = j ∨ j + 1 = i
  | r i, r j => i + 1 = j ∨ j + 1 = i
  | l i, r j => i = 0 ∧ j = 0
  | r i, l j => i = 0 ∧ j = 0
  | l i, c j => i = j + 1
  | c j, l i => i = j + 1
  | r i, c j => i = j + 1
  | c j, r i => i = j + 1
  | _, _ => False

def G (N : ℕ) : SimpleGraph (Vx N) where
  Adj := Adj
  symm := by rintro (_|_|_|_|_) (_|_|_|_|_) h <;> simp only [Adj] at * <;> omega
  loopless := by rintro (_|_|_|_|_) h <;> simp only [Adj] at * <;> omega

/-- Marked points: the leaves, `y = l h` (`false`) and `y' = r h` (`true`), with `h = N + 1`. -/
abbrev Idx (N : ℕ) := (Fin N ⊕ Fin N) ⊕ Bool

def pt : Idx N → Vx N
  | .inl (.inl j) => A j
  | .inl (.inr j) => B j
  | .inr false => l (N + 1)
  | .inr true => r (N + 1)

/-- Truncation-free `|a - b|`. -/
def ad (a b : ℕ) : ℕ := (a - b) + (b - a)

/-- Distances from the marked points. -/
def phi : Idx N → Vx N → ℕ
  | .inl (.inl j), A k => if j = k then 0 else 2
  | .inl (.inl _), B _ => 3
  | .inl (.inl _), r i => i + 1
  | .inl (.inl _), l i => i + 2
  | .inl (.inl _), c i => i + 3
  | .inl (.inr j), B k => if j = k then 0 else 2
  | .inl (.inr _), A _ => 3
  | .inl (.inr _), l i => i + 1
  | .inl (.inr _), r i => i + 2
  | .inl (.inr _), c i => i + 3
  | .inr false, l i => ad (N + 1) i
  | .inr false, r i => if i = 0 then N + 2 else ad (N + 1) i + 2
  | .inr false, c i => ad (N + 1) (i + 1) + 1
  | .inr false, A _ => N + 3
  | .inr false, B _ => N + 2
  | .inr true, r i => ad (N + 1) i
  | .inr true, l i => if i = 0 then N + 2 else ad (N + 1) i + 2
  | .inr true, c i => ad (N + 1) (i + 1) + 1
  | .inr true, B _ => N + 3
  | .inr true, A _ => N + 2

/-- A function that is `0` only at `p`, `1`-Lipschitz, and decreases along some edge from every other
vertex is the distance from `p`. -/
lemma dist_eq_of_potential {V : Type*} {G : SimpleGraph V} {p : V} (φ : V → ℕ) (h0 : φ p = 0)
    (hz : ∀ v, φ v = 0 → v = p) (hL : ∀ u v, G.Adj u v → φ v ≤ φ u + 1)
    (hd : ∀ v, φ v ≠ 0 → ∃ u, G.Adj v u ∧ φ u + 1 = φ v) (v : V) :
    G.Reachable p v ∧ G.dist p v = φ v := by
  have up : ∀ n v, φ v = n → ∃ w : G.Walk v p, w.length = n := by
    intro n
    induction n with
    | zero => intro v hv; obtain rfl := hz v hv; exact ⟨.nil, rfl⟩
    | succ n ih =>
      intro v hv
      obtain ⟨u, hu, h⟩ := hd v (by omega)
      obtain ⟨w, hw⟩ := ih u (by omega)
      exact ⟨.cons hu w, by simp [hw]⟩
  have low : ∀ {u w} (q : G.Walk u w), φ w ≤ φ u + q.length := by
    intro u w q
    induction q with
    | nil => simp
    | cons h q ih => have := hL _ _ h; simp only [SimpleGraph.Walk.length_cons]; omega
  obtain ⟨w, hw⟩ := up _ v rfl
  have hr : G.Reachable p v := ⟨w.reverse⟩
  refine ⟨hr, le_antisymm ?_ ?_⟩
  · have := SimpleGraph.dist_le w.reverse; simpa [hw] using this
  · obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
    have := low q; omega

lemma phi_spec (m : Idx N) (v : Vx N) : (G N).Reachable (pt m) v ∧ (G N).dist (pt m) v = phi m v := by
  refine dist_eq_of_potential (phi m) ?_ ?_ ?_ ?_ v
  · rcases m with (j | j) | (_ | _) <;> simp [pt, phi, ad]
  · intro v hv
    rcases m with (j | j) | (_ | _) <;> rcases v with k | k | k | k | k <;>
      simp only [pt, phi, ad] at * <;> first | omega | skip
    · split_ifs at hv with h; exact h ▸ rfl
    · split_ifs at hv with h; exact h ▸ rfl
    · congr 1; omega
    · split_ifs at hv <;> omega
    · split_ifs at hv <;> omega
    · congr 1; omega
  · intro u v h
    rcases m with (j | j) | (_ | _) <;> rcases u with a | a | a | a | a <;>
      rcases v with b | b | b | b | b <;> simp only [G, Adj, phi, ad] at * <;>
      first | omega | (split_ifs <;> omega)
  · intro v hv
    rcases m with (j | j) | (_ | _)
    · rcases v with k | k | (_ | k) | (_ | k) | k
      · refine ⟨r 0, rfl, ?_⟩; simp only [phi] at *; split_ifs at * <;> simp_all
      · exact ⟨l 0, rfl, rfl⟩
      · exact ⟨r 0, ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨l k, Or.inr rfl, rfl⟩
      · exact ⟨A j, rfl, by simp [phi]⟩
      · exact ⟨r k, Or.inr rfl, rfl⟩
      · exact ⟨r (k + 1), rfl, rfl⟩
    · rcases v with k | k | (_ | k) | (_ | k) | k
      · exact ⟨r 0, rfl, rfl⟩
      · refine ⟨l 0, rfl, ?_⟩; simp only [phi] at *; split_ifs at * <;> simp_all
      · exact ⟨B j, rfl, by simp [phi]⟩
      · exact ⟨l k, Or.inr rfl, rfl⟩
      · exact ⟨l 0, ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨r k, Or.inr rfl, rfl⟩
      · exact ⟨l (k + 1), rfl, rfl⟩
    · rcases v with k | k | k | (_ | k) | k
      · exact ⟨r 0, rfl, by simp [phi]⟩
      · exact ⟨l 0, rfl, by simp [phi, ad]⟩
      · simp only [phi, ad] at hv
        rcases lt_or_ge k (N + 1) with h | h
        · exact ⟨l (k + 1), Or.inl rfl, by simp only [phi, ad]; omega⟩
        · exact ⟨l (k - 1), Or.inr (by omega), by simp only [phi, ad]; omega⟩
      · exact ⟨l 0, ⟨rfl, rfl⟩, by simp [phi, ad]⟩
      · exact ⟨c k, rfl, by simp [phi]⟩
      · exact ⟨l (k + 1), rfl, by simp [phi]⟩
    · rcases v with k | k | (_ | k) | k | k
      · exact ⟨r 0, rfl, by simp [phi, ad]⟩
      · exact ⟨l 0, rfl, by simp [phi]⟩
      · exact ⟨r 0, ⟨rfl, rfl⟩, by simp [phi, ad]⟩
      · exact ⟨c k, rfl, by simp [phi]⟩
      · simp only [phi, ad] at hv
        rcases lt_or_ge k (N + 1) with h | h
        · exact ⟨r (k + 1), Or.inl rfl, by simp only [phi, ad]; omega⟩
        · exact ⟨r (k - 1), Or.inr (by omega), by simp only [phi, ad]; omega⟩
      · exact ⟨r (k + 1), rfl, by simp [phi]⟩

/-- Distance matrix of the marked points. -/
def dm (i j : Idx N) : ℕ := phi i (pt j)

lemma dist_pt (i j : Idx N) : (G N).dist (pt i) (pt j) = dm i j := (phi_spec i _).2

lemma pt_injective : Function.Injective (pt : Idx N → Vx N) := by
  intro i j h
  rcases i with (i | i) | (_ | _) <;> rcases j with (j | j) | (_ | _) <;> simp_all [pt]

/-- `v` lies on a geodesic between the marked points `i` and `j`. -/
def Btw (i j : Idx N) (v : Vx N) : Prop := phi i v + phi j v = dm i j

/-- Every shortest walk between marked points runs inside the interval. -/
lemma btw_of_mem {i j : Idx N} (p : (G N).Walk (pt i) (pt j)) (hp : p.length = (G N).dist (pt i) (pt j))
    {v : Vx N} (hv : v ∈ p.support) : Btw i j v := by
  classical
  have h1 := SimpleGraph.dist_le (p.takeUntil v hv)
  have h2 := SimpleGraph.dist_le (p.dropUntil v hv)
  have h3 : (p.takeUntil v hv).length + (p.dropUntil v hv).length = p.length := by
    rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
  have h4 := ((phi_spec i v).1.symm.trans (phi_spec i (pt j)).1)
  have h5 : (G N).dist (pt i) (pt j) ≤ (G N).dist (pt i) v + (G N).dist v (pt j) := by
    obtain ⟨a, ha⟩ := (phi_spec i v).1.exists_walk_length_eq_dist
    obtain ⟨b, hb⟩ := h4.exists_walk_length_eq_dist
    rw [← ha, ← hb, ← SimpleGraph.Walk.length_append]; exact SimpleGraph.dist_le _
  have h6 : (G N).dist v (pt j) = phi j v := by rw [SimpleGraph.dist_comm]; exact (phi_spec j v).2
  have h7 := (phi_spec i v).2
  unfold Btw; rw [← dist_pt]; omega

set_option maxHeartbeats 4000000 in
/-- Intervals between marked points are single geodesics: the distance from one end determines the point. -/
lemma btw_inj {i j : Idx N} {u v : Vx N} (hu : Btw i j u) (hv : Btw i j v) (h : phi i u = phi i v) :
    u = v := by
  unfold Btw dm at *
  rcases i with (i | i) | (_ | _) <;> rcases j with (j | j) | (_ | _) <;>
    rcases u with a | a | a | a | a <;> rcases v with b | b | b | b | b <;>
    simp only [phi, pt, ad] at * <;> (try split_ifs at *) <;>
    first | omega | (congr 1; omega) | simp_all

/-- Hence every shortest walk contains the whole interval. -/
lemma mem_of_btw {i j : Idx N} (p : (G N).Walk (pt i) (pt j)) (hp : p.length = (G N).dist (pt i) (pt j))
    {v : Vx N} (hv : Btw i j v) : v ∈ p.support := by
  have hle : phi i v ≤ p.length := by
    rw [hp, dist_pt]; unfold Btw at hv; omega
  have hmem : p.getVert (phi i v) ∈ p.support := p.getVert_mem_support _
  have hb := btw_of_mem p hp hmem
  have h1 : phi i (p.getVert (phi i v)) ≤ phi i v := by
    rw [← (phi_spec i _).2]
    have := SimpleGraph.dist_le (p.take (phi i v))
    rwa [SimpleGraph.Walk.take_length, min_eq_left hle] at this
  have h2 : phi j (p.getVert (phi i v)) ≤ p.length - phi i v := by
    rw [← (phi_spec j _).2, SimpleGraph.dist_comm]
    have := SimpleGraph.dist_le (p.drop (phi i v))
    rwa [SimpleGraph.Walk.drop_length] at this
  have h3 : phi i (p.getVert (phi i v)) = phi i v := by
    unfold Btw at hb; rw [← dist_pt, ← hp] at hb; omega
  rwa [btw_inj hb hv h3] at hmem


/-! ### Slimness -/

/-- A geodesic triangle on the marked points `i, j, k`: three shortest walks. -/
structure Tri (i j k : Idx N) where
  p : (G N).Walk (pt i) (pt j)
  q : (G N).Walk (pt j) (pt k)
  s : (G N).Walk (pt k) (pt i)
  hp : p.length = (G N).dist (pt i) (pt j)
  hq : q.length = (G N).dist (pt j) (pt k)
  hs : s.length = (G N).dist (pt k) (pt i)

/-- Each side lies in the `δ`-neighbourhood of the union of the other two. -/
def Tri.SlimLE {i j k : Idx N} (T : Tri i j k) (δ : ℕ) : Prop :=
  (∀ v ∈ T.p.support, ∃ u, (u ∈ T.q.support ∨ u ∈ T.s.support) ∧ (G N).dist v u ≤ δ) ∧
  (∀ v ∈ T.q.support, ∃ u, (u ∈ T.s.support ∨ u ∈ T.p.support) ∧ (G N).dist v u ≤ δ) ∧
  (∀ v ∈ T.s.support, ∃ u, (u ∈ T.p.support ∨ u ∈ T.q.support) ∧ (G N).dist v u ≤ δ)

/-- Slimness of a geodesic triangle. -/
noncomputable def Tri.slim {i j k : Idx N} (T : Tri i j k) : ℕ := sInf {δ | T.SlimLE δ}

/-- Upper bound for the slimness: `2` for a leaf together with both `y` and `y'`, else `0`. -/
def sb : Idx N → Idx N → Idx N → ℕ
  | .inl _, .inr a, .inr b => if a = b then 0 else 2
  | .inr a, .inl _, .inr b => if a = b then 0 else 2
  | .inr a, .inr b, .inl _ => if a = b then 0 else 2
  | _, _, _ => 0

lemma dist_rung (i : ℕ) : (G N).dist (l i) (r i) ≤ 2 ∧ (G N).dist (r i) (l i) ≤ 2 := by
  have h : (G N).dist (l i) (r i) ≤ 2 := by
    cases i with
    | zero =>
      have h : (G N).Adj (l 0) (r 0) := ⟨rfl, rfl⟩
      exact (SimpleGraph.dist_le (.cons h .nil)).trans (by simp)
    | succ i =>
      have h1 : (G N).Adj (l (i + 1)) (c i) := rfl
      have h2 : (G N).Adj (c i) (r (i + 1)) := rfl
      exact (SimpleGraph.dist_le (.cons h1 (.cons h2 .nil))).trans (by simp)
  exact ⟨h, by rwa [SimpleGraph.dist_comm]⟩

set_option maxHeartbeats 8000000 in
/-- The covering property behind the slimness bound. -/
lemma cover (i j k : Idx N) (v : Vx N) (hv : Btw i j v) :
    ∃ u, (Btw j k u ∨ Btw k i u) ∧ (G N).dist v u ≤ sb i j k := by
  by_cases h0 : Btw j k v ∨ Btw k i v
  · exact ⟨v, h0, by rw [SimpleGraph.dist_self]; exact Nat.zero_le _⟩
  · have key : sb i j k = 2 ∧ ((∃ a, v = l a ∧ (Btw j k (r a) ∨ Btw k i (r a))) ∨
        (∃ a, v = r a ∧ (Btw j k (l a) ∨ Btw k i (l a))) ∨
        (∃ a, v = c a ∧ (Btw j k (l (a + 1)) ∨ Btw k i (l (a + 1))))) := by
      unfold Btw dm at *
      rcases i with (i | i) | (_ | _) <;> rcases j with (j | j) | (_ | _) <;>
        rcases k with (k | k) | (_ | _) <;> rcases v with a | a | a | a | a <;>
        simp only [phi, pt, ad, sb] at * <;>
        first
          | (exfalso; (try split_ifs at *) <;> omega)
          | (exfalso; (try split_ifs at *) <;> simp_all <;> omega)
          | (refine ⟨by first | rfl | simp, Or.inl ⟨a, rfl, ?_⟩⟩; (try split_ifs at *) <;> omega)
          | (refine ⟨by first | rfl | simp, Or.inr (Or.inl ⟨a, rfl, ?_⟩)⟩; (try split_ifs at *) <;> omega)
          | (refine ⟨by first | rfl | simp, Or.inr (Or.inr ⟨a, rfl, ?_⟩)⟩; (try split_ifs at *); omega)
    obtain ⟨h2, ⟨a, rfl, h⟩ | ⟨a, rfl, h⟩ | ⟨a, rfl, h⟩⟩ := key
    · exact ⟨_, h, by rw [h2]; exact (dist_rung a).1⟩
    · exact ⟨_, h, by rw [h2]; exact (dist_rung a).2⟩
    · have hadj : (G N).Adj (c a) (l (a + 1)) := rfl
      exact ⟨_, h, by rw [h2, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]; omega⟩

lemma sb_rot (i j k : Idx N) : sb j k i = sb i j k := by
  rcases i with (i | i) | (_ | _) <;> rcases j with (j | j) | (_ | _) <;>
    rcases k with (k | k) | (_ | _) <;> simp [sb]

/-- Slimness bound for **every** choice of the three geodesic sides. -/
theorem slim_le {i j k : Idx N} (T : Tri i j k) : T.slim ≤ sb i j k := by
  refine Nat.sInf_le ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨u, hu, h⟩ := cover i j k v (btw_of_mem _ T.hp hv)
    exact ⟨u, hu.imp (mem_of_btw _ T.hq) (mem_of_btw _ T.hs), h⟩
  · obtain ⟨u, hu, h⟩ := cover j k i v (btw_of_mem _ T.hq hv)
    exact ⟨u, hu.imp (mem_of_btw _ T.hs) (mem_of_btw _ T.hp), by rwa [sb_rot] at h⟩
  · obtain ⟨u, hu, h⟩ := cover k i j v (btw_of_mem _ T.hs hv)
    exact ⟨u, hu.imp (mem_of_btw _ T.hp) (mem_of_btw _ T.hq), by rwa [← sb_rot] at h⟩

lemma sum_sb : ∑ i : Idx N, ∑ j : Idx N, ∑ k : Idx N, sb i j k = 24 * N := by
  simp [Fintype.sum_sum_type, sb, sum_add_distrib]; ring

/-- Total slimness over ordered triples of marked points, for any choice of geodesics. -/
theorem total_slim (T : ∀ i j k : Idx N, Tri i j k) :
    ∑ i, ∑ j, ∑ k, ((T i j k).slim : ℝ) ≤ 24 * N := by
  have h := sum_le_sum fun i (_ : i ∈ (univ : Finset (Idx N))) =>
    sum_le_sum fun j (_ : j ∈ (univ : Finset (Idx N))) =>
      sum_le_sum fun k (_ : k ∈ (univ : Finset (Idx N))) => slim_le (T i j k)
  rw [sum_sb] at h
  exact_mod_cast h

/-! ### Every tree has a large error -/

/-- Metric of the marked points. -/
noncomputable def d (i j : Idx N) : ℝ := (G N).dist (pt i) (pt j)

/-- One quadruple: either the four cross distances or the pair `y y'` (or `a b`) must be changed a lot. -/
lemma quad (G₀ sa sb sc ea eb ec ta tb tc : ℝ) (hab : sb = sa + G₀) (hbc : sb = sc + 2) (hG : 2 ≤ G₀)
    (h : max ta (max tb tc) = max (min ta tb) (max (min ta tc) (min tb tc)))
    (ha : |sa - ta| ≤ ea) (hb : |sb - tb| ≤ eb) (hc : |sc - tc| ≤ ec) :
    G₀ ≤ ea + G₀ / 2 * (eb + ec) := by
  have h1 := (top_twice h).2.1
  rw [abs_le] at ha hb hc
  have eb0 : 0 ≤ eb := by linarith
  have ec0 : 0 ≤ ec := by linarith
  have ea0 : 0 ≤ ea := by linarith
  rcases h1 with h1 | h1
  · have : G₀ ≤ ea + eb := by linarith
    nlinarith
  · have : 2 ≤ eb + ec := by linarith
    nlinarith

/-- **Every four-point (tree) metric has total error at least `4N`** over ordered pairs. -/
theorem total_err (hN : 1 ≤ N) (t : Idx N → Idx N → ℝ) (ht : ∀ x y z w, fp t x y z w = 0) :
    4 * (N : ℝ) ≤ ∑ i, ∑ j, |d i j - t i j| := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set e : Idx N → Idx N → ℝ := fun i j => |d i j - t i j| with he
  have e0 : ∀ i j, 0 ≤ e i j := fun i j => abs_nonneg _
  let a : Fin N → Idx N := fun x => .inl (.inl x)
  let b : Fin N → Idx N := fun x => .inl (.inr x)
  let y : Idx N := .inr false
  let y' : Idx N := .inr true
  have dval : ∀ i j : Idx N, d i j = (dm i j : ℝ) := fun i j => by unfold d; rw [dist_pt]
  have tq : ∀ x y z w, max (t x y + t z w) (max (t x z + t y w) (t x w + t y z)) =
      max (min (t x y + t z w) (t x z + t y w))
        (max (min (t x y + t z w) (t x w + t y z)) (min (t x z + t y w) (t x w + t y z))) := by
    intro x y z w; have := ht x y z w; simp only [fp] at this; linarith
  have add2 : ∀ i j k m : Idx N, |d i j + d k m - (t i j + t k m)| ≤ e i j + e k m := by
    intro i j k m
    have : d i j + d k m - (t i j + t k m) = (d i j - t i j) + (d k m - t k m) := by ring
    rw [this]; exact abs_add_le _ _
  have q1 : ∀ u v, (2 * N + 1 : ℝ) ≤ e (a u) (b v) + e y y'
      + (2 * N + 1) / 2 * ((e (a u) y + e (b v) y') + (e (a u) y' + e (b v) y)) := by
    intro u v
    refine quad _ _ _ _ _ _ _ _ _ _ ?_ ?_ (by linarith) (tq (a u) (b v) y y') (add2 _ _ _ _) (add2 _ _ _ _) (add2 _ _ _ _)
    all_goals simp only [dval, dm, phi, pt, ad, a, b, y, y']; push_cast; (try simp); (try ring)
  have q2 : ∀ u v, (2 * N + 1 : ℝ) ≤ e y' y + e (b v) (a u)
      + (2 * N + 1) / 2 * ((e y' (b v) + e y (a u)) + (e y' (a u) + e y (b v))) := by
    intro u v
    refine quad _ _ _ _ _ _ _ _ _ _ ?_ ?_ (by linarith) (tq y' y (b v) (a u)) (add2 _ _ _ _) (add2 _ _ _ _) (add2 _ _ _ _)
    all_goals simp only [dval, dm, phi, pt, ad, a, b, y, y']; push_cast; (try simp); (try ring)
  have s1 := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin N))) =>
    sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin N))) => q1 u v
  have s2 := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin N))) =>
    sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin N))) => q2 u v
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at s1 s2
  have tot : ∑ i, ∑ j, e i j =
      (∑ u, ∑ v, e (a u) (a v) + ∑ u, ∑ v, e (a u) (b v) + (∑ u, e (a u) y' + ∑ u, e (a u) y))
      + (∑ u, ∑ v, e (b u) (a v) + ∑ u, ∑ v, e (b u) (b v) + (∑ u, e (b u) y' + ∑ u, e (b u) y))
      + ((∑ v, e y' (a v) + ∑ v, e y' (b v) + (e y' y' + e y' y))
        + (∑ v, e y (a v) + ∑ v, e y (b v) + (e y y' + e y y))) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, sum_add_distrib, a, b, y, y']
    ring
  have swap : ∑ u, ∑ v, e (b v) (a u) = ∑ u, ∑ v, e (b u) (a v) := sum_comm
  rw [swap] at s2
  have p1 : 0 ≤ ∑ u, ∑ v, e (a u) (a v) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => e0 _ _
  have p2 : 0 ≤ ∑ u, ∑ v, e (b u) (b v) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => e0 _ _
  have p3 : 0 ≤ ∑ u, ∑ v, e (a u) (b v) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => e0 _ _
  have p4 : 0 ≤ ∑ u, ∑ v, e (b u) (a v) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => e0 _ _
  have p5 := e0 y y'; have p6 := e0 y' y; have p7 := e0 y y; have p8 := e0 y' y'
  rw [tot]
  generalize ∑ u, ∑ v, e (a u) (b v) = X1 at *
  generalize ∑ u, ∑ v, e (b u) (a v) = X2 at *
  generalize ∑ u, ∑ v, e (a u) (a v) = X3 at *
  generalize ∑ u, ∑ v, e (b u) (b v) = X4 at *
  have m : ∀ X : ℝ, 0 ≤ X → X ≤ N * ((2 * N + 1) / 2) * X := fun X hX => by
    have : 1 ≤ (N : ℝ) * ((2 * N + 1) / 2) := by nlinarith
    nlinarith
  have m' : ∀ X : ℝ, 0 ≤ X → N * (N * X) ≤ N * ((2 * N + 1) / 2) * X := fun X hX => by nlinarith
  have hpos : 0 < (N : ℝ) * ((2 * N + 1) / 2) := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  have a1 := m X1 p3; have a2 := m X2 p4; have a3 := m X3 p1; have a4 := m X4 p2
  have a5 := m' _ p5; have a6 := m' _ p6; have a7 := m _ p7; have a8 := m _ p8
  nlinarith

/-- **Theorem (Q7).** Let `n = 2N+2`. For every choice of geodesics and every tree (four-point) metric `t`,
`average error of t ≥ (n/6) · average slimness`. -/
theorem err_ge_slim (hN : 1 ≤ N) (T : ∀ i j k : Idx N, Tri i j k) (t : Idx N → Idx N → ℝ)
    (ht : ∀ x y z w, fp t x y z w = 0) :
    (Fintype.card (Idx N) : ℝ) / 6 * ((∑ i, ∑ j, ∑ k, ((T i j k).slim : ℝ)) / (Fintype.card (Idx N) : ℝ) ^ 3)
      ≤ avgErr d t := by
  have h1 := total_slim T
  have h2 := total_err hN t ht
  have hn : (0 : ℝ) < Fintype.card (Idx N) := by exact_mod_cast Fintype.card_pos
  unfold avgErr
  generalize (Fintype.card (Idx N) : ℝ) = n at *
  generalize ∑ i, ∑ j, ∑ k, ((T i j k).slim : ℝ) = Z at *
  rw [le_div_iff₀ (by positivity)]
  calc _ = Z / 6 := by field_simp
    _ ≤ 4 * N := by linarith
    _ ≤ _ := h2

end Gilbert.Ladder

#print axioms Gilbert.Ladder.err_ge_slim
#print axioms Gilbert.Ladder.pt_injective
