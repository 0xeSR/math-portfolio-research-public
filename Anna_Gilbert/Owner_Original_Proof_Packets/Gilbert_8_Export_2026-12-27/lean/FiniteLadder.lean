import Ladder
import Expander

/-! Finite realization of the marked-point obstruction (Q7) and the
uniform family version of the four-point bound (Q8). -/
namespace Gilbert.FiniteLadder
open Gilbert.Ladder Gilbert.Ladder.Vx SimpleGraph Finset

variable {N : ℕ}

def keep : Vx N → Prop
  | A _ | B _ => True
  | l i | r i => i ≤ N+1
  | c i => i ≤ N

abbrev W (N : ℕ) := {x : Vx N // keep x}

def code : W N → (Fin N ⊕ Fin N) ⊕ (Fin (N+2) ⊕ Fin (N+2) ⊕ Fin (N+1))
  | ⟨A j,_⟩ => .inl (.inl j)
  | ⟨B j,_⟩ => .inl (.inr j)
  | ⟨l i,h⟩ => .inr (.inl ⟨i,Nat.lt_succ_of_le h⟩)
  | ⟨r i,h⟩ => .inr (.inr (.inl ⟨i,Nat.lt_succ_of_le h⟩))
  | ⟨c i,h⟩ => .inr (.inr (.inr ⟨i,Nat.lt_succ_of_le h⟩))

theorem finite (n : ℕ) : Finite (W n) := by
  apply Finite.of_injective (code (N:=n))
  rintro ⟨(_|_|_|_|_),_⟩ ⟨(_|_|_|_|_),_⟩ h <;> simp [code,Fin.ext_iff] at h ⊢ <;> exact h

def fold : Vx N → Vx N
  | A j => A j
  | B j => B j
  | l i => if i ≤ N+1 then l i else if i%2 = N%2 then c N else l (N+1)
  | r i => if i ≤ N+1 then r i else if i%2 = N%2 then c N else l (N+1)
  | c i => if i ≤ N then c i else if (i+1)%2 = N%2 then l (N+1) else c N

lemma stays (x : Vx N) : keep (fold x) := by
  cases x <;> simp only [fold] <;> (try split_ifs) <;> simp [keep] <;> assumption

lemma fixed (x : W N) : fold x.val = x.val := by
  rcases x with ⟨x,h⟩
  cases x <;> simp only [keep] at h <;> simp [fold,h]

set_option maxHeartbeats 1600000 in
theorem fold_adj {u v : Vx N} (h : (G N).Adj u v) : (G N).Adj (fold u) (fold v) := by
  change Adj u v at h
  change Adj _ _
  cases u <;> cases v <;> simp only [Ladder.Adj] at h <;> try contradiction
  all_goals simp only [fold]; split_ifs <;> simp only [Ladder.Adj] <;> omega

def H (n : ℕ) := (G n).comap (Subtype.val : W n → Vx n)
def up (n : ℕ) : H n →g G n := SimpleGraph.Hom.comap _ _
def down (n : ℕ) : G n →g H n where
  toFun x := ⟨fold x, stays x⟩
  map_rel' := fun h => fold_adj h

lemma inverse (v : W N) : down N (up N v) = v := Subtype.ext (fixed v)

def mark (i : Idx N) : W N := ⟨pt i,by
  rcases i with (i|i)|(_|_) <;> simp [pt,keep]⟩

theorem distinct : Function.Injective (mark : Idx N → W N) :=
  fun _ _ e => pt_injective (congrArg Subtype.val e)

lemma reach (x y : Vx N) : (G N).Reachable x y := by
  let i : Idx N := .inr false
  exact (phi_spec i x).1.symm.trans (phi_spec i y).1

theorem connected (n : ℕ) : (H n).Connected := by
  haveI : Nonempty (W n) := ⟨mark (.inr false)⟩
  constructor
  intro x y
  have k := (reach (up n x) (up n y)).map (down n)
  rwa [inverse,inverse] at k

theorem isometry (x y : W N) :
    (H N).dist x y = (G N).dist (up N x) (up N y) := by
  apply le_antisymm
  · obtain ⟨p,h⟩ := (reach (up N x) (up N y)).exists_walk_length_eq_dist
    have d := SimpleGraph.dist_le (p.map (down N))
    rw [SimpleGraph.Walk.length_map,h,inverse,inverse] at d
    exact d
  · obtain ⟨p,h⟩ := (connected N x y).exists_walk_length_eq_dist
    simpa only [SimpleGraph.Walk.length_map,h] using SimpleGraph.dist_le (p.map (up N))

abbrev Side (i j : Idx N) := (H N).Walk (mark i) (mark j)

lemma side_iff {i j : Idx N} (p : Side i j)
    (hp : p.length = (H N).dist (mark i) (mark j)) (x : Vx N) :
    Btw i j x ↔ ∃ v ∈ p.support, up N v = x := by
  have len : (p.map (up N)).length = (G N).dist (pt i) (pt j) := by
    rw [SimpleGraph.Walk.length_map,hp,isometry]; rfl
  have k : Btw i j x ↔ x ∈ (p.map (up N)).support :=
    ⟨mem_of_btw _ len,btw_of_mem _ len⟩
  rwa [SimpleGraph.Walk.support_map,List.mem_map] at k

def NearSide {i j k : Idx N} (p : Side i j) (q : Side j k) (s : Side k i) (δ : ℕ) : Prop :=
  ∀ v ∈ p.support, ∃ u, (u ∈ q.support ∨ u ∈ s.support) ∧ (H N).dist v u ≤ δ

theorem cover_side {i j k : Idx N} (p : Side i j) (q : Side j k) (s : Side k i)
    (hp : p.length = (H N).dist (mark i) (mark j))
    (hq : q.length = (H N).dist (mark j) (mark k))
    (hs : s.length = (H N).dist (mark k) (mark i)) :
    NearSide p q s (sb i j k) := by
  intro v hv
  obtain ⟨x,hx,le⟩ := cover i j k (up N v) ((side_iff p hp _).mpr ⟨v,hv,rfl⟩)
  rcases hx with a|a
  · obtain ⟨u,hu,e⟩ := (side_iff q hq _).mp a
    exact ⟨u,.inl hu,by rwa [isometry,e]⟩
  · obtain ⟨u,hu,e⟩ := (side_iff s hs _).mp a
    exact ⟨u,.inr hu,by rwa [isometry,e]⟩

structure Triangle (i j k : Idx N) where
  p : Side i j
  q : Side j k
  s : Side k i
  hp : p.length = (H N).dist (mark i) (mark j)
  hq : q.length = (H N).dist (mark j) (mark k)
  hs : s.length = (H N).dist (mark k) (mark i)

theorem exists_triangle (i j k : Idx N) : Nonempty (Triangle i j k) := by
  obtain ⟨p,hp⟩ := (connected N (mark i) (mark j)).exists_walk_length_eq_dist
  obtain ⟨q,hq⟩ := (connected N (mark j) (mark k)).exists_walk_length_eq_dist
  obtain ⟨s,hs⟩ := (connected N (mark k) (mark i)).exists_walk_length_eq_dist
  exact ⟨⟨p,q,s,hp,hq,hs⟩⟩

noncomputable def slim {i j k : Idx N} (t : Triangle i j k) :=
  sInf {δ : ℕ | NearSide t.p t.q t.s δ ∧ NearSide t.q t.s t.p δ ∧ NearSide t.s t.p t.q δ}

theorem slim_bound {i j k : Idx N} (t : Triangle i j k) : slim t ≤ sb i j k := by
  apply Nat.sInf_le
  refine ⟨cover_side _ _ _ t.hp t.hq t.hs,?_,?_⟩
  · simpa only [sb_rot i j k] using cover_side t.q t.s t.p t.hq t.hs t.hp
  · simpa only [sb_rot k i j] using cover_side t.s t.p t.q t.hs t.hp t.hq

noncomputable def metric (i j : Idx N) : ℝ := (H N).dist (mark i) (mark j)

lemma ratio (m S : ℝ) (p : 0 < m) : m / 6 * (S / m^3) * m^2 = S/6 := by
  field_simp

set_option maxHeartbeats 1500000 in
/-- Q7 for a finite connected unweighted graph with n=2N+2 marked vertices.
Every four-point tree metric and every selection of geodesics are covered. -/
theorem finite_obstruction (n : ℕ) (hn : 1 ≤ n) :
    Finite (W n) ∧ (H n).Connected ∧ Function.Injective (mark : Idx n → W n) ∧
    Fintype.card (Idx n) = 2*n+2 ∧ (∀ i j k : Idx n, Nonempty (Triangle i j k)) ∧
    ∀ (T : ∀ i j k : Idx n, Triangle i j k) (t : Idx n → Idx n → ℝ),
      (∀ x y z w, fp t x y z w = 0) →
      let m := (Fintype.card (Idx n) : ℝ)
      let a := (∑ i, ∑ j, ∑ k, (slim (T i j k) : ℝ)) / m^3
      a ≤ 24 * n / m^3 ∧ 4 * n / m^2 ≤ avgErr metric t ∧
      m / 6 * a ≤ avgErr metric t := by
  refine ⟨finite n, connected n, distinct, by simp [Idx]; omega, exists_triangle, ?_⟩
  intro T t tree
  have es : (metric : Idx n → Idx n → ℝ) = d := by
    funext i j
    unfold metric d
    rw [isometry]; rfl
  have hs : (∑ i, ∑ j, ∑ k, (slim (T i j k) : ℝ)) ≤ 24 * (n:ℝ) := by
    have h := sum_le_sum fun i (_ : i ∈ (univ : Finset (Idx n))) =>
      sum_le_sum fun j (_ : j ∈ (univ : Finset (Idx n))) =>
        sum_le_sum fun k (_ : k ∈ (univ : Finset (Idx n))) => slim_bound (T i j k)
    rw [sum_sb] at h
    exact_mod_cast h
  have he := total_err hn t tree
  have hm : (0:ℝ) < Fintype.card (Idx n) := by exact_mod_cast Fintype.card_pos
  dsimp only
  rw [es]
  refine ⟨div_le_div_of_nonneg_right hs (by positivity),?_,?_⟩
  · exact div_le_div_of_nonneg_right he (by positivity)
  · unfold avgErr
    rw [le_div_iff₀ (by positivity)]
    calc _ = (∑ i, ∑ j, ∑ k, (slim (T i j k) : ℝ)) / 6 := ratio _ _ hm
      _ ≤ 4 * n := by linarith
      _ ≤ _ := he

/-- Q8 is uniform over the entire family, for a common degree bound and
a common strictly positive lower bound on edge expansion. -/
theorem uniform_expanders {I : Type*} {V : I → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (V i)]
    (graphs : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (graphs i).Adj]
    (d : ℕ) (α : ℝ) (pos : 0 < α)
    (con : ∀ i, (graphs i).Connected)
    (deg : ∀ i v, (graphs i).degree v ≤ d)
    (exp : ∀ i, EdgeExpansion (graphs i) α) :
    ∀ i, avgFp (fun x y => ((graphs i).dist x y : ℝ)) ≤ 9*d/α :=
  fun i => expander_avgFp_le (graphs i) (con i) (deg i) pos (exp i)

end Gilbert.FiniteLadder
#print axioms Gilbert.FiniteLadder.finite_obstruction
#print axioms Gilbert.FiniteLadder.uniform_expanders
