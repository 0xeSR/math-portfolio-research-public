import ChewSource
open Metric Set
namespace Chew89

/-- The true smallest distance between two distinct current mesh sites. -/
def MinSeparation (S : Set E) (s : ℝ) : Prop :=
  0 < s ∧ (∀ p ∈ S, ∀ q ∈ S, p ≠ q → s ≤ dist p q) ∧
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ dist p q = s

theorem min_sep_unique {S : Set E} {s u : ℝ} (hs : MinSeparation S s)
    (hu : MinSeparation S u) : s = u := by
  obtain ⟨p,hp,q,hq,hne,hpq⟩ := hs.2.2
  obtain ⟨a,ha,b,hb,hab,hd⟩ := hu.2.2
  have h1 := hu.2.1 p hp q hq hne
  have h2 := hs.2.1 a ha b hb hab
  linarith

/-- The paper uses the global minimum Delaunay edge length. This is the
minimum pair distance (the closest-pair diameter disk is empty). -/
theorem shortest_pair_empty_diameter {S : Set E} {s : ℝ} (hs : MinSeparation S s) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ dist p q = s ∧
      ∀ z ∈ S, s/2 ≤ dist z ((1/2:ℝ) • (p+q)) := by
  obtain ⟨p,hp,q,hq,hne,hpq⟩ := hs.2.2
  let m : E := (1/2:ℝ) • (p+q)
  have hmp : dist p m = s/2 := by
    rw [dist_eq_norm]
    have h : p-m = (1/2:ℝ) • (p-q) := by dsimp [m]; module
    rw [h,norm_smul]
    norm_num
    rw [←dist_eq_norm,hpq]
    ring
  have hmq : dist q m = s/2 := by
    rw [dist_eq_norm]
    have h : q-m = (1/2:ℝ) • (q-p) := by dsimp [m]; module
    rw [h,norm_smul]
    norm_num
    rw [←dist_eq_norm,dist_comm,hpq]
    ring
  refine ⟨p,hp,q,hq,hne,hpq,?_⟩
  intro z hz
  change s/2 ≤ dist z m
  by_cases hzp : z = p
  · rw [hzp,hmp]
  by_cases hzq : z = q
  · rw [hzq,hmq]
  have h := hs.2.1 z hz p hp hzp
  have ht := dist_triangle z m p
  rw [dist_comm m p,hmp] at ht
  linarith

/-- No chosen center can shorten the global minimum distance: existing-point
separation follows from empty circles, new-new separation from independence. -/
theorem minimum_survives {S T : Set E} {s β : ℝ} (hs : MinSeparation S s)
    (hβ : 1 ≤ β) (step : Round S T (β*s)) : MinSeparation T s := by
  have hts : s ≤ β*s := by nlinarith [mul_nonneg (sub_nonneg.mpr hβ) hs.1.le]
  refine ⟨hs.1,?_,?_⟩
  · intro p hp q hq hpq
    rw [step.update] at hp hq
    rcases hp with hp|⟨a,ha,rfl⟩ <;> rcases hq with hq|⟨b,hb,rfl⟩
    · exact hs.2.1 _ hp _ hq hpq
    · exact hts.trans ((step.allowed b hb).2.le.trans ((step.allowed b hb).1.2.1 _ hp))
    · rw [dist_comm]
      exact hts.trans ((step.allowed a ha).2.le.trans ((step.allowed a ha).1.2.1 _ hq))
    · have hab : a ≠ b := by intro h; apply hpq; rw [h]
      have hi := step.independent a ha b hb hab
      unfold Conflict at hi
      push_neg at hi
      by_contra! h
      exact (not_lt_of_ge (h.le.trans (hts.trans (step.allowed b hb).2.le)))
        (hi (h.le.trans (hts.trans (step.allowed a ha).2.le)))
  · obtain ⟨p,hp,q,hq,hne,hpq⟩ := hs.2.2
    exact ⟨p,step.included hp,q,step.included hq,hne,hpq⟩

/-- Source rounds choose all eligible circles according to the current minimum
edge distance; the round threshold is not a new free parameter. -/
structure ChewRound (S T : Set E) (β : ℝ) where
  shortest : ℝ
  min_dist : MinSeparation S shortest
  step : Round S T (β*shortest)

theorem actual_round_window (P : ℕ → Set E) (β R s : ℝ) (hβ : 1 ≤ β)
    (hR : 0 < R) (initial : MinSeparation (P 0) s)
    (geo : ∀ i, i ≤ 89 → VoronoiGeometry (P i))
    (steps : ∀ i, i < 89 → ChewRound (P i) (P (i+1)) β)
    (bound : ∀ c, IsDelaunay (P 0) c → c.radius ≤ R) :
    (MinSeparation (P 89) s) ∧
    ((¬ ∃ c, Candidate (P 89) (β*s) c) ∨
    ∀ c, IsDelaunay (P 89) c → c.radius ≤ 3*R/4) := by
  have hm (i : ℕ) (hi : i ≤ 89) : MinSeparation (P i) s := by
    induction i with
    | zero => exact initial
    | succ i ih =>
      let q := steps i (by omega)
      have hsi := ih (by omega)
      have he := min_sep_unique q.min_dist hsi
      have hq := minimum_survives q.min_dist hβ q.step
      rwa [he] at hq
  have hs (i : ℕ) (hi : i < 89) : Round (P i) (P (i+1)) (β*s) := by
    let q := steps i hi
    have he := min_sep_unique q.min_dist (hm i hi.le)
    have hq := q.step
    rwa [he] at hq
  refine ⟨hm 89 le_rfl,?_⟩
  by_cases h : ∃ c, Candidate (P 89) (β*s) c
  · right
    obtain ⟨a,ha⟩ := h
    have hb := source_chew_89 P (β*s) R hR geo hs bound a ha
    intro c hc
    by_cases ht : β*s < c.radius
    · exact source_chew_89 P (β*s) R hR geo hs bound c ⟨hc,ht⟩
    · exact (le_of_not_gt ht).trans (ha.2.le.trans hb)
  · exact Or.inl h

#print axioms actual_round_window
#print axioms shortest_pair_empty_diameter
#print axioms minimum_survives
end Chew89
