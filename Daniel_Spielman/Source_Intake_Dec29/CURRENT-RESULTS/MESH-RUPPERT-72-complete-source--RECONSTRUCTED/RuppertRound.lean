import RuppertGeometry
open Metric Set
namespace Ruppert72

noncomputable def β : ℝ := Real.sqrt 2
lemma β_pos : 0 < β := Real.sqrt_pos.2 (by norm_num)
lemma β_sq : β^2=2 := Real.sq_sqrt (by norm_num)
lemma β_gt_four_thirds : 4/3 < β := by
  by_contra! h
  have h' := (sq_le_sq₀ β_pos.le (by norm_num : 0 ≤ (4:ℝ)/3)).2 h
  nlinarith [β_sq]

def BadTriple (t : Fin 3 → E) (c : Circle) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ β*dist (t i) (t j) < c.radius

def Candidate (S : Set E) (a : ℝ) (c : Circle) : Prop :=
  ∃ t : Fin 3 → E, Triple S t c ∧
  (∀ i j : Fin 3, i ≠ j → a ≤ dist (t i) (t j)) ∧
  ∃ i j : Fin 3, i ≠ j ∧ dist (t i) (t j) < β*a ∧
      β*dist (t i) (t j) < c.radius

def PreviousClear (S : Set E) (a : ℝ) : Prop :=
  ∀ t c, Triple S t c → BadTriple t c →
    ∀ i j : Fin 3, i ≠ j → a ≤ dist (t i) (t j)

lemma Candidate.delaunay {S : Set E} {a : ℝ} {c : Circle} (h : Candidate S a c) :
    IsDelaunay S c := by
  obtain ⟨t,ht,_,_⟩ := h
  exact ht.delaunay
lemma Candidate.radius {S : Set E} {a : ℝ} {c : Circle} (h : Candidate S a c) :
    β*a < c.radius := by
  obtain ⟨t,_,hmin,i,j,hij,_,hb⟩ := h
  exact (mul_le_mul_of_nonneg_left (hmin i j hij) β_pos.le).trans_lt hb

structure Round (S T : Set E) (a : ℝ) where
  chosen : Set Circle
  allowed : ∀ c ∈ chosen, Candidate S a c
  independent : ∀ c ∈ chosen, ∀ d ∈ chosen, c ≠ d → ¬ Conflict c d
  maximal : ∀ c, Candidate S a c → c ∈ chosen ∨ ∃ d ∈ chosen, Conflict c d
  update : T = S ∪ Chew89.Circle.center '' chosen

lemma Round.included {S T : Set E} {a : ℝ} (step : Round S T a) : S ⊆ T := by
  rw [step.update]
  exact subset_union_left

lemma Round.inserted {S T : Set E} {a : ℝ} (step : Round S T a) {c : Circle}
    (h : c ∈ step.chosen) : c.center ∈ T := by
  rw [step.update]
  exact Or.inr ⟨c,h,rfl⟩

lemma path_mono {P : ℕ → Set E} {a : ℝ} (steps : ∀ i, i < 72 → Round (P i) (P (i+1)) a)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 72) : P i ⊆ P j := by
  induction j with
  | zero =>
      have : i=0 := by omega
      subst i
      exact Subset.rfl
  | succ j ih =>
      by_cases he : i = j+1
      · subst i; exact Subset.rfl
      · exact (ih (by omega) (by omega)).trans (steps j (by omega)).included

theorem later_point_far {P : ℕ → Set E} {a : ℝ}
    (steps : ∀ i, i < 72 → Round (P i) (P (i+1)) a)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 72) {p z : E}
    (hp : p ∈ P i) (hz : z ∈ P j) (hzold : z ∉ P i) :
    β*a < dist z p := by
  induction j with
  | zero =>
      have : i=0 := by omega
      subst i
      exact False.elim (hzold hz)
  | succ j ih =>
      by_cases h : i = j+1
      · subst i; exact False.elim (hzold hz)
      · have hij' : i≤j := by omega
        let step := steps j (by omega)
        change z ∈ P (j+1) at hz
        rw [step.update] at hz
        rcases hz with hz|⟨d,hd,rfl⟩
        · exact ih hij' (by omega) hz
        · have hcan := step.allowed d hd
          have hp' : p∈P j := path_mono steps hij' (by omega) hp
          rw [dist_comm]
          exact hcan.radius.trans_le (hcan.delaunay.2.1 p hp')

lemma candidate_of_incident_bad {S : Set E} {a : ℝ} {p q z : E} (hpq : p≠q)
    (he : dist p q < β*a) {c : Circle} (ht : Incident S p q z c)
    (hprev : PreviousClear S a) (hbad : BadTriple ![p,q,z] c) : Candidate S a c := by
  refine ⟨![p,q,z],ht,hprev _ _ ht hbad,?_⟩
  obtain ⟨i,j,hij,hb⟩ := hbad
  by_cases hsmall : dist (![p,q,z] i) (![p,q,z] j) < β*a
  · exact ⟨i,j,hij,hsmall,hb⟩
  · have hd : dist p q ≤ dist (![p,q,z] i) (![p,q,z] j) := he.le.trans (le_of_not_gt hsmall)
    refine ⟨0,1,by decide,?_,?_⟩
    · simpa using he
    · simpa using (mul_le_mul_of_nonneg_left hd β_pos.le).trans_lt hb

lemma edge_is_shortest {p q z : E} (hp : dist p q ≤ dist z p) (hq : dist p q ≤ dist z q) :
    ∀ i j : Fin 3, i≠j → dist p q ≤ dist (![p,q,z] i) (![p,q,z] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [dist_comm p q,dist_comm p z,dist_comm q z]

lemma bad_on_edge {S : Set E} {p q z : E} {c : Circle}
    (ht : Incident S p q z c) (hr : β*dist p q < c.radius) :
    BadTriple ![p,q,z] c := ⟨0,1,by decide,by simpa using hr⟩

lemma good_edge_bound {p q z : E} {c : Circle} (h : ¬ BadTriple ![p,q,z] c) :
    c.radius ≤ β*dist p q := by
  by_contra! hb
  exact h ⟨0,1,by decide,by simpa using hb⟩

theorem witness_each {P : ℕ → Set E} {a : ℝ} {p q z : E}
    (hp : p ∈ P 0) (hq : q ∈ P 0) (hpq : p≠q) (he : dist p q < β*a)
    (steps : ∀ i, i < 72 → Round (P i) (P (i+1)) a)
    (clear : ∀ i, i ≤ 72 → PreviousClear (P i) a)
    (frames : ∀ i, i ≤ 72 → EdgeFrame (P i) p q)
    (spans : ∀ i hi, FullSpan (P i) p q (frames i hi))
    {final : Circle} (hf : Incident (P 72) p q z final)
    (hbad : BadTriple ![p,q,z] final) :
    ∀ i : Fin 72, ∃ c : Circle, Candidate (P i.val) a c ∧ Touches p q c ∧ final.radius ≤ c.radius := by
  intro i
  have hi : i.val≤72 := i.isLt.le
  have hsub : P i.val ⊆ P 72 := path_mono steps hi le_rfl
  have hp' := path_mono steps (Nat.zero_le i.val) hi hp
  have hq' := path_mono steps (Nat.zero_le i.val) hi hq
  have htouch : Touches p q final := ⟨hf.touch_left,hf.touch_right⟩
  by_cases hzold : z ∈ P i.val
  · have ht : Incident (P i.val) p q z final := empty_of_subset hf hsub (by
        intro j
        fin_cases j <;> simp [hp',hq',hzold])
    exact ⟨final,candidate_of_incident_bad hpq he ht (clear _ hi) hbad,htouch,le_rfl⟩
  · have hz := hf.third_mem
    have hzp := later_point_far steps hi le_rfl hp' hz hzold
    have hzq := later_point_far steps hi le_rfl hq' hz hzold
    have hshort := edge_is_shortest (he.le.trans hzp.le) (he.le.trans hzq.le)
    obtain ⟨j,k,hjk,hjkbad⟩ := hbad
    have hfinal : β*dist p q < final.radius :=
      (mul_le_mul_of_nonneg_left (hshort j k hjk) β_pos.le).trans_lt hjkbad
    let frame := frames i.val hi
    have hspan := spans i.val hi final hf.1 (fun w hw => hf.2.1 w (hsub hw)) htouch
    rcases endpoint_radius frame.left.touch_left frame.right.touch_left hf.touch_left hspan with hl|hr
    · have hb := bad_on_edge frame.left (hfinal.trans_le hl)
      exact ⟨frame.l,candidate_of_incident_bad hpq he frame.left (clear _ hi) hb,
        ⟨frame.left.touch_left,frame.left.touch_right⟩,hl⟩
    · have hb := bad_on_edge frame.right (hfinal.trans_le hr)
      exact ⟨frame.r,candidate_of_incident_bad hpq he frame.right (clear _ hi) hb,
        ⟨frame.right.touch_left,frame.right.touch_right⟩,hr⟩

#print axioms later_point_far
#print axioms witness_each
end Ruppert72
