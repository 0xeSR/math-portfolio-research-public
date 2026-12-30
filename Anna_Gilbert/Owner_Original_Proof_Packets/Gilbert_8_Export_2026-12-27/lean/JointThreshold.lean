import JointRun

/-! Construct a threshold with a single cap and a scheduled sum as witness.
An arbitrary fixed schedule is allowed to differ after the first deletion. -/
namespace Gilbert.JointThreshold
open Gilbert.TraceCaps Gilbert.TraceLink Gilbert.Replacement Gilbert.JointRun
open scoped Classical

variable {n t : ℕ} {o : Order3} {K A w H : ℝ} {p : ℕ → State} {a : ℕ → Action}

noncomputable def left (a : ℕ → Action) (i : Slot) (h : ℝ) (t : ℕ) :=
  if intact a t then max 0 (h-motion a i t) else 0

lemma at_zero (a : ℕ → Action) (i : Slot) {h : ℝ} (pos : 0 ≤ h) : left a i h 0 = h := by
  have e : intact a 0 := fun s l => by omega
  simp [left,e,motion,pos]

lemma advance_left (r : Run n o K A w H p a) (h : ℝ) (ht : t < n) :
    left a o.z h (t+1) = advance o.z (left a o.z h t) (a t) := by
  by_cases f : intact a t
  · by_cases g : intact a (t+1)
    · simp only [left, if_pos f, if_pos g,motion_succ]
      have e := r.eq t ht
      have no := g t (by omega)
      cases op : a t with
      | remove c v => exact (no c v op).elim
      | keep c v =>
        rw [op] at e
        have pos := e.1
        simp only [advance,shift]
        split
        · simp
        · simp only [max_def]; split_ifs <;> linarith
      | skip | lower | upper => simp [advance,shift]
    · have de : ∃ c v, a t = .remove c v := by
        by_contra! b
        apply g
        intro s l
        rcases (Nat.lt_succ_iff.mp l).eq_or_lt with e|e
        · exact e.symm ▸ b
        · exact f s e
      obtain ⟨c,v,u⟩ := de
      have s := r.stays t ht
      rw [u] at s
      have yc := s.2.1 c v rfl
      have zc : o.z ≠ c := fun e => o.yz (yc.trans e.symm)
      simp [left,g,u,advance,zc]
  · have g : ¬intact a (t+1) := fun j => f (fun s l => j s (by omega))
    simp only [left, if_neg f,if_neg g]
    have e := r.eq t ht
    cases op : a t with
    | keep c v =>
      rw [op] at e
      simp [advance, e.1.le]
    | skip | lower | remove | upper => simp [advance]

def Available (a : ℕ → Action) (n : ℕ) (w : ℝ) (S : ℕ → ℝ) (h : ℝ) : Prop :=
  h = w ∨ ∃ t < n, ∃ c v, a t = .upper c v ∧ h = v + S t

theorem threshold (r : Run n o K A w H p a) (S : ℕ → ℝ)
    (schedule : ∀ t, t < n → intact a t → S t = motion a o.z t) (nn : 0 ≤ H) :
    ∃ h : ℝ, Available a n w S h ∧ H ≤ h ∧ h ≤ w ∧
      ∃ u : ℕ → ℝ, u 0 = h ∧ (∀ t, t < n → Safe (u t) (a t)) ∧
      (∀ t, t < n → u (t+1) = advance o.z (u t) (a t)) ∧ u n = 0 := by
  let cand : ℕ → ℝ := fun t => if intact a t then
    match a t with
    | .upper _ v => v + S t
    | _ => w
    else w
  let choices := insert w ((Finset.range n).image cand)
  have hw : w ∈ choices := Finset.mem_insert_self _ _
  let h := choices.min' ⟨_,hw⟩
  have low : ∀ x ∈ choices, h ≤ x := fun _ hu => Finset.min'_le _ _ hu
  have le := low w hw
  have key : Available a n w S h ∧ H ≤ h := by
    have m : h ∈ choices := Finset.min'_mem _ _
    have base : Available a n w S w ∧ H ≤ w := ⟨Or.inl rfl,r.init.2.2.2.2⟩
    rcases Finset.mem_insert.mp m with eq|m
    · rw [eq]; exact base
    obtain ⟨t,ht,e⟩ := Finset.mem_image.mp m
    have l := Finset.mem_range.mp ht
    rw [← e]
    by_cases f : intact a t
    · simp only [cand, if_pos f]
      cases op : a t with
      | upper c v =>
        refine ⟨Or.inr ⟨t,l,c,v,op,rfl⟩,?_⟩
        rw [schedule t l f]
        exact cap r l f op
      | skip | keep | lower | remove => exact base
    · simpa only [cand,if_neg f] using base
  refine ⟨h,key.1,key.2,le,left a o.z h,at_zero _ _ (nn.trans key.2),?_,
    fun _ ht => advance_left r h ht,?_⟩
  · intro t l
    have eq := r.eq t l
    cases op : a t with
    | upper c v =>
      rw [op] at eq
      change left a o.z h t ≤ v
      by_cases f : intact a t
      · have bound := low (cand t) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_range.mpr l)))
        simp only [cand,if_pos f,op,schedule t l f] at bound
        rw [left,if_pos f]
        exact max_le eq.1.le (sub_le_iff_le_add.mpr bound)
      · simpa [left,f] using eq.1.le
    | skip | keep | lower | remove => trivial
  · unfold left
    split
    · next f => exact max_eq_left (sub_nonpos.mpr (le.trans (expires r f)))
    · rfl

end Gilbert.JointThreshold
#print axioms Gilbert.JointThreshold.threshold
