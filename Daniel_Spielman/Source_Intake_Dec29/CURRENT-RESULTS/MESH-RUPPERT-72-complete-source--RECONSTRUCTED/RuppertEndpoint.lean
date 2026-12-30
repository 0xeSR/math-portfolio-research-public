import RuppertRound
open Metric Set
namespace Ruppert72

theorem selected_trace {P : ℕ → Set E} {a R : ℝ} {p q z : E}
    (hp : p ∈ P 0) (hq : q ∈ P 0) (hpq : p≠q) (he : dist p q < β*a)
    (steps : ∀ i, i < 72 → Round (P i) (P (i+1)) a)
    (clear : ∀ i, i ≤ 72 → PreviousClear (P i) a)
    (frames : ∀ i, i ≤ 72 → EdgeFrame (P i) p q)
    (spans : ∀ i hi, FullSpan (P i) p q (frames i hi))
    (hL : (frames 0 (by omega)).l.radius ≤ R)
    (hR : (frames 0 (by omega)).r.radius ≤ R)
    {final : Circle} (hf : Incident (P 72) p q z final)
    (hbad : BadTriple ![p,q,z] final) :
    ∃ d : Fin 72 → Circle,
      (∀ i, d i ∈ (steps i.val i.isLt).chosen) ∧
      (∀ i, final.radius/2 ≤ (d i).radius) ∧
      (∀ i, β*a < (d i).radius) ∧
      (∀ i, dist (d i).center (frames 0 (by omega)).l.center ≤ R ∨
            dist (d i).center (frames 0 (by omega)).r.center ≤ R) ∧
      (∀ i, final.radius ≤ dist (d i).center final.center) ∧
      (∀ i j : Fin 72, i<j → (d j).radius ≤ dist (d i).center (d j).center) := by
  have choose_one (i : Fin 72) : ∃ d : Circle,
    d ∈ (steps i.val i.isLt).chosen ∧ final.radius/2 ≤ d.radius ∧
      β*a < d.radius ∧
      (dist d.center (frames 0 (by omega)).l.center ≤ R ∨
            dist d.center (frames 0 (by omega)).r.center ≤ R) := by
    obtain ⟨c,hc,ht,hcr⟩ := witness_each hp hq hpq he steps clear frames spans hf hbad i
    have hsub : P 0 ⊆ P i.val := path_mono steps (Nat.zero_le _) i.isLt.le
    have hs := spans 0 (by omega) c hc.delaunay.1
      (fun w hw => hc.delaunay.2.1 w (hsub hw)) ht
    have cover (d : Circle) (hd : dist d.center c.center ≤ c.radius) :
        dist d.center (frames 0 (by omega)).l.center ≤ R ∨
        dist d.center (frames 0 (by omega)).r.center ≤ R := by
      let f := frames 0 (by omega)
      rcases disk_cover f.left.touch_left f.right.touch_left ht.1 hc.delaunay.1.le hs hd with hh|hh
      · exact Or.inl (hh.trans hL)
      · exact Or.inr (hh.trans hR)
    rcases (steps i.val i.isLt).maximal c hc with hsel|⟨d,hd,hcd⟩
    · refine ⟨c,hsel,?_,hc.radius,cover c (by rw [dist_self]; exact hc.delaunay.1.le)⟩
      linarith [hc.delaunay.1]
    · have hcan := (steps i.val i.isLt).allowed d hd
      have hhalf := Chew89.conflict_radius_half hc.delaunay hcan.delaunay hcd
      refine ⟨d,hd,by linarith,hcan.radius,cover d ?_⟩
      rw [dist_comm]
      exact hcd.1
  choose d hd using choose_one
  have hnew (i : Fin 72) : (d i).center∈ P (i.val+1) := (steps i.val i.isLt).inserted (hd i).1
  refine ⟨d,fun i => (hd i).1,fun i => (hd i).2.1,fun i => (hd i).2.2.1,
    fun i => (hd i).2.2.2,?_,?_⟩
  · intro i
    have hsub : P (i.val+1) ⊆ P 72 := path_mono steps (by omega) le_rfl
    exact hf.2.1 _ (hsub (hnew i))
  · intro i j hij
    have hsub : P (i.val+1) ⊆ P j.val := path_mono steps (by omega) j.isLt.le
    exact (((steps j.val j.isLt).allowed (d j) (hd j).1).delaunay.2.1 _ (hsub (hnew i)))

theorem final_hole {P : ℕ → Set E} {a R δ qh : ℝ} {p q z : E}
    (steps : ∀ i, i < 72 → Round (P i) (P (i+1)) a)
    (frame : EdgeFrame (P 0) p q) (span : FullSpan (P 0) p q frame)
    (hL : frame.l.radius ≤ R) (hR : frame.r.radius ≤ R)
    {final : Circle} (hf : Incident (P 72) p q z final)
    (hδ : 0 < δ) (hh : qh ≤ final.radius) :
    ball final.center qh ⊆ ball frame.l.center (R+δ) ∪ ball frame.r.center (R+δ) := by
  have hsub : P 0 ⊆ P 72 := path_mono steps (by omega) le_rfl
  have hs := span final hf.1 (fun w hw => hf.2.1 w (hsub hw)) ⟨hf.touch_left,hf.touch_right⟩
  intro w hw
  change dist w final.center < qh at hw
  rcases disk_cover frame.left.touch_left frame.right.touch_left hf.touch_left hf.1.le hs
    (hw.le.trans hh) with h|h
  · left
    change dist w frame.l.center < R+δ
    linarith
  · right
    change dist w frame.r.center < R+δ
    linarith

theorem actual_Ruppert_72 (P : ℕ → Set E) (a R : ℝ) (ha : 0 < a) (hR : 0 < R)
    (p q : E) (hp : p ∈ P 0) (hq : q ∈ P 0) (hpq : p≠q)
    (he : dist p q < β*a)
    (steps : ∀ i, i < 72 → Round (P i) (P (i+1)) a)
    (clear : ∀ i, i ≤ 72 → PreviousClear (P i) a)
    (frames : ∀ i, i ≤ 72 → EdgeFrame (P i) p q)
    (spans : ∀ i hi, FullSpan (P i) p q (frames i hi))
    (hleft : (frames 0 (by omega)).l.radius ≤ R)
    (hright : (frames 0 (by omega)).r.radius ≤ R) :
    let f := frames 72 le_rfl
    (¬ BadTriple ![p,q,f.zl] f.l ∧ ¬ BadTriple ![p,q,f.zr] f.r) ∨
    (f.l.radius ≤ 3*R/4 ∧ f.r.radius ≤ 3*R/4) := by
  let f := frames 72 le_rfl
  change (¬ BadTriple ![p,q,f.zl] f.l ∧ ¬ BadTriple ![p,q,f.zr] f.r) ∨
    (f.l.radius ≤ 3*R/4 ∧ f.r.radius ≤ 3*R/4)
  have bad_large (z : E) (c : Circle) (hc : Incident (P 72) p q z c)
      (hb : BadTriple ![p,q,z] c) (hl : 3*R/4 < c.radius) : False := by
    obtain ⟨d,_,hdhalf,_,hdout,hdin,hdsep⟩ :=
      selected_trace hp hq hpq he steps clear frames spans hleft hright hc hb
    apply forbid72_large R hR (frames 0 (by omega)).l.center (frames 0 (by omega)).r.center c.center
      (fun i => (d i).center) hdout (fun i => hl.le.trans (hdin i))
    · intro i j hij
      rcases lt_or_gt_of_ne hij with hh|hh
      · exact (by linarith [hdhalf j] : 3*R/8 ≤ (d j).radius).trans (hdsep i j hh)
      · rw [dist_comm]
        exact (by linarith [hdhalf i] : 3*R/8 ≤ (d i).radius).trans (hdsep j i hh)
    · exact final_hole steps (frames 0 (by omega)) (spans 0 (by omega)) hleft hright hc
        (by linarith) (by linarith)
  have good_large_implies_bucket (z : E) (c : Circle)
      (hg : ¬ BadTriple ![p,q,z] c) (hl : 3*R/4 < c.radius) : R/2 < β*a := by
    have hh : c.radius < 2*a := by
      calc _ ≤ β*dist p q := good_edge_bound hg
           _ < β*(β*a) := mul_lt_mul_of_pos_left he β_pos
           _ = 2*a := by rw [←mul_assoc,←pow_two,β_sq]
    have hβ := mul_lt_mul_of_pos_right β_gt_four_thirds ha
    linarith
  have bad_small (z : E) (c : Circle) (hc : Incident (P 72) p q z c)
      (hb : BadTriple ![p,q,z] c) (hbucket : R/2 < β*a) : False := by
    have hcan := candidate_of_incident_bad hpq he hc (clear 72 le_rfl) hb
    have hl := hbucket.trans hcan.radius
    obtain ⟨d,_,_,hdrad,hdout,hdin,hdsep⟩ :=
      selected_trace hp hq hpq he steps clear frames spans hleft hright hc hb
    apply forbid72_small R hR (frames 0 (by omega)).l.center (frames 0 (by omega)).r.center c.center
      (fun i => (d i).center) hdout (fun i => hl.le.trans (hdin i))
    · intro i j hij
      rcases lt_or_gt_of_ne hij with hh|hh
      · exact (hbucket.trans (hdrad j)).le.trans (hdsep i j hh)
      · rw [dist_comm]
        exact (hbucket.trans (hdrad i)).le.trans (hdsep j i hh)
    · exact final_hole steps (frames 0 (by omega)) (spans 0 (by omega)) hleft hright hc
        (by linarith) (by linarith)
  by_cases hbadL : BadTriple ![p,q,f.zl] f.l
  · right
    refine ⟨le_of_not_gt (fun h => bad_large _ _ f.left hbadL h),?_⟩
    by_contra! hr
    by_cases hbadR : BadTriple ![p,q,f.zr] f.r
    · exact bad_large _ _ f.right hbadR hr
    · exact bad_small _ _ f.left hbadL (good_large_implies_bucket _ _ hbadR hr)
  · by_cases hbadR : BadTriple ![p,q,f.zr] f.r
    · right
      refine ⟨?_,le_of_not_gt (fun h => bad_large _ _ f.right hbadR h)⟩
      by_contra! hl
      exact bad_small _ _ f.right hbadR (good_large_implies_bucket _ _ hbadL hl)
    · exact Or.inl ⟨hbadL,hbadR⟩

#print axioms selected_trace
#print axioms final_hole
#print axioms actual_Ruppert_72
end Ruppert72
