import SixSide
namespace Gilbert.SixStrip
open Gilbert.Bivalued Gilbert.SixSite Gilbert.SixSide SimpleGraph Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {H : SimpleGraph V}

lemma combine {L : Layout H} {P : Ports H} {d : H.Dart} (a : d.fst < d.snd)
    {f g : X → ℤ} (l : Side L P d.fst f) (r : Side L P d.snd g)
    (h : |f (right (L.slot d)) - g (left (L.slot d.symm))| ≤ 3)
    (U : Finset V) :
    Valid L P U ∅ (fun p => if p.1 = d.fst then f p.2 else if p.1 = d.snd then g p.2 else 3) := by
  let w := fun v => if v = d.fst then f else if v = d.snd then g else (fun _ => (3:ℤ))
  have z (v : V) : Side L P v (w v) := by
    unfold w
    split_ifs with y t
    · rwa [y]
    · rwa [t]
    · constructor <;> intros <;> norm_num
  have eq : (fun p : V × X => if p.1=d.fst then f p.2 else if p.1=d.snd then g p.2 else 3) =
      fun p => w p.1 p.2 := by
    funext p; unfold w; split_ifs <;> rfl
  rw [eq]
  refine ⟨fun p => (z _).range _,fun v i _ => (z v).chain _ _ (Or.inl rfl),
    fun e m => (z e.fst).port e rfl m,?_⟩
  intro e b _
  change |w e.fst (right (L.slot e)) - w e.snd (left (L.slot e.symm))| ≤ 3
  have u := (z e.fst).range (right (L.slot e))
  have v := (z e.snd).range (left (L.slot e.symm))
  by_cases k : e = d
  · subst e; simpa [w,a.ne.symm] using h
  have ne : ¬ (e.fst = d.fst ∧ e.snd = d.snd) := by
    rintro ⟨x,y⟩
    apply k
    cases e; cases d; congr 1; exact Prod.ext x y
  by_cases x : e.fst = d.fst ∨ e.fst = d.snd
  · by_cases y : e.snd = d.fst ∨ e.snd = d.snd
    · exfalso
      rcases x with x|x <;> rcases y with y|y
      · exact b.ne (x.trans y.symm)
      · exact ne ⟨x,y⟩
      · rw [x,y] at b; exact a.not_ge b.le
      · exact b.ne (x.trans y.symm)
    · push_neg at y
      have P : w e.snd (left (L.slot e.symm)) = 3 := by simp [w,y.1,y.2]
      rw [P,abs_le]; omega
  · push_neg at x
    have P : w e.fst (right (L.slot e)) = 3 := by simp [w,x.1,x.2]
    rw [P,abs_le]; omega

theorem spanning [Fintype V] [DecidableRel H.Adj] (L : Layout H) (P : Ports H)
    (h : bare H P = ∅) (U : Finset V) : Strip L P U ∅ := by
  intro d a
  have s := (proper (L.slot d)).1
  have t := (proper (L.slot d.symm)).1
  have m : |arm L P d true (right (L.slot d)) -
      (6-arm L P d.symm false (left (L.slot d.symm)))| ≤ 3 := by
    have := cover_choice P h d
    simp [arm,spike,s.symm,t,abs_le]
    split_ifs <;> grind
  have z := combine (d:=d) a (arm_ok L P d true) (invert (arm_ok L P d.symm false)) m U
  refine ⟨_,z,?_,?_⟩
  · simp [A,arm,spike]
  · simp [B,arm,spike,a.ne.symm]

end Gilbert.SixStrip
#print axioms Gilbert.SixStrip.spanning
