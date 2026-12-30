import IntervalExistence
/-! Finite implementation rule for Q3. Remove empty bands, then replace
overlapping bands by their hulls in any order. The output has precisely
one interval for each canonical row at this budget. -/
namespace Gilbert.MergeIntervals
open Gilbert.IntervalCharge Gilbert.IntervalExistence Finset
open scoped Classical

abbrev Family := Finset Band
def Hits (A : Family) (x : ℝ) := ∃ I ∈ A, Mem I x
def Valid (A : Family) := ∀ I ∈ A, Good I
def Cross (I J : Band) := ∃ x, Mem I x ∧ Mem J x

lemma check (I J : Band) (hi : Good I) (hj : Good J) :
    Cross I J ↔ (I.ray ∨ J.l ≤ I.u) ∧ (J.ray ∨ I.l ≤ J.u) := by
  constructor
  · rintro ⟨x,⟨a,b⟩,⟨c,d⟩⟩
    exact ⟨b.imp_right (c.trans ·),d.imp_right (a.trans ·)⟩
  · rintro ⟨a,b⟩
    refine ⟨max I.l J.l,⟨le_max_left _ _,?_⟩,le_max_right _ _,?_⟩
    · exact hi.elim .inl (fun l => a.imp_right (max_le l ·))
    · exact hj.elim .inl (fun l => b.imp_right (fun h => max_le h l))

noncomputable def hull (I J : Band) : Band :=
  ⟨min I.l J.l,max I.u J.u,I.ray ∨ J.ray,le_min I.pos J.pos⟩

lemma union_iff {I J : Band} (cross : Cross I J) (x : ℝ) :
    Mem (hull I J) x ↔ Mem I x ∨ Mem J x := by
  obtain ⟨y,⟨a,b⟩,⟨c,d⟩⟩ := cross
  simp only [Mem,hull,min_le_iff,le_max_iff]
  constructor
  · rintro ⟨low,up⟩
    rcases le_total x y with l|l
    · exact low.imp (fun t => ⟨t,b.imp_right (l.trans ·)⟩) (fun t => ⟨t,d.imp_right (l.trans ·)⟩)
    · rcases up with (h|h)|(h|h)
      · exact .inl ⟨a.trans l,.inl h⟩
      · exact .inr ⟨c.trans l,.inl h⟩
      · exact .inl ⟨a.trans l,.inr h⟩
      · exact .inr ⟨c.trans l,.inr h⟩
  · rintro (⟨h,k⟩|⟨h,k⟩)
    · exact ⟨.inl h,k.imp Or.inl Or.inl⟩
    · exact ⟨.inr h,k.imp Or.inr Or.inr⟩

def Separate (A : Family) := ∀ I ∈ A, ∀ J ∈ A, Cross I J → I = J
noncomputable def replace (A : Family) (I J : Band) := insert (hull I J) ((A.erase I).erase J)

inductive Steps : Family → Family → ℕ → Prop where
  | endAt {A} (done : Separate A) : Steps A A 0
  | step {A B I J n} (i : I ∈ A) (j : J ∈ A) (ne : I ≠ J) (cross : Cross I J)
      (next : Steps (replace A I J) B n) : Steps A B (n+1)

variable {A B : Family} {I J : Band} {n : ℕ}

lemma shrinks (i : I ∈ A) (j : J ∈ A) (ne : I ≠ J) : (replace A I J).card < A.card := by
  have j' := mem_erase.mpr ⟨ne.symm,j⟩
  have p := card_pos.mpr (show (A.erase I).Nonempty from ⟨J,j'⟩)
  have h := card_insert_le (hull I J) ((A.erase I).erase J)
  rw [card_erase_of_mem j',card_erase_of_mem i] at h
  rw [card_erase_of_mem i] at p
  unfold replace
  omega

theorem terminates (A : Family) : ∃ B n, Steps A B n := by
  suffices ∀ k, ∀ C : Family, C.card ≤ k → ∃ B n, Steps C B n from this _ A le_rfl
  intro k
  induction k with
  | zero =>
    intro C l
    have z := card_eq_zero.mp (Nat.eq_zero_of_le_zero l)
    exact ⟨C,0,.endAt (by simp [z,Separate])⟩
  | succ k ih =>
    intro C l
    by_cases d : Separate C
    · exact ⟨C,0,.endAt d⟩
    unfold Separate at d
    push_neg at d
    obtain ⟨I,i,J,j,c,ne⟩ := d
    obtain ⟨B,n,r⟩ := ih (replace C I J) (by have := shrinks i j ne; omega)
    exact ⟨B,n+1,.step i j ne c r⟩

theorem normalized (s : Steps A B n) (v : Valid A) :
    Separate B ∧ Valid B ∧ B.card+n ≤ A.card ∧ ∀ x, Hits B x ↔ Hits A x := by
  induction s with
  | endAt done => exact ⟨done,v,by omega,fun _ => Iff.rfl⟩
  | @step A B I J n i j ne cross _ ih =>
    have w : Valid (replace A I J) := by
      intro L m
      rcases mem_insert.mp m with rfl|m
      · obtain ⟨x,h,_⟩ := id cross
        exact good_of_mem ((union_iff (I:=I) (J:=J) cross x).mpr (.inl h))
      · exact v _ (mem_of_mem_erase (mem_of_mem_erase m))
    obtain ⟨d,g,k,r⟩ := ih w
    refine ⟨d,g,by have := shrinks i j ne; omega,?_⟩
    intro x
    rw [r]
    constructor
    · rintro ⟨L,m,h⟩
      rcases mem_insert.mp m with rfl|m
      · rcases (union_iff cross x).mp h with a|a
        · exact ⟨_,i,a⟩
        · exact ⟨_,j,a⟩
      · exact ⟨L,mem_of_mem_erase (mem_of_mem_erase m),h⟩
    · rintro ⟨L,m,h⟩
      by_cases a : L = I
      · subst L; exact ⟨_,mem_insert_self _ _,(union_iff cross x).mpr (.inl h)⟩
      by_cases b : L = J
      · subst L; exact ⟨_,mem_insert_self _ _,(union_iff cross x).mpr (.inr h)⟩
      exact ⟨L,mem_insert_of_mem (mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,m⟩⟩),h⟩

lemma left_mem (k : Good I) : Mem I I.l := ⟨le_rfl,k⟩

lemma earlier (v : Valid B) (d : Separate B) (i : I ∈ B) (j : J ∈ B) (lt : J.l < I.l) :
    ¬J.ray ∧ J.u < I.l := by
  have fail : ¬ (J.ray ∨ I.l ≤ J.u) := by
    intro h
    have eq := d I i J j ⟨I.l,left_mem (v I i),lt.le,h⟩
    exact lt.ne (congrArg Band.l eq.symm)
  exact ⟨fun h => fail (.inl h),lt_of_not_ge (fun h => fail (.inr h))⟩

lemma canonical {f : ℝ → ℕ} {M c : ℕ} (hc : c < M) (v : Valid B) (d : Separate B)
    (rep : ∀ x, f x ≤ c ↔ Hits B x) (i : I ∈ B) : Start f M (c,I.l) := by
  refine ⟨hc,I.pos,(rep I.l).mpr ⟨I,i,left_mem (v I i)⟩,?_⟩
  intro u _ j
  change I.l ≤ u
  by_contra! lt
  change Joins f c I.l u at j
  have segment (x : ℝ) (a : u ≤ x) (b : x ≤ I.l) : Hits B x :=
    (rep x).mp (j x ((min_le_right _ _).trans a) (b.trans (le_max_left _ _)))
  obtain ⟨U,m,r,h⟩ := segment u le_rfl lt.le
  let L := B.filter (fun k => k.l < I.l)
  have mem : U ∈ L := mem_filter.mpr ⟨m,r.trans_lt lt⟩
  obtain ⟨Z,z,top⟩ := exists_max_image L Band.u ⟨U,mem⟩
  have up : u ≤ Z.u := (h.resolve_left (earlier v d i m (r.trans_lt lt)).1).trans (top U mem)
  have below := (earlier v d i (mem_filter.mp z).1 (mem_filter.mp z).2).2
  obtain ⟨W,w,l,k⟩ := segment ((Z.u+I.l)/2) (by linarith) (by linarith)
  have e : W.l < I.l := by linarith
  have p := k.resolve_left (earlier v d i w e).1
  have q := top W (mem_filter.mpr ⟨w,e⟩)
  linarith

theorem rows {f : ℝ → ℕ} {M c : ℕ} {F : Finset Row}
    (tab : Table f M F) (hc : c < M) (s : Steps A B n) (valid : Valid A)
    (rep : ∀ x, f x ≤ c ↔ Hits A x) :
    B.card = (F.filter (fun p => p.1 = c)).card ∧ B.card+n ≤ A.card := by
  obtain ⟨d,v,sz,eq⟩ := normalized s valid
  have h (x : ℝ) := (rep x).trans (eq x).symm
  let label := fun I : Band => (c,I.l)
  have same : B.image label = F.filter (fun p => p.1 = c) := by
    ext p
    constructor
    · intro a
      obtain ⟨U,m,rfl⟩ := mem_image.mp a
      exact mem_filter.mpr ⟨start_mem tab (canonical hc v d h m),rfl⟩
    · intro a
      obtain ⟨m,e⟩ := mem_filter.mp a
      subst c
      obtain ⟨_,_,k,t⟩ := tab.valid p m
      obtain ⟨U,u,l,r⟩ := (h p.2).mp k
      have j : Joins f p.1 p.2 U.l := by
        intro x lo up
        rw [min_eq_right l] at lo
        rw [max_eq_left l] at up
        exact (h x).mpr ⟨U,u,lo,r.imp_right (up.trans ·)⟩
      exact mem_image.mpr ⟨U,u,Prod.ext rfl (le_antisymm l (t _ U.pos j))⟩
  refine ⟨?_,sz⟩
  rw [← same]
  symm
  apply card_image_iff.mpr
  intro U m W w e
  have k : U.l = W.l := congrArg Prod.snd e
  exact d U m W w ⟨U.l,left_mem (v U m),by rw [k]; exact left_mem (v W w)⟩

end Gilbert.MergeIntervals
#print axioms Gilbert.MergeIntervals.terminates
#print axioms Gilbert.MergeIntervals.rows
