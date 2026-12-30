import IntervalCharge

/-! Cardinality bounds for the interval DP over nonnegative real distances.
Each table row is (budget, left endpoint). No discretization is assumed. -/
namespace Gilbert.IntervalCharge
open Finset
abbrev Row := ℕ × ℝ

def Start (f : ℝ → ℕ) (M : ℕ) (p : Row) : Prop :=
  p.1 < M ∧ 0 ≤ p.2 ∧ f p.2 ≤ p.1 ∧
  ∀ u, 0 ≤ u → Joins f p.1 p.2 u → p.2 ≤ u

structure Table (f : ℝ → ℕ) (M : ℕ) (F : Finset Row) : Prop where
  valid : ∀ p ∈ F, Start f M p
  covers : ∀ a, a < M → ∀ t, 0 ≤ t → f t ≤ a →
    ∃ u, (a,u) ∈ F ∧ Joins f a u t

variable {f g h : ℝ → ℕ} {M : ℕ} {F G H : Finset Row}

lemma join_symm {a u v} (j : Joins f a u v) : Joins f a v u := by
  unfold Joins at *
  rwa [min_comm, max_comm]

lemma join_trans {a u v w} (j : Joins f a u v) (k : Joins f a v w) :
    Joins f a u w := by
  intro t ht ht'
  rcases le_total t v with l|l
  · rcases (min_le_iff.mp ht) with hu|hw
    · exact j t ((min_le_left _ _).trans hu) (l.trans (le_max_right _ _))
    · exact k t ((min_le_right _ _).trans hw) (l.trans (le_max_left _ _))
  · rcases (le_max_iff.mp ht') with hu|hw
    · exact j t ((min_le_right _ _).trans l) (hu.trans (le_max_left _ _))
    · exact k t ((min_le_left _ _).trans l) (hw.trans (le_max_right _ _))

lemma start_mem (T : Table f M F) {p : Row} (s : Start f M p) : p ∈ F := by
  obtain ⟨u,hu,j⟩ := T.covers p.1 s.1 p.2 s.2.1 s.2.2.1
  have v := T.valid _ hu
  have e : u = p.2 := le_antisymm (v.2.2.2 _ s.2.1 j) (s.2.2.2 _ v.2.1 (join_symm j))
  rw [e] at hu
  exact hu

/-- Charge every parent row to one of the child rows. -/
lemma count_by_charge (rel : Row → Row ⊕ Row → Prop)
    (ex : ∀ p ∈ H, ∃ q ∈ F.disjSum G, rel p q)
    (uniq : ∀ p ∈ H, ∀ p' ∈ H, ∀ q, rel p q → rel p' q → p = p') :
    H.card ≤ F.card + G.card := by
  classical
  have E : ∀ p : ↥H, ∃ q : ↥(F.disjSum G), rel p.val q.val := by
    intro p
    obtain ⟨q,m,r⟩ := ex _ p.property
    exact ⟨⟨q,m⟩,r⟩
  choose φ e using E
  have inj : Function.Injective φ := by
    intro p p' eq
    have v := e p
    rw [eq] at v
    exact Subtype.ext (uniq _ p.property _ p'.property _ v (e p'))
  simpa using Fintype.card_le_of_injective φ inj

/-- First budget permitting continuation strictly left from x, capped at M. -/
noncomputable def leftCost (f : ℝ → ℕ) (M : ℕ) (x : ℝ) : ℕ := by
  classical
  exact Nat.find (show ∃ i, i = M ∨ ∃ u, 0 ≤ u ∧ u < x ∧ Joins f i x u from ⟨M,.inl rfl⟩)

lemma left_spec (x : ℝ) (b : ℕ) (hb : b < M) :
    leftCost f M x ≤ b ↔ ∃ u, 0 ≤ u ∧ u < x ∧ Joins f b x u := by
  classical
  unfold leftCost
  constructor
  · intro le
    have spec := Nat.find_spec (show ∃ i, i = M ∨ ∃ u, 0 ≤ u ∧ u < x ∧ Joins f i x u from ⟨M,.inl rfl⟩)
    rcases spec with hM|⟨u,h0,lt,j⟩
    · exact False.elim (hb.not_ge (hM ▸ le))
    · exact ⟨u,h0,lt,fun t v w => (j t v w).trans le⟩
  · intro hyp
    exact Nat.find_min' _ (Or.inr hyp)

theorem parallel_count (TF : Table f M F) (TG : Table g M G)
    (TH : Table h M H) (rule : ∀ x, h x = min M (f x + g x)) :
    H.card ≤ F.card + G.card := by
  classical
  let rel : Row → Row ⊕ Row → Prop := fun p q =>
    match q with
    | .inl r => p.2 = r.2 ∧ p.1 = r.1 + g r.2
    | .inr r => p.2 = r.2 ∧ p.1 = leftCost f M r.2 + r.1
  apply count_by_charge rel
  · rintro ⟨c,x⟩ hp
    obtain ⟨hc,hx,hh,hl⟩ := TH.valid _ hp
    change c < M at hc
    change h x ≤ c at hh
    rw [rule] at hh
    have sum : f x + g x ≤ c := by omega
    let i := leftCost f M x
    by_cases hi : i ≤ c - g x
    · have im : i < M := by omega
      obtain ⟨u,u0,ux,ju⟩ := (left_spec x i im (f:=f)).mp le_rfl
      have ss : Start g M (c-i,x) := by
        refine ⟨show c-i < M by omega,hx,show g x ≤ c-i by omega,?_⟩
        intro v v0 jv
        change x ≤ v
        by_contra! vx
        have jt : Joins h c x (max u v) := by
          intro t l r
          rw [min_eq_right (max_le ux.le vx.le)] at l
          rw [max_eq_left (max_le ux.le vx.le)] at r
          have f1 := ju t ((min_le_right _ _).trans ((le_max_left _ _).trans l))
            (r.trans (le_max_left _ _))
          have g1 : g t ≤ c-i := jv t ((min_le_right _ _).trans ((le_max_right _ _).trans l))
            (r.trans (le_max_left _ _))
          rw [rule]
          omega
        exact (max_lt ux vx).not_ge (hl _ (u0.trans (le_max_left _ _)) jt)
      exact ⟨.inr (c-i,x),inr_mem_disjSum.mpr (start_mem TG ss),rfl,
        show c = i + (c-i) by omega⟩
    · have ss : Start f M (c-g x,x) := by
        refine ⟨show c-g x < M by omega,hx,show f x ≤ c-g x by omega,?_⟩
        intro u u0 j
        exact le_of_not_gt fun lt => hi ((left_spec x _ (by omega : c-g x < M)).mpr ⟨u,u0,lt,j⟩)
      exact ⟨.inl (c-g x,x),inl_mem_disjSum.mpr (start_mem TF ss),rfl,
        show c = c-g x + g x by omega⟩
  · intro p _ q _ r a b
    cases r <;> simp only [rel] at a b <;> exact Prod.ext (a.2.trans b.2.symm) (a.1.trans b.1.symm)


open Finset

def region (h : ℝ → ℕ) (p : Row) : Set ℝ :=
  {t | 0 ≤ t ∧ Joins h p.1 p.2 t}

lemma region_self {p : Row} (s : Start h M p) : p.2 ∈ region h p := by
  refine ⟨s.2.1,?_⟩
  intro t a b
  rw [min_self] at a
  rw [max_self] at b
  rw [le_antisymm b a]
  exact s.2.2.1

def Assigned (f g h : ℝ → ℕ) (p r : Row) : Prop :=
  ∃ t : Ticket f g h, t.c = p.1 ∧ t.C = region h p ∧ t.a = r.1 ∧ Joins f r.1 r.2 t.x

lemma charge_unique {p q r : Row} (s : Start h M p) (v : Start h M q)
    (rule : ∀ x y z, Tri x y z → h z ≤ f x + g y)
    (e : Assigned f g h p r) (d : Assigned f g h q r) : p = q := by
  obtain ⟨a,ac,ar,aa,aj⟩ := e
  obtain ⟨b,bc,br,ba,bj⟩ := d
  obtain ⟨ec,w,wa,wb⟩ := collision a b rule (aa.trans ba.symm)
    (by rw [aa]; exact join_trans (join_symm aj) bj)
  have eq : p.1 = q.1 := ac.symm.trans (ec.trans bc)
  rw [ar] at wa
  rw [br] at wb
  have j : Joins h p.1 p.2 q.2 :=
    join_trans wa.2 (join_symm (by rw [eq]; exact wb.2))
  exact Prod.ext eq (le_antisymm (s.2.2.2 _ v.2.1 j)
    (v.2.2.2 _ s.2.1 (by rw [← eq]; exact join_symm j)))

lemma make_charge (TF : Table f M F) {p : Row} (s : Start h M p)
    {x y z : ℝ} (dom : y ≤ x) (tri : Tri x y z) (mem : z ∈ region h p)
    (ok : f x + g y ≤ p.1)
    (best : ∀ u v t, t ∈ region h p → Tri u v t → f x + g y ≤ f u + g v) :
    ∃ r ∈ F, Assigned f g h p r := by
  let T : Ticket f g h := {
    c := p.1, x := x, y := y, z := z, C := region h p
    dom := dom, triangle := tri, mem := mem, feasible := ok, least := best
    connected := fun _ a _ b => join_trans (join_symm a.2) b.2
    closed := fun _ a _ v0 j => ⟨v0,join_trans a.2 j⟩ }
  have et : T.a = p.1 - g y := rfl
  obtain ⟨u,hu,j⟩ := TF.covers T.a ((et.le.trans (Nat.sub_le _ _)).trans_lt s.1)
    x tri.1 (by rw [et]; omega)
  exact ⟨_,hu,T,rfl,rfl,rfl,j⟩

lemma tri_swap {x y z : ℝ} (t : Tri x y z) : Tri y x z := by
  obtain ⟨a,b,c,d,e,i⟩ := t
  exact ⟨b,a,c,e,d,by rwa [add_comm]⟩

/-- Full series count, including choice of the least witness and both
orientations. The two hypotheses on h state exactly the two directions of
the series rule at feasible budgets. -/
theorem series_count (TF : Table f M F) (TG : Table g M G) (TH : Table h M H)
    (rule : ∀ x y z, Tri x y z → h z ≤ f x + g y)
    (realize : ∀ z, 0 ≤ z → h z < M → ∃ x y, Tri x y z ∧ f x + g y ≤ h z) :
    H.card ≤ F.card + G.card := by
  classical
  let rel : Row → Row ⊕ Row → Prop := fun p r =>
    match r with
    | .inl u => Assigned f g h p u
    | .inr u => Assigned g f h p u
  apply count_by_charge rel
  · intro p hp
    have s := TH.valid p hp
    obtain ⟨u,v,tri,hu⟩ := realize _ s.2.1 (s.2.2.1.trans_lt s.1)
    let P := fun n => ∃ x y z, z ∈ region h p ∧ Tri x y z ∧ f x + g y = n
    have ex : ∃ n, P n := ⟨_,u,v,p.2,region_self s,tri,rfl⟩
    obtain ⟨x,y,z,m,t,e⟩ := Nat.find_spec ex
    have best : ∀ a b c, c ∈ region h p → Tri a b c → f x + g y ≤ f a + g b := by
      intro a b c mc tc
      rw [e]
      exact Nat.find_min' ex ⟨a,b,c,mc,tc,rfl⟩
    have ok := (best _ _ _ (region_self s) tri).trans (hu.trans s.2.2.1)
    rcases le_total y x with l|l
    · obtain ⟨r,mr,a⟩ := make_charge TF s l t m ok best
      exact ⟨.inl r,inl_mem_disjSum.mpr mr,a⟩
    · have ok' : g y + f x ≤ p.1 := by rwa [add_comm]
      have best' : ∀ a b c, c ∈ region h p → Tri a b c → g y + f x ≤ g a + f b := by
        intro a b c mc tc
        rw [add_comm,add_comm (g a)]
        exact best b a c mc (tri_swap tc)
      obtain ⟨r,mr,a⟩ := make_charge TG s l (tri_swap t) m ok' best'
      exact ⟨.inr r,inr_mem_disjSum.mpr mr,a⟩
  · intro p hp q hq r a b
    cases r with
    | inl r => exact charge_unique (TH.valid p hp) (TH.valid q hq) rule a b
    | inr r =>
      have rev : ∀ x y z, Tri x y z → h z ≤ g x + f y := by
        intro x y z t
        rw [add_comm]
        exact rule y x z (tri_swap t)
      exact charge_unique (TH.valid p hp) (TH.valid q hq) rev a b

/-- Realize the finite interval endpoints and recover child distances. -/
theorem endpoints {a b u v z : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hab : a ≤ b) (huv : u ≤ v) :
    (0 ≤ z ∧ a-v ≤ z ∧ u-b ≤ z ∧ z ≤ b+v) ↔
      ∃ x y, a ≤ x ∧ x ≤ b ∧ u ≤ y ∧ y ≤ v ∧ Tri x y z := by
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    let x := max a (max (z-v) (u-z))
    have xa : a ≤ x := le_max_left _ _
    have x1 : z-v ≤ x := (le_max_left _ _).trans (le_max_right _ _)
    have x2 : u-z ≤ x := (le_max_right _ _).trans (le_max_right _ _)
    have xb : x ≤ b := max_le hab (max_le (by linarith) (by linarith))
    have x3 : x ≤ z+v := max_le (by linarith) (max_le (by linarith) (by linarith))
    let y := max u (max (x-z) (z-x))
    have yu : u ≤ y := le_max_left _ _
    have y1 : x-z ≤ y := (le_max_left _ _).trans (le_max_right _ _)
    have y2 : z-x ≤ y := (le_max_right _ _).trans (le_max_right _ _)
    have yv : y ≤ v := max_le huv (max_le (by linarith) (by linarith))
    have y3 : y ≤ x+z := max_le (by linarith) (max_le (by linarith) (by linarith))
    exact ⟨x,y,xa,xb,yu,yv,ha.trans xa,hu.trans yu,h0,by linarith,y3,by linarith⟩
  · rintro ⟨x,y,a1,b1,u1,v1,_,_,z0,h1,h2,h3⟩
    exact ⟨z0,by linarith,by linarith,by linarith⟩


end Gilbert.IntervalCharge
#print axioms Gilbert.IntervalCharge.parallel_count

#print axioms Gilbert.IntervalCharge.series_count
#print axioms Gilbert.IntervalCharge.endpoints
