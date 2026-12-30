import IntervalCount
/-! Closed interval families with genuine infinite rays. Turn a finite
union for each layer into the canonical table of component starts. -/
namespace Gilbert.IntervalExistence
open Gilbert.IntervalCharge Finset

structure Band where
  l : ℝ
  u : ℝ
  ray : Prop
  pos : 0 ≤ l

def Mem (I : Band) (x : ℝ) : Prop := I.l ≤ x ∧ (I.ray ∨ x ≤ I.u)
def Good (I : Band) : Prop := I.ray ∨ I.l ≤ I.u

lemma good_of_mem {I : Band} {x : ℝ} (h : Mem I x) : Good I :=
  h.2.imp_right (fun a => h.1.trans a)

def Shape (P : ℝ → Prop) : Prop :=
  ∃ B : Finset Band, ∀ x, P x ↔ ∃ i ∈ B, Mem i x

lemma one (I : Band) : Shape (Mem I) := by
  classical
  exact ⟨{I},by simp⟩

lemma transport {P Q : ℝ → Prop} (s : Shape P) (eq : ∀ t, Q t ↔ P t) : Shape Q := by
  obtain ⟨B,h⟩ := s
  exact ⟨B,fun x => (eq x).trans (h x)⟩

lemma family {ι : Type} (A : Finset ι) (P : ι → ℝ → Prop)
    (s : ∀ i ∈ A, Shape (P i)) : Shape (fun x => ∃ i ∈ A, P i x) := by
  classical
  have ex : ∀ i, ∃ B : Finset Band, i ∈ A → ∀ x, P i x ↔ ∃ j ∈ B, Mem j x := by
    intro i
    by_cases h : i ∈ A
    · obtain ⟨B,k⟩ := s i h
      exact ⟨B,fun _ => k⟩
    · exact ⟨∅,fun a => (h a).elim⟩
  choose B spec using ex
  refine ⟨A.biUnion B,?_⟩
  intro x
  constructor
  · rintro ⟨i,hi,hx⟩
    obtain ⟨j,hj,m⟩ := (spec i hi x).mp hx
    exact ⟨j,mem_biUnion.mpr ⟨i,hi,hj⟩,m⟩
  · rintro ⟨j,hj,m⟩
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hj
    exact ⟨i,hi,(spec i hi x).mpr ⟨j,h,m⟩⟩

lemma intersect {P Q : ℝ → Prop} (p : Shape P) (q : Shape Q) :
    Shape (fun z => P z ∧ Q z) := by
  classical
  obtain ⟨A,a⟩ := p
  obtain ⟨B,b⟩ := q
  have both : ∀ i j : Band, Shape (fun z => Mem i z ∧ Mem j z) := by
    intro i j
    let u := if i.ray then j.u else if j.ray then i.u else min i.u j.u
    apply transport (one ⟨max i.l j.l,u,i.ray ∧ j.ray,i.pos.trans (le_max_left _ _)⟩)
    intro x
    by_cases I : i.ray <;> by_cases J : j.ray <;>
      simp [Mem,u,I,J] <;> tauto
  apply transport (family A (fun i z => ∃ j ∈ B, Mem i z ∧ Mem j z)
    (fun i _ => family B (fun j z => Mem i z ∧ Mem j z) (fun j _ => both i j)))
  intro z
  rw [a,b]
  exact ⟨fun ⟨⟨i,hi,x⟩,⟨j,hj,y⟩⟩ => ⟨i,hi,j,hj,x,y⟩,
    fun ⟨i,hi,j,hj,x,y⟩ => ⟨⟨i,hi,x⟩,⟨j,hj,y⟩⟩⟩

open Classical in
noncomputable def star (i j : Band) : Band :=
  ⟨max 0 (max (if j.ray then 0 else i.l - j.u) (if i.ray then 0 else j.l - i.u)),
    i.u+j.u, i.ray ∨ j.ray, le_max_left _ _⟩

lemma star_iff (i j : Band) (gi : Good i) (gj : Good j) (t : ℝ) :
    Mem (star i j) t ↔ ∃ x y, Mem i x ∧ Mem j y ∧ Tri x y t := by
  classical
  constructor
  · rintro ⟨lo,hi⟩
    simp only [star,max_le_iff] at lo
    change (i.ray ∨ j.ray) ∨ t ≤ i.u+j.u at hi
    let m := max i.l (max j.l t)
    have mi : i.l ≤ m := le_max_left _ _
    have mj : j.l ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have mt : t ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    let b := if i.ray then m else i.u
    let v := if j.ray then m else j.u
    have ib : i.l ≤ b := by unfold Good at gi; unfold b; split <;> tauto
    have jv : j.l ≤ v := by unfold Good at gj; unfold v; split <;> tauto
    have h : 0 ≤ t ∧ i.l-v ≤ t ∧ j.l-b ≤ t ∧ t ≤ b+v := by
      have := i.pos
      have := j.pos
      by_cases I : i.ray <;> by_cases J : j.ray <;>
        simp [I,J,b,v] at lo hi ib jv ⊢ <;> constructor <;> first | linarith | (refine ⟨?_,?_,?_⟩ <;> linarith)
    obtain ⟨x,y,x1,x2,y1,y2,k⟩ := (endpoints i.pos j.pos ib jv).mp h
    refine ⟨x,y,⟨x1,?_⟩,⟨y1,?_⟩,k⟩
    · by_cases I : i.ray
      · exact Or.inl I
      · exact Or.inr (by simpa [b,I] using x2)
    · by_cases J : j.ray
      · exact Or.inl J
      · exact Or.inr (by simpa [v,J] using y2)
  · rintro ⟨x,y,⟨x1,x2⟩,⟨y1,y2⟩,_,_,t0,hx,hy,ht⟩
    simp only [Mem,star,max_le_iff]
    refine ⟨⟨t0,?_,?_⟩,?_⟩
    · split
      · exact t0
      · have := y2.resolve_left (by assumption); linarith
    · split
      · exact t0
      · have := x2.resolve_left (by assumption); linarith
    · rcases x2 with a|a
      · exact Or.inl (Or.inl a)
      rcases y2 with b|b
      · exact Or.inl (Or.inr b)
      exact Or.inr (by linarith)

lemma series {P Q : ℝ → Prop} (p : Shape P) (q : Shape Q) :
    Shape (fun z => ∃ x y, P x ∧ Q y ∧ Tri x y z) := by
  classical
  obtain ⟨A,a⟩ := p
  obtain ⟨B,b⟩ := q
  refine ⟨((A.filter Good) ×ˢ (B.filter Good)).image (fun ij => star ij.1 ij.2),?_⟩
  intro z
  constructor
  · rintro ⟨x,y,px,qy,h⟩
    obtain ⟨i,hi,ix⟩ := (a x).mp px
    obtain ⟨j,hj,jy⟩ := (b y).mp qy
    have m := good_of_mem ix
    have n := good_of_mem jy
    exact ⟨_,mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_filter.mpr ⟨hi,m⟩,
      mem_filter.mpr ⟨hj,n⟩⟩,rfl⟩,(star_iff i j m n z).mpr ⟨x,y,ix,jy,h⟩⟩
  · rintro ⟨k,hk,h⟩
    obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp hk
    obtain ⟨u,v⟩ := mem_product.mp ij
    obtain ⟨hi,m⟩ := mem_filter.mp u
    obtain ⟨hj,n⟩ := mem_filter.mp v
    obtain ⟨x,y,ix,jy,t⟩ := (star_iff i j m n z).mp h
    exact ⟨x,y,(a x).mpr ⟨i,hi,ix⟩,(b y).mpr ⟨j,hj,jy⟩,t⟩

lemma starts {M : ℕ} {f : ℝ → ℕ}
    (shape : ∀ a, a < M → Shape (fun x => f x ≤ a)) :
    ∃ F, Table f M F := by
  classical
  have layers : ∀ a, ∃ B : Finset Band, a < M → ∀ x, f x ≤ a ↔ ∃ i ∈ B, Mem i x := by
    intro a
    by_cases h : a < M
    · obtain ⟨B,t⟩ := shape a h
      exact ⟨B,fun _ => t⟩
    exact ⟨∅,fun t => (h t).elim⟩
  choose B hb using layers
  let S := (range M).biUnion (fun a => (B a).image (fun i => (a,i.l)))
  refine ⟨S.filter (Start f M),fun p h => (mem_filter.mp h).2,?_⟩
  intro a ha x _ hx
  have first : ∀ y, f y ≤ a → ∃ i ∈ B a, i.l ≤ y ∧ Joins f a i.l y := by
    intro y hy
    obtain ⟨i,hi,l,u⟩ := (hb a ha y).mp hy
    refine ⟨i,hi,l,?_⟩
    intro t lo up
    rw [min_eq_left l] at lo
    rw [max_eq_right l] at up
    exact (hb a ha t).mpr ⟨i,hi,lo,u.imp_right (up.trans ·)⟩
  let C := (B a).filter (fun i => Joins f a i.l x)
  obtain ⟨i,hi,_,j⟩ := first x hx
  obtain ⟨k,m,best⟩ := exists_min_image C Band.l ⟨i,mem_filter.mpr ⟨hi,j⟩⟩
  obtain ⟨hk,join⟩ := mem_filter.mp m
  refine ⟨k.l,mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,mem_range.mpr ha,
    mem_image.mpr ⟨k,hk,rfl⟩⟩,ha,k.pos,join _ (min_le_left _ _) (le_max_left _ _),?_⟩,join⟩
  intro y _ h
  obtain ⟨l,hl,le,t⟩ := first y (h _ (min_le_right _ _) (le_max_right _ _))
  exact (best l (mem_filter.mpr ⟨hl,join_trans t (join_trans (join_symm h) join)⟩)).trans le

end Gilbert.IntervalExistence
#print axioms Gilbert.IntervalExistence.starts
#print axioms Gilbert.IntervalExistence.star_iff
