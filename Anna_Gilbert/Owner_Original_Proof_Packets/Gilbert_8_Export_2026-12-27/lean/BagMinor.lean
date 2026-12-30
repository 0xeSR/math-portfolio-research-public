import BagOrder

/-! Q3. An arbitrary vertex of degree at most two may be suppressed.
Contraction is performed directly on parent-ordered bags. -/
namespace Gilbert.BagMinor
open Gilbert.BagOrder Gilbert.WidthTwo Finset
variable {V : Type*} [DecidableEq V] {L : Finset (Finset V)}
  {S K : Finset V} {A : Finset (Sym2 V)} {x y : V}

def Width (S : Finset V) (A : Finset (Sym2 V)) :=
  ∃ L, Ordered L ∧ vertices L = S ∧ A ⊆ edges L

lemma pair_mem : s(x,y) ∈ pairs K ↔ x ∈ K ∧ y ∈ K ∧ x ≠ y := by
  rw [pair_iff]
  constructor
  · rintro ⟨a,p,b,q,d,e⟩
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨p,q,d⟩
    · exact ⟨q,p,d.symm⟩
  · exact fun ⟨p,q,d⟩ => ⟨x,p,y,q,d,rfl⟩

lemma edge_iff : s(x,y) ∈ edges L ↔ ∃ K ∈ L, x ∈ K ∧ y ∈ K ∧ x ≠ y := by
  simp only [edges,mem_biUnion,pair_mem]

lemma vm : x ∈ vertices L ↔ ∃ K ∈ L, x ∈ K := by simp [vertices]

lemma verts_insert : vertices (insert K L) = K ∪ vertices L := by simp [vertices]

lemma support (w : Width S A) (e : s(x,y) ∈ A) : x ∈ S ∧ y ∈ S ∧ x ≠ y := by
  obtain ⟨L,_,rfl,h⟩ := w
  obtain ⟨B,m,p,q,d⟩ := edge_iff.mp (h e)
  exact ⟨vm.mpr ⟨B,m,p⟩,vm.mpr ⟨B,m,q⟩,d⟩

lemma parent_lift {K : Finset V} (ord : Ordered L) (sz : K.card ≤ 3)
    (p : ∀ a ∈ K ∩ vertices L, ∃ P ∈ L, K ∩ vertices L ⊆ P) :
    Ordered (insert K L) := by
  apply Ordered.next ord _ sz
  rcases (K ∩ vertices L).eq_empty_or_nonempty with h|⟨a,h⟩
  · exact .inl h
  · exact .inr (p a h)

lemma forget_verts (z : V) :
    vertices (L.image (fun B => B.erase z)) = (vertices L).erase z := by
  ext a
  simp only [vm,mem_image,mem_erase]
  constructor
  · rintro ⟨_,⟨B,m,rfl⟩,t⟩; obtain ⟨d,h⟩ := mem_erase.mp t
    exact ⟨d,B,m,h⟩
  · rintro ⟨d,B,m,h⟩
    exact ⟨_,⟨B,m,rfl⟩,mem_erase.mpr ⟨d,h⟩⟩

lemma forget (ord : Ordered L) (z : V) : Ordered (L.image (fun B => B.erase z)) := by
  induction ord with
  | empty => simpa using (Ordered.empty (V:=V))
  | @next L _ K sz parent ih =>
    rw [image_insert]
    apply parent_lift ih ((card_le_card (erase_subset _ _)).trans sz)
    rw [forget_verts]
    have sub : K.erase z ∩ (vertices L).erase z ⊆ K ∩ vertices L :=
      inter_subset_inter (erase_subset _ _) (erase_subset _ _)
    intro a ha
    rcases parent with p|⟨P,m,t⟩
    · have := sub ha; simp [p] at this
    · exact ⟨_,mem_image_of_mem _ m,fun i h =>
        mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp h).1).1,t (sub h)⟩⟩

def collapse (z b v : V) := if v = z then b else v
def Together (L : Finset (Finset V)) (z b : V) :=
  z ∈ vertices L → b ∈ vertices L → ∃ K ∈ L, z ∈ K ∧ b ∈ K

lemma image_verts (f : V → V) :
    vertices (L.image (fun B => B.image f)) = (vertices L).image f := by
  ext a
  simp only [vm,mem_image]
  constructor
  · rintro ⟨_,⟨B,m,rfl⟩,t⟩; obtain ⟨i,h,rfl⟩ := mem_image.mp t
    exact ⟨i,⟨B,m,h⟩,rfl⟩
  · rintro ⟨i,⟨B,m,h⟩,rfl⟩
    exact ⟨_,⟨B,m,rfl⟩,mem_image_of_mem _ h⟩

lemma contract (ord : Ordered L) (z b : V) (close : Together L z b) :
    Ordered (L.image (fun B => B.image (collapse z b))) := by
  induction ord with
  | empty => simpa using (Ordered.empty (V:=V))
  | @next L old K sz parent ih =>
    unfold Together at close
    rw [verts_insert] at close
    have back : ∀ i ∈ K ∩ vertices L, ∃ P ∈ L, K ∩ vertices L ⊆ P := by
      intro i hi
      exact parent.resolve_left (ne_empty_of_mem hi)
    have prior : Together L z b := by
      intro a c
      obtain ⟨P,m,u,v⟩ := close (mem_union_right _ a) (mem_union_right _ c)
      rcases mem_insert.mp m with rfl|m
      · obtain ⟨B,h,t⟩ := back z (mem_inter.mpr ⟨u,a⟩)
        exact ⟨B,h,t (mem_inter.mpr ⟨u,a⟩),t (mem_inter.mpr ⟨v,c⟩)⟩
      · exact ⟨P,m,u,v⟩
    rw [image_insert]
    apply parent_lift (ih prior) (card_image_le.trans sz)
    rw [image_verts]
    let f := collapse z b
    have shared (a : V) (u : a ∈ K) (v : a ∈ vertices L) :
        f a ∈ (K ∩ vertices L).image f := mem_image_of_mem _ (mem_inter.mpr ⟨u,v⟩)
    have across (u : z ∈ K) (v : b ∈ vertices L) : b ∈ (K ∩ vertices L).image f := by
      obtain ⟨P,m,p,q⟩ := close (mem_union_left _ u) (mem_union_right _ v)
      rcases mem_insert.mp m with rfl|m
      · simpa [f,collapse] using shared b q v
      · simpa [f,collapse] using shared z u (vm.mpr ⟨P,m,p⟩)
    have rev (u : b ∈ K) (v : z ∈ vertices L) : b ∈ (K ∩ vertices L).image f := by
      obtain ⟨P,m,p,q⟩ := close (mem_union_right _ v) (mem_union_left _ u)
      rcases mem_insert.mp m with rfl|m
      · simpa [f,collapse] using shared z p v
      · simpa [f,collapse] using shared b u (vm.mpr ⟨P,m,q⟩)
    have sub : K.image f ∩ (vertices L).image f ⊆ (K ∩ vertices L).image f := by
      intro i h
      obtain ⟨l,r⟩ := mem_inter.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp l
      obtain ⟨y,hy,e⟩ := mem_image.mp r
      by_cases a : x=z
      · subst x
        by_cases c : y=z
        · subst y; exact shared z hx hy
        · simp [f,collapse,c] at e; subst y; simpa [f,collapse] using across hx hy
      by_cases c : y=z
      · subst y; simp [f,collapse,a] at e; subst x; simpa [f,collapse] using rev hx hy
      simp [f,collapse,a,c] at e
      subst y; exact shared x hx hy
    intro i h
    obtain ⟨j,hj,_⟩ := mem_image.mp (sub h)
    obtain ⟨P,m,t⟩ := back j hj
    exact ⟨_,mem_image_of_mem _ m,sub.trans (image_subset_image t)⟩

def nbr (S : Finset V) (A : Finset (Sym2 V)) (z : V) :=
  (S.erase z).filter (fun x => s(x,z) ∈ A)

def suppress (S : Finset V) (A : Finset (Sym2 V)) (z : V) :=
  (A ∩ pairs (S.erase z)) ∪ pairs (nbr S A z)

lemma survives (w : Width S A) (z : V) (low : (nbr S A z).card ≤ 2) :
    Width (S.erase z) (suppress S A z) := by
  obtain ⟨L,o,rfl,h⟩ := w
  by_cases two : (nbr (vertices L) A z).card = 2
  · obtain ⟨a,b,d,e⟩ := card_eq_two.mp two
    have n (v : V) (m : v ∈ ({a,b} : Finset V)) :
        (v ≠ z ∧ v ∈ vertices L) ∧ s(v,z) ∈ A := by
      rw [← e] at m
      obtain ⟨t,r⟩ := mem_filter.mp m
      exact ⟨mem_erase.mp t,r⟩
    obtain ⟨⟨az,va⟩,ea⟩ := n a (by simp)
    obtain ⟨⟨bz,_⟩,eb⟩ := n b (by simp)
    obtain ⟨P,m,p,q,_⟩ := edge_iff.mp (h ea)
    let f := collapse z a
    have fix (x : V) (r : x ≠ z) : f x = x := if_neg r
    have y : f z = a := if_pos rfl
    have cv : (vertices L).image f = (vertices L).erase z := by
      ext t
      constructor
      · intro u
        obtain ⟨i,l,rfl⟩ := mem_image.mp u
        by_cases s : i=z
        · rw [s,y]; exact mem_erase.mpr ⟨az,va⟩
        · rw [fix i s]; exact mem_erase.mpr ⟨s,l⟩
      · intro u
        obtain ⟨r,l⟩ := mem_erase.mp u
        exact mem_image.mpr ⟨t,l,fix t r⟩
    refine ⟨L.image (fun B => B.image f),contract o z a (fun _ _ => ⟨P,m,q,p⟩),
      (image_verts f).trans cv,?_⟩
    have addEdge (x y : V) (l : s(x,y) ∈ A) (ne : f x ≠ f y) :
        s(f x,f y) ∈ edges (L.image (fun B => B.image f)) := by
      obtain ⟨B,k,r,s,_⟩ := edge_iff.mp (h l)
      exact edge_iff.mpr ⟨_,mem_image_of_mem _ k,mem_image_of_mem _ r,mem_image_of_mem _ s,ne⟩
    intro t ht
    rcases mem_union.mp ht with u|u
    · obtain ⟨l,r⟩ := mem_inter.mp u
      obtain ⟨x,i,v,j,ne,rfl⟩ := pair_iff.mp r
      have X := fix x (mem_erase.mp i).1
      have Y := fix v (mem_erase.mp j).1
      simpa only [X,Y] using addEdge x v l (by rwa [X,Y])
    · rw [e] at u
      have g : t = s(b,a) := by
        obtain ⟨x,i,v,j,ne,rfl⟩ := pair_iff.mp u
        simp only [mem_insert,mem_singleton] at i j
        rw [Sym2.eq_iff]; grind
      rw [g]
      simpa only [fix b bz,y] using addEdge b z eb (by rw [fix b bz,y]; exact d.symm)
  · refine ⟨_,forget o z,forget_verts z,?_⟩
    intro t ht
    rcases mem_union.mp ht with u|u
    · obtain ⟨l,r⟩ := mem_inter.mp u
      obtain ⟨x,i,v,j,ne,rfl⟩ := pair_iff.mp r
      obtain ⟨B,k,a,b,_⟩ := edge_iff.mp (h l)
      exact edge_iff.mpr ⟨_,mem_image_of_mem _ k,mem_erase.mpr ⟨(mem_erase.mp i).1,a⟩,
        mem_erase.mpr ⟨(mem_erase.mp j).1,b⟩,ne⟩
    · obtain ⟨x,i,v,j,ne,_⟩ := pair_iff.mp u
      have l := card_le_card (show ({x,v} : Finset V) ⊆ nbr (vertices L) A z from
        insert_subset i (singleton_subset_iff.mpr j))
      simp [ne] at l; omega

theorem low_vertex (w : Width S A) (size : 2 < S.card) :
    ∃ z ∈ S, (nbr S A z).card ≤ 2 := by
  obtain ⟨L,o,rfl,h⟩ := w
  rcases eliminate o with ⟨k,_⟩|k
  · omega
  have u := weaken k h
  generalize vertices L = R at u size ⊢
  cases u with
  | base ne _ => simp [ne] at size
  | @step T B _ z N prior f sub small _ edges =>
    obtain ⟨C,x,y,n,t,b,_⟩ := completion prior
    refine ⟨z,mem_insert_self _ _,le_trans (card_le_card ?_) small⟩
    intro a m
    obtain ⟨l,r⟩ := mem_filter.mp m
    rcases edges _ r with e|⟨v,i,eq⟩
    · exact (f (inside t (b e)).2.1).elim
    · have d := (mem_erase.mp l).1
      rw [Sym2.eq_iff] at eq
      grind

end Gilbert.BagMinor
#print axioms Gilbert.BagMinor.survives
#print axioms Gilbert.BagMinor.low_vertex
