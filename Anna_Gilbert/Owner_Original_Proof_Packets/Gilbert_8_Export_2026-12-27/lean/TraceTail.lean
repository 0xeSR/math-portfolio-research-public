import TraceBudget
namespace Gilbert.TraceTail
open Gilbert.TraceBudget Finset
open scoped Classical

variable {phase : ℕ → Fin 3} {meet : ℕ → Prop} {E F : Finset ℕ}

def dense (phase : ℕ → Fin 3) (meet : ℕ → Prop) (E : Finset ℕ) (u : ℕ) :=
  u ∈ E ∧ joint meet u ∧ ∃ t ∈ E, t < u ∧ phase t = phase u ∧ joint meet t

lemma tail (r : Rules phase meet F) (u : ℕ) (h : joint meet u)
    (last : ∀ i ∈ F, u < i → joint meet i → phase i ≠ phase u)
    (few : ∀ i ∈ F, ∀ j ∈ F, u < i → i < j → phase i = phase j → joint meet i →
      ¬ joint meet j) :
    (F.filter fun i => u < i).card ≤ 12 := by
  let G := F.filter fun i => u < i
  have inj : Set.InjOn (index phase meet) G := by
    intro i a j b eq
    obtain ⟨m,x⟩ := mem_filter.mp a
    obtain ⟨n,y⟩ := mem_filter.mp b
    rcases lt_trichotomy i j with l|l|l
    · obtain ⟨p,c,d⟩ := collide r m n l eq
      exact (few i m j n x l p c d).elim
    · exact l
    · obtain ⟨p,c,d⟩ := collide r n m l eq.symm
      exact (few j n i m y l p c d).elim
  have sub : G.image (index phase meet) ⊆ Ico 3 15 := by
    intro z hz
    obtain ⟨t,m,rfl⟩ := mem_image.mp hz
    obtain ⟨a,b⟩ := mem_filter.mp m
    rw [mem_Ico,index]
    have hi : kind phase meet t < 5 := by unfold kind; split_ifs <;> decide
    refine ⟨?_,by omega⟩
    by_cases e : phase t = phase u
    · have old : prior phase meet t := ⟨u,b.le,e.symm,h.1⟩
      have none : ¬meet (t+1) := by
        intro g
        have p := e.symm.trans (r.ordinary t a)
        exact last t a b ⟨r.common u t (t+1) b.le (by omega) p h.1 g,g⟩ e
      simp only [kind,if_neg none,if_pos old]
      split <;> omega
    · have := r.mono b.le; omega
  have k := card_le_card sub
  rw [card_image_of_injOn inj,Nat.card_Ico] at k
  exact k

theorem last_pair (a : Rules phase meet E) (b : Rules phase meet F)
    (sync : ∀ i, joint meet i → (i ∈ E ↔ i ∈ F)) (long : 15 < E.card) :
    ∃ u, dense phase meet E u ∧
      (E.filter fun i => u < i).card ≤ 12 ∧ (F.filter fun i => u < i).card ≤ 12 := by
  let D := E.filter (dense phase meet E)
  have ne : D.Nonempty := by
    by_contra empty
    apply long.not_ge
    apply fifteen a
    intro t m u n l p c d
    exact empty ⟨u,mem_filter.mpr ⟨n,n,d,t,m,l,p,c⟩⟩
  let u := D.max' ne
  obtain ⟨k,j,dt⟩ := (mem_filter.mp (D.max'_mem ne)).2
  have no (i) (m : i ∈ E) (l : u < i) (v : joint meet i)
      (q : ∃ t ∈ E, t < i ∧ phase t = phase i ∧ joint meet t) : False :=
    l.not_ge (D.le_max' i (mem_filter.mpr ⟨m,m,v,q⟩))
  refine ⟨u,⟨k,j,dt⟩,tail a u j ?_ ?_,tail b u j ?_ ?_⟩
  · exact fun i m l v p => no i m l v ⟨u,k,l,p.symm,j⟩
  · exact fun i m t n l g p v w => no t n (l.trans g) w ⟨i,m,g,p,v⟩
  · exact fun i m l v p => no i ((sync i v).mpr m) l v ⟨u,k,l,p.symm,j⟩
  · exact fun i m t n l g p v w => no t ((sync t w).mpr n) (l.trans g) w
      ⟨i,(sync i v).mpr m,g,p,v⟩

end Gilbert.TraceTail
#print axioms Gilbert.TraceTail.last_pair
