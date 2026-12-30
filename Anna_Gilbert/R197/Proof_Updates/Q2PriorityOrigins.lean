import Q2ActualExtrema
namespace GilbertQ2PriorityOrigins
open GilbertQ2JointReplay GilbertQ2ActualExpansion GilbertQ2ActualExtrema
set_option autoImplicit false
set_option maxHeartbeats 4000000

/- Relative birth/mark priority compared to the first shared switch.
   True denotes a fresh (at-or-after switch) origin. The coarsening
   of latest timestamps preserves priority of true over false. -/
def newD (l:Leaf) : Bool := l.1 != some 0 && l.1 != some 1
def newS (l:Leaf) : Bool := l.1 != some 3 && l.1 != some 4 && l.1 != some 5

structure Ranked where
  v:Int
  fresh:Bool
  deriving DecidableEq

def prefer (a b:Ranked) : Ranked :=
  if a.v<b.v then a else if b.v<a.v then b else ⟨a.v,a.fresh||b.fresh⟩

def plusRank (w:Int) (a:Ranked) : Ranked := ⟨w+a.v,a.fresh⟩

def rank (p:P) (f:Leaf→Bool) (l:Leaf) : Ranked := ⟨leafVal p l,f l⟩

def Rel (a b:Ranked) : Prop := a.v≤b.v ∧ (a.v=b.v→b.fresh=true→a.fresh=true)

theorem prefer_first (a b:Ranked) : Rel (prefer a b) a := by
  simp [prefer,Rel]
  split <;> rename_i h
  · simp
  · split <;> rename_i h'
    · constructor <;> omega
    · simp; exact Or.inl

theorem prefer_second (a b:Ranked) : Rel (prefer a b) b := by
  simp [prefer,Rel]
  split <;> rename_i h
  · constructor <;> omega
  · split <;> rename_i h'
    · simp
    · constructor
      · change a.v≤b.v
        omega
      · intro _ hb; simp [hb]

theorem rel_trans (a b c:Ranked) (h:Rel a b) (g:Rel b c) : Rel a c := by
  refine ⟨by have h1:=h.1;have g1:=g.1;omega,?_⟩
  intro eq hc
  have h1:=h.1
  have g1:=g.1
  exact h.2 (by omega) (g.2 (by omega) hc)

theorem plus_rel (w:Int) (a b:Ranked) (h:Rel a b) : Rel (plusRank w a) (plusRank w b) := by
  rcases h with ⟨h,g⟩
  simp only [Rel,plusRank]
  refine ⟨by omega,?_⟩
  intro he hf
  exact g (by omega) hf

def select (p:P) (f:Leaf→Bool) : Expr→Ranked
  | .initial i => rank p f (some i,0)
  | .const v => rank p f (none,v)
  | .add w e => plusRank w (select p f e)
  | .both l r => prefer (select p f l) (select p f r)

def OriginOnly (f:Leaf→Bool) : Prop := ∀ a b:Leaf,a.1=b.1→f a=f b

theorem select_numeric (p:P) (f:Leaf→Bool) (e:Expr) : (select p f e).v=eval p e := by
  induction e with
  | initial i => simp [select,rank,leafVal,eval]
  | const v => simp [select,rank,leafVal,eval]
  | add w e ih => simp [select,plusRank,eval,ih]
  | both a b ia ib =>
    simp only [select,prefer,eval]
    split <;> rename_i h
    · rw [ia,ib] at h; rw [ia]; omega
    · split <;> rename_i h'
      · rw [ia,ib] at h'; rw [ib]; omega
      · rw [ia,ib] at h h'; simp only; rw [ia]; omega

theorem select_best (p:P) (f:Leaf→Bool) (e:Expr) (hof:OriginOnly f) (l:Leaf) (hl:l∈leaves e) :
    Rel (select p f e) (rank p f l) := by
  induction e generalizing l with
  | initial i =>
    simp [leaves] at hl; subst l
    simp [select,Rel]
  | const v =>
    simp [leaves] at hl; subst l
    simp [select,Rel]
  | add w e ih =>
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hl
    have hr:=plus_rel w (select p f e) (rank p f a) (ih a ha)
    have hf:f (a.1,a.2+w)=f a:=hof _ _ rfl
    have hx:rank p f (a.1,a.2+w)=plusRank w (rank p f a):=by
      simp [rank,leafVal,plusRank,hf]; omega
    rw [hx]
    exact hr
  | both a b ia ib =>
    simp only [leaves,List.mem_append] at hl
    rcases hl with ha|hb
    · exact rel_trans _ _ _ (prefer_first _ _) (ia l ha)
    · exact rel_trans _ _ _ (prefer_second _ _) (ib l hb)

theorem old_selected_upper (p:P) (e:Expr) (h:(select p newD e).fresh=false) :
    ∀ l,l∈leaves e→leafVal p l=eval p e→upperOrigin l := by
  intro l hl hm
  have hr:=select_best p newD e (by intro a b hab; simp [newD,hab]) l hl
  have he: (select p newD e).v=(rank p newD l).v:=by
    rw [select_numeric,rank]; exact hm.symm
  have hn:newD l=false := by
    cases hx:newD l
    · rfl
    · have hc:=hr.2 he hx
      simp [h] at hc
  simp [newD,upperOrigin] at hn ⊢
  by_cases h0:l.fst=some 0
  · exact Or.inl h0
  · exact Or.inr (hn h0)

theorem old_selected_demand (p:P) (e:Expr) (h:(select p newS e).fresh=false) :
    ∀ l,l∈leaves e→l.1≠some 5→leafVal p l=eval p e→demandOrigin l := by
  intro l hl hnon hm
  have hr:=select_best p newS e (by intro a b hab; simp [newS,hab]) l hl
  have he: (select p newS e).v=(rank p newS l).v:=by
    rw [select_numeric,rank]; exact hm.symm
  have hn:newS l=false := by
    cases hx:newS l
    · rfl
    · have hc:=hr.2 he hx
      simp [h] at hc
  simp [newS,demandOrigin,hnon] at hn ⊢
  by_cases h0:l.fst=some 3
  · exact Or.inl h0
  · exact Or.inr (hn h0)

#print axioms select_best
#print axioms old_selected_upper
#print axioms old_selected_demand
end GilbertQ2PriorityOrigins
