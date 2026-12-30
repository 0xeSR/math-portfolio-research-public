import PlaneParity
/-! Local face equation and integration around the seven-edge rim. -/
namespace Gilbert.PlaneRim
open Gilbert.SixSite Gilbert.SixGraph Gilbert.PlaneParity
open scoped Classical

def next (i : X) : X := ![1,2,3,4,5,6,0] i
def part : X → Slot := ![2,0,0,1,1,1,2]

def sum7 (a : X → Bit) := a 0+a 1+a 2+a 3+a 4+a 5+a 6
def rim (a : X → Bit) : Slot → Bit :=
  ![a 1 + a 2,a 3 + a 4 + a 5,a 6 + a 0]
def integrate (a : X → Bit) : X → Bit :=
  ![0,a 0,a 0+a 1,a 0+a 1+a 2,a 0+a 1+a 2+a 3,
    a 0+a 1+a 2+a 3+a 4,a 0+a 1+a 2+a 3+a 4+a 5]

lemma steps (a : X → Bit) (h : sum7 a = 0) (i : X) :
    a i = integrate a i + integrate a (next i) := by
  have k := same.mp h
  fin_cases i <;> norm_num [integrate,next] <;> first
    | exact (cancel _ _).symm
    | exact k.symm

lemma full (a p : X → Bit) (e : ∀ i, a i = p i + p (next i)) :
    sum7 a = 0 ∧ ∀ i, rim a i = p (left i) + p (right i) := by
  have l (x y z : Bit) : x+y+(y+z)=x+z := by rw [add_assoc,cancel]
  constructor
  · unfold sum7; simp only [e]
    change p 0+p 1+(p 1+p 2)+(p 2+p 3)+(p 3+p 4)+(p 4+p 5)+(p 5+p 6)+(p 6+p 0) = 0
    simp only [l,twice]
  · intro i
    fin_cases i
    · change a 1+a 2 = p 1+p 3
      rw [e,e]; exact l _ (p 2) _
    · change a 3+a 4+a 5 = p 3+p 6
      rw [e,e,e]
      exact (congrArg (· + (p 5+p 6)) (l (p 3) (p 4) (p 5))).trans (l _ _ _)
    · change a 6+a 0 = p 6+p 1
      rw [e,e]; exact l _ (p 0) _

lemma scarce (a : X → Bit) (i : Slot) (h : ∀ j, part j = i → a j = 0) : rim a i = 0 := by
  fin_cases i
  · change a 1+a 2 = 0
    rw [h 1 rfl,h 2 rfl,add_zero]
  · change a 3+a 4+a 5 = 0
    rw [h 3 rfl,h 4 rfl,h 5 rfl,add_zero,add_zero]
  · change a 6+a 0 = 0
    rw [h 6 rfl,h 0 rfl,add_zero]

lemma disjoint : ∀ i j : X, (i=j ∧ next i = next j ∨ i=next j ∧ next i = j) → i=j :=
  by decide +kernel

variable {V : Type} {H : SimpleGraph V}

def side (v : V) (i : X) : Sym2 (Y H) := s(site (v,i),site (v,next i))
def data (w : Lab (Y H)) (v : V) (i : X) := w (side v i)
def border (w : Lab (Y H)) (i : Loc V) := rim (data w i.1) i.2

lemma unique (u v : V) (i j : X) (h : side (H:=H) u i = side v j) : u=v ∧ i=j := by
  simp [side,site] at h
  exact ⟨by tauto,disjoint _ _ (by tauto)⟩

lemma next_cast (i : Fin 6) : next i.castSucc = i.succ := by fin_cases i <;> rfl

lemma edge [LinearOrder V] (L : Layout H) (v : V) (i : X) :
    (graph L).Adj (site (v,i)) (site (v,next i)) := by
  by_cases h : i.val < 6
  · let j : Fin 6 := ⟨i.val,h⟩
    have k : i = j.castSucc := rfl
    rw [k,next_cast]
    exact Or.inl (Edge.chain v j)
  · rw [show i = 6 by apply Fin.ext; change i.val = 6; have := i.isLt; unfold X at *; omega]
    exact Or.inr (Edge.localH v)

end Gilbert.PlaneRim
#print axioms Gilbert.PlaneRim.steps
#print axioms Gilbert.PlaneRim.full
