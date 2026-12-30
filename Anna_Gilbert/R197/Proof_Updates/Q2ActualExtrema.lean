import Q2ExpansionException
namespace GilbertQ2ActualExtrema
open GilbertQ2JointReplay GilbertQ2ActualExpansion GilbertQ2ExpansionException GilbertQ2JointThreshold GilbertQ2JointExpiry
set_option autoImplicit false
set_option maxHeartbeats 4000000

def joint (A B w H:Int) : P := ⟨A,A+w,w,B,B-w,H⟩

def StrictDom (p q:P) : Prop := FullDom p q ∧ (p.da<q.da ∨ p.db<q.db ∨ p.dc<q.dc ∨ q.ra<p.ra ∨ q.rb<p.rb ∨ q.rc<p.rc)

def exprD (e:E) (i:Fin 3) : Expr := if i=0 then e.da else if i=1 then e.db else e.dc

def exprS (e:E) (i:Fin 3) : Expr := if i=0 then e.ra else if i=1 then e.rb else e.rc

def upperOrigin (l:Leaf) : Prop := l.1=some 0 ∨ l.1=some 1

def demandOrigin (l:Leaf) : Prop := l.1=some 3 ∨ l.1=some 4

theorem other_weak (A A' B B' w H H':Int) (hA:A≤A') (hB:B'≤B) (l:Leaf)
    (hl:l.1≠some 5) : leafVal (joint A B w H) l≤leafVal (joint A' B' w H') l := by
  rcases l with ⟨oi,k⟩
  cases oi with
  | none => simp [leafVal]
  | some i =>
    have hn:i≠5:=by simpa using hl
    have hs:i=0∨i=1∨i=2∨i=3∨i=4 := by omega
    rcases hs with h|h|h|h|h <;> subst i <;> simp [leafVal,value,joint] <;> omega

theorem upper_strict (A A' B w H H':Int) (hA:A<A') (l:Leaf) (hl:upperOrigin l) :
    leafVal (joint A B w H) l<leafVal (joint A' B w H') l := by
  rcases l with ⟨oi,k⟩
  rcases hl with h|h <;> simp only at h <;> subst oi <;> simp [leafVal,value,joint] <;> omega

theorem demand_strict (A B B' w H H':Int) (hB:B'<B) (l:Leaf) (hl:demandOrigin l) :
    leafVal (joint A B w H) l<leafVal (joint A B' w H') l := by
  rcases l with ⟨oi,k⟩
  rcases hl with h|h <;> simp only at h <;> subst oi <;> simp [leafVal,value,joint] <;> omega

theorem actual_upper_improves (K A A' B w H H':Int) (ops:List Op) (i:Fin 3)
    (hA:A<A') (hmin:∀ l,l∈leaves (exprD (expRun K initial ops) i)→
      leafVal (joint A B w H) l=eval (joint A B w H) (exprD (expRun K initial ops) i)→upperOrigin l) :
    eval (joint A B w H) (exprD (expRun K initial ops) i)<
      eval (joint A' B w H') (exprD (expRun K initial ops) i) := by
  let e:=exprD (expRun K initial ops) i
  have hnone:noExD (joint A' B w H') (expRun K initial ops):=noEx_upper_actual K _ ops
  apply strict_actual_leaves
  · intro l hl hx
    have hem:=exLeaf_mem (joint A' B w H') e l hl hx
    have hv:exceptionalValues (joint A' B w H') e=[] := by
      unfold e exprD
      split
      · exact hnone.1
      · split
        · exact hnone.2.1
        · exact hnone.2.2
    rw [hv] at hem
    simp at hem
  · intro l hl hx
    exact other_weak A A' B B w H H' (by omega) (by omega) l hx
  · intro l hl hx hm
    exact upper_strict A A' B w H H' hA l (hmin l hl hm)

theorem actual_demand_improves (K A B B' w H H' u:Int) (ops:List Op) (i:Fin 3)
    (hB:B'<B) (hu:0≤u) (hH':H'≤u) (hs:safeRun u ops) (hexp:allowance u ops=0)
    (hnegative:eval (joint A B w H) (exprS (expRun K initial ops) i)<0)
    (hmin:∀ l,l∈leaves (exprS (expRun K initial ops) i)→l.1≠some 5→
      leafVal (joint A B w H) l=eval (joint A B w H) (exprS (expRun K initial ops) i)→demandOrigin l) :
    eval (joint A B w H) (exprS (expRun K initial ops) i)<
      eval (joint A B' w H') (exprS (expRun K initial ops) i) := by
  let e:=exprS (expRun K initial ops) i
  have he:=expired_leaf_nonnegative K (joint A B' w H') ops u hu hH' hs hexp
  apply strict_actual_leaves
  · intro l hl hx
    have hnonneg:0≤leafVal (joint A B' w H') l := by
      unfold e exprS at hl
      split at hl
      · exact he.1 l hl hx
      · split at hl
        · exact he.2.1 l hl hx
        · exact he.2.2 l hl hx
    omega
  · intro l hl hx
    exact other_weak A A B B' w H H' (by omega) (by omega) l hx
  · intro l hl hx hm
    exact demand_strict A B B' w H H' hB l (hmin l hl hx hm)

#print axioms actual_upper_improves
#print axioms actual_demand_improves
end GilbertQ2ActualExtrema
