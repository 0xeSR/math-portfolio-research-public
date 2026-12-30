import Q2PriorityOrigins
namespace GilbertQ2ExtremalReplay
open GilbertQ2JointReplay GilbertQ2ActualExpansion GilbertQ2ActualExtrema GilbertQ2PriorityOrigins GilbertQ2JointThreshold GilbertQ2JointExpiry
set_option autoImplicit false
set_option maxHeartbeats 4000000

def Maximal (p:P) (reachable:P→Prop) : Prop := ∀ q,reachable q→¬StrictDom p q

def SignedD (p:P) (i:Fin 3) : Int := if i=0 then p.da else if i=1 then p.db else p.dc
def SignedS (p:P) (i:Fin 3) : Int := if i=0 then -p.ra else if i=1 then -p.rb else -p.rc

theorem actual_D (K:Int) (p:P) (ops:List Op) (i:Fin 3) :
    eval p (exprD (expRun K initial ops) i)=SignedD (run K p ops) i := by
  have h:=actual_expansion K p ops
  unfold exprD SignedD
  split
  · exact congrArg P.da h
  · split
    · exact congrArg P.db h
    · exact congrArg P.dc h

theorem actual_S (K:Int) (p:P) (ops:List Op) (i:Fin 3) :
    eval p (exprS (expRun K initial ops) i)=SignedS (run K p ops) i := by
  have h:=actual_expansion K p ops
  unfold exprS SignedS
  split
  · have he:=congrArg P.ra h; simp only [interpret] at he; omega
  · split
    · have he:=congrArg P.rb h; simp only [interpret] at he; omega
    · have he:=congrArg P.rc h; simp only [interpret] at he; omega

theorem full_strictD (p q:P) (i:Fin 3) (h:FullDom p q) (hs:SignedD p i<SignedD q i) : StrictDom p q := by
  refine ⟨h,?_⟩
  unfold SignedD at hs
  split at hs
  · exact Or.inl hs
  · split at hs
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr (Or.inl hs))

theorem full_strictS (p q:P) (i:Fin 3) (h:FullDom p q) (hs:SignedS p i<SignedS q i) : StrictDom p q := by
  refine ⟨h,Or.inr (Or.inr (Or.inr ?_))⟩
  unfold SignedS at hs
  split at hs
  · exact Or.inl (by omega)
  · split at hs
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))

/- This is the actual finite-layer extremum: starting profiles with
   identical time/cost/label can replay identical suffix choices.
   Reachability closure and maximality are explicit table properties. -/
theorem upper_extremum (K A B w H u:Int) (ops:List Op) (i:Fin 3)
    (start finish:P→Prop) (reaches:∀ p,start p→legalRun K p ops→finish (run K p ops))
    (hNN:NN (joint A B w H)) (hu:0≤u)
    (hl:legalRun K (joint A B w H) ops) (hs:safeRun u ops) (hexp:allowance u ops=0)
    (hmax:Maximal (run K (joint A B w H) ops) finish)
    (hpriority:(select (joint A B w H) newD (exprD (expRun K initial ops) i)).fresh=false) :
    ∀ A' H',start (joint A' B w H')→H'≤u→A'≤A := by
  intro A' H' hstart hh
  by_cases hh0:A'≤A
  · exact hh0
  · exfalso
    have ha:A<A':=by omega
    have hc:Compare (joint A B w H) (joint A' B w H') u:=by
      simp [Compare,joint];omega
    have hd:=expiry_full_dom K ops (joint A B w H) (joint A' B w H') u hNN hu hc hl hs hexp
    have hmin:=old_selected_upper _ _ hpriority
    have hstrict:=actual_upper_improves K A A' B w H H' ops i ha hmin
    rw [actual_D,actual_D] at hstrict
    exact hmax _ (reaches _ hstart hd.1) (full_strictD _ _ i hd.2 hstrict)

theorem demand_extremum (K A B w H u:Int) (ops:List Op) (i:Fin 3)
    (start finish:P→Prop) (reaches:∀ p,start p→legalRun K p ops→finish (run K p ops))
    (hNN:NN (joint A B w H)) (hu:0≤u)
    (hl:legalRun K (joint A B w H) ops) (hs:safeRun u ops) (hexp:allowance u ops=0)
    (hmax:Maximal (run K (joint A B w H) ops) finish)
    (hnegative:eval (joint A B w H) (exprS (expRun K initial ops) i)<0)
    (hpriority:(select (joint A B w H) newS (exprS (expRun K initial ops) i)).fresh=false) :
    ∀ B' H',start (joint A B' w H')→H'≤u→B≤B' := by
  intro B' H' hstart hh
  by_cases hh0:B≤B'
  · exact hh0
  · exfalso
    have hb:B'<B:=by omega
    have hc:Compare (joint A B w H) (joint A B' w H') u:=by
      simp [Compare,joint];omega
    have hd:=expiry_full_dom K ops (joint A B w H) (joint A B' w H') u hNN hu hc hl hs hexp
    have hmin:=old_selected_demand _ _ hpriority
    have hstrict:=actual_demand_improves K A B B' w H H' u ops i hb hu hh hs hexp hnegative hmin
    rw [actual_S,actual_S] at hstrict
    exact hmax _ (reaches _ hstart hd.1) (full_strictS _ _ i hd.2 hstrict)

#print axioms upper_extremum
#print axioms demand_extremum
end GilbertQ2ExtremalReplay
