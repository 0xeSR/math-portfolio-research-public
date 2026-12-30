import Q2ActualExpansion
namespace GilbertQ2ExpansionException
open GilbertQ2JointReplay GilbertQ2ActualExpansion GilbertQ2ExceptionalOrigins
set_option autoImplicit false
set_option maxHeartbeats 4000000

def exceptionalValues (p:P) : Expr→List Int
  | .initial i => if i=5 then [-p.rc] else []
  | .const _ => []
  | .add w e => plus w (exceptionalValues p e)
  | .both l r => exceptionalValues p l++exceptionalValues p r

def noExD (p:P) (e:E) : Prop :=
  exceptionalValues p e.da=[] ∧ exceptionalValues p e.db=[] ∧ exceptionalValues p e.dc=[]

def exPart (p:P) (e:E) : Exc :=
  ⟨exceptionalValues p e.ra,exceptionalValues p e.rb,exceptionalValues p e.rc⟩

theorem exLeaf_mem (p:P) (e:Expr) (l:Leaf) (hl:l∈leaves e) (he:l.1=some 5) :
    leafVal p l∈exceptionalValues p e := by
  induction e generalizing l with
  | initial i =>
    simp [leaves] at hl
    subst l
    have hi:i=5:=Option.some.inj he
    subst i
    simp [exceptionalValues,leafVal,value]
  | const v => simp [leaves] at hl; subst l; simp at he
  | add w e ih =>
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hl
    have hx:=ih a ha he
    apply List.mem_map.mpr
    refine ⟨leafVal p a,hx,?_⟩
    simp only [leafVal]
    omega
  | both a b ia ib =>
    simp only [leaves,List.mem_append] at hl
    simp only [exceptionalValues,List.mem_append]
    rcases hl with h|h
    · exact Or.inl (ia l h he)
    · exact Or.inr (ib l h he)

theorem noEx_initial (p:P) : noExD p initial := by
  simp [noExD,initial,exceptionalValues]

theorem exPart_initial (p:P) : exPart p initial=⟨[],[],[-p.rc]⟩ := by
  simp [exPart,initial,exceptionalValues]

theorem noEx_step (K:Int) (p:P) (e:E) (o:Op) (h:noExD p e) : noExD p (expStep K e o) := by
  rcases h with ⟨ha,hb,hc⟩
  cases o <;> simp [noExD,expStep,exceptionalValues,plus,ha,hb,hc]

theorem exPart_step (K:Int) (p:P) (e:E) (o:Op) (h:noExD p e) :
    exPart p (expStep K e o)=inherit (exPart p e) o := by
  rcases h with ⟨ha,hb,hc⟩
  cases o <;> simp [exPart,expStep,exceptionalValues,inherit,plus,ha,hb,hc]

theorem exPart_run (K:Int) (p:P) (e:E) (ops:List Op) (h:noExD p e) :
    exPart p (expRun K e ops)=inheritRun (exPart p e) ops := by
  induction ops generalizing e with
  | nil => rfl
  | cons o t ih =>
    simp only [expRun,inheritRun]
    rw [ih (expStep K e o) (noEx_step K p e o h),exPart_step K p e o h]

theorem exPart_actual (K:Int) (p:P) (ops:List Op) :
    exPart p (expRun K initial ops)=inheritRun ⟨[],[],[-p.rc]⟩ ops := by
  rw [exPart_run K p initial ops (noEx_initial p),exPart_initial]

theorem noEx_run (K:Int) (p:P) (e:E) (ops:List Op) (h:noExD p e) :
    noExD p (expRun K e ops) := by
  induction ops generalizing e with
  | nil => exact h
  | cons o t ih => exact ih _ (noEx_step K p e o h)

theorem noEx_upper_actual (K:Int) (p:P) (ops:List Op) : noExD p (expRun K initial ops) :=
  noEx_run K p initial ops (noEx_initial p)

theorem expired_leaf_nonnegative (K:Int) (p:P) (ops:List Op) (u:Int)
    (hu:0≤u) (hH:p.rc≤u) (hs:safeRun u ops) (hexp:allowance u ops=0) :
    (∀ l,l∈leaves (expRun K initial ops).ra→l.1=some 5→0≤leafVal p l) ∧
    (∀ l,l∈leaves (expRun K initial ops).rb→l.1=some 5→0≤leafVal p l) ∧
    (∀ l,l∈leaves (expRun K initial ops).rc→l.1=some 5→0≤leafVal p l) := by
  have h:=exceptional_nonnegative_after_expiry p.rc u ops hu hH hs hexp
  have hx:=exPart_actual K p ops
  rw [←hx] at h
  exact ⟨fun l hl he=>h.1 _ (exLeaf_mem p _ l hl he),
    fun l hl he=>h.2.1 _ (exLeaf_mem p _ l hl he),
    fun l hl he=>h.2.2 _ (exLeaf_mem p _ l hl he)⟩

#print axioms exPart_actual
#print axioms noEx_upper_actual
#print axioms expired_leaf_nonnegative
end GilbertQ2ExpansionException
