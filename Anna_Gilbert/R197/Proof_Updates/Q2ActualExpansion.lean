import Q2JointExpiry
import Q2ExceptionalOrigins
namespace GilbertQ2ActualExpansion
open GilbertQ2JointReplay
set_option autoImplicit false
set_option maxHeartbeats 4000000

/- Every finite signed Bellman expression is a nonempty binary
   minimum tree with affine leaves of the original six entries. -/
inductive Expr where
  | initial (i:Fin 6)
  | const (v:Int)
  | add (v:Int) (e:Expr)
  | both (l r:Expr)

def value (p:P) (i:Fin 6) : Int :=
  if i=0 then p.da else if i=1 then p.db else if i=2 then p.dc else
  if i=3 then -p.ra else if i=4 then -p.rb else -p.rc

def eval (p:P) : Expr→Int
  | .initial i => value p i
  | .const v => v
  | .add v e => v+eval p e
  | .both l r => min (eval p l) (eval p r)

structure E where
  da : Expr
  db : Expr
  dc : Expr
  ra : Expr
  rb : Expr
  rc : Expr

def initial : E := ⟨.initial 0,.initial 1,.initial 2,.initial 3,.initial 4,.initial 5⟩
def interpret (p:P) (e:E) : P :=
  ⟨eval p e.da,eval p e.db,eval p e.dc,-eval p e.ra,-eval p e.rb,-eval p e.rc⟩

def expStep (K:Int) (p:E) : Op→E
  | .capA w => ⟨.both p.da (.const w),.both p.db (.add w p.dc),.both p.dc (.add w p.db),p.ra,.both p.rb (.add w p.rc),.both p.rc (.add w p.rb)⟩
  | .capB w => ⟨.both p.da (.add w p.dc),.both p.db (.const w),.both p.dc (.add w p.da),.both p.ra (.add w p.rc),p.rb,.both p.rc (.add w p.ra)⟩
  | .capC w => ⟨.both p.da (.add w p.db),.both p.db (.add w p.da),.both p.dc (.const w),.both p.ra (.add w p.rb),.both p.rb (.add w p.ra),p.rc⟩
  | .lowA w => {p with ra:=.both p.ra (.const (-w)), rb:=.both p.rb (.add (-w) p.dc), rc:=.both p.rc (.add (-w) p.db)}
  | .lowB w => {p with ra:=.both p.ra (.add (-w) p.dc), rb:=.both p.rb (.const (-w)), rc:=.both p.rc (.add (-w) p.da)}
  | .lowC w => {p with ra:=.both p.ra (.add (-w) p.db), rb:=.both p.rb (.add (-w) p.da), rc:=.both p.rc (.const (-w))}
  | .keepA w => ⟨p.da,.both (.const K) (.add w p.db),.both (.const K) (.add w p.dc),p.ra,.both (.const 0) (.both (.add w p.rb) (.add (-w) p.db)),.both (.const 0) (.both (.add w p.rc) (.add (-w) p.dc))⟩
  | .keepB w => ⟨.both (.const K) (.add w p.da),p.db,.both (.const K) (.add w p.dc),.both (.const 0) (.both (.add w p.ra) (.add (-w) p.da)),p.rb,.both (.const 0) (.both (.add w p.rc) (.add (-w) p.dc))⟩
  | .keepC w => ⟨.both (.const K) (.add w p.da),.both (.const K) (.add w p.db),p.dc,.both (.const 0) (.both (.add w p.ra) (.add (-w) p.da)),.both (.const 0) (.both (.add w p.rb) (.add (-w) p.db)),p.rc⟩
  | .dropA w => ⟨p.da,.const K,.const K,p.ra,.both (.const 0) (.add (-w) p.db),.both (.const 0) (.add (-w) p.dc)⟩
  | .dropB w => ⟨.const K,p.db,.const K,.both (.const 0) (.add (-w) p.da),p.rb,.both (.const 0) (.add (-w) p.dc)⟩
  | .dropC w => ⟨.const K,.const K,p.dc,.both (.const 0) (.add (-w) p.da),.both (.const 0) (.add (-w) p.db),p.rc⟩
  | .ident => p

theorem interpretation_step (K:Int) (p:P) (e:E) (o:Op) :
    interpret p (expStep K e o)=advance K (interpret p e) o := by
  cases o <;> simp only [interpret,expStep,eval,advance] <;> congr 1 <;> omega

def expRun (K:Int) (e:E) : List Op→E
  | [] => e
  | o::t => expRun K (expStep K e o) t

theorem interpretation_run (K:Int) (p:P) (e:E) (ops:List Op) :
    interpret p (expRun K e ops)=run K (interpret p e) ops := by
  induction ops generalizing e with
  | nil => rfl
  | cons o t ih => simp only [expRun,run]; rw [ih,interpretation_step]

theorem interpretation_initial (p:P) : interpret p initial=p := by
  cases p
  simp [interpret,initial,eval,value]

theorem actual_expansion (K:Int) (p:P) (ops:List Op) :
    interpret p (expRun K initial ops)=run K p ops := by
  rw [interpretation_run,interpretation_initial]

/- Leaves retain source coordinate and additive offset. Constants
   have no initial origin. An attained minimum never needs a
   synthetic hypothesis asserting existence of a candidate. -/
abbrev Leaf := Option (Fin 6) × Int

def leaves : Expr→List Leaf
  | .initial i => [(some i,0)]
  | .const v => [(none,v)]
  | .add v e => (leaves e).map (fun l=>(l.1,l.2+v))
  | .both l r => leaves l++leaves r

def leafVal (p:P) (l:Leaf) : Int := (match l.1 with | none=>0 | some i=>value p i)+l.2

theorem leaf_lower (p:P) (e:Expr) (l:Leaf) (h:l∈leaves e) : eval p e≤leafVal p l := by
  induction e generalizing l with
  | initial i => simp [leaves] at h; subst l; simp [eval,leafVal]
  | const v => simp [leaves] at h; subst l; simp [eval,leafVal]
  | add v e ih =>
    simp only [leaves,List.mem_map] at h
    obtain ⟨a,ha,rfl⟩:=h
    have hh:=ih a ha
    simp only [eval,leafVal] at *
    omega
  | both a b ia ib =>
    simp only [leaves,List.mem_append] at h
    rcases h with h|h
    · have hh:=ia l h; simp only [eval]; omega
    · have hh:=ib l h; simp only [eval]; omega

theorem leaf_attain (p:P) (e:Expr) : ∃ l,l∈leaves e∧leafVal p l=eval p e := by
  induction e with
  | initial i => exact ⟨(some i,0),by simp [leaves],by simp [eval,leafVal]⟩
  | const v => exact ⟨(none,v),by simp [leaves],by simp [eval,leafVal]⟩
  | add v e ih =>
    obtain ⟨l,hl,he⟩:=ih
    refine ⟨(l.1,l.2+v),?_,?_⟩
    · exact List.mem_map.mpr ⟨l,hl,rfl⟩
    · simp only [leafVal,eval] at *; omega
  | both a b ia ib =>
    by_cases h:eval p a≤eval p b
    · obtain ⟨l,hl,he⟩:=ia
      refine ⟨l,by simp [leaves,hl],?_⟩
      simp only [eval]; omega
    · obtain ⟨l,hl,he⟩:=ib
      refine ⟨l,by simp [leaves,hl],?_⟩
      simp only [eval]; omega

theorem strict_actual_leaves (p q:P) (e:Expr)
    (he:∀ l,l∈leaves e→l.1=some 5→eval p e<leafVal q l)
    (hw:∀ l,l∈leaves e→l.1≠some 5→leafVal p l≤leafVal q l)
    (ht:∀ l,l∈leaves e→l.1≠some 5→leafVal p l=eval p e→leafVal p l<leafVal q l) :
    eval p e<eval q e := by
  obtain ⟨l,hl,hm⟩:=leaf_attain q e
  have hb:=leaf_lower p e l hl
  by_cases hx:l.1=some 5
  · have hh:=he l hl hx; omega
  · have hh:=hw l hl hx
    by_cases hz:leafVal p l=eval p e
    · have hs:=ht l hl hx hz; omega
    · omega

#print axioms actual_expansion
#print axioms leaf_lower
#print axioms leaf_attain
#print axioms strict_actual_leaves
end GilbertQ2ActualExpansion
