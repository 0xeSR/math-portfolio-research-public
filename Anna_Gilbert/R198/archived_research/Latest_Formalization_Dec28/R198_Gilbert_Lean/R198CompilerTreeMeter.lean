import R198CompilerSize
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198CompilerTreeMeter
open GilbertTreeCompiler GilbertBagCompiler R198CompilerSize
variable {V : Type} [DecidableEq V]

def meterHas {u v : V} (x : V) : Tree V u v→Bool×Nat
| .tip a b => (decide (x=a∨x=b),3)
| .par l r =>
  let a:=meterHas x l
  let b:=meterHas x r
  (a.1||b.1,a.2+b.2+1)
| .ser l r =>
  let a:=meterHas x l
  let b:=meterHas x r
  (a.1||b.1,a.2+b.2+1)

theorem meterHas_exact {u v : V} (x : V) (t : Tree V u v) :
    (meterHas x t).1=hasVertex t x := by
  induction t with
  | tip a b=>rfl
  | par l r ih iq | ser l r ih iq=>simp [meterHas,hasVertex,ih,iq]

theorem meterHas_bound {u v : V} (x : V) (t : Tree V u v) :
    (meterHas x t).2=4*treeN t-1 := by
  induction t with
  | tip a b=>simp [meterHas,treeN]
  | par l r ih iq | ser l r ih iq=>
    have hp:=treeN_positive l
    have hq:=treeN_positive r
    simp [meterHas,treeN]
    omega

def meterCoversAux (a b : V) : List V→Bool×Nat
| []=>(true,1)
| x::N=>
  let q:=meterCoversAux a b N
  (decide (x=a∨x=b)&&q.1,q.2+4)

theorem meterCovers_exact (a b : V) (N : List V) :
    (meterCoversAux a b N).1=covers N a b := by
  induction N with
  | nil=>rfl
  | cons x N ih=>simp [meterCoversAux,covers,ih]

theorem meterCovers_bound (a b : V) (N : List V) :
    (meterCoversAux a b N).2=4*N.length+1 := by
  induction N with
  | nil=>rfl
  | cons x N ih=>simp [meterCoversAux,ih];omega

def meterExpand (N : List V) (z : V) {u v : V} : Tree V u v→Option (Expansion V u v)×Nat
| .tip a b =>
  let q:=meterCoversAux a b N
  (if q.1 then some ⟨a,b,.par (.tip a b) (.ser (.tip a z) (.tip z b))⟩ else none,q.2+6)
| .par l r =>
  let a:=meterExpand N z l
  let b:=meterExpand N z r
  (match a.1 with
    | some e=>some ⟨e.a,e.b,.par e.tree r⟩
    | none=>b.1.map (fun e=>⟨e.a,e.b,.par l e.tree⟩),a.2+b.2+2)
| .ser l r =>
  let a:=meterExpand N z l
  let b:=meterExpand N z r
  (match a.1 with
    | some e=>some ⟨e.a,e.b,.ser e.tree r⟩
    | none=>b.1.map (fun e=>⟨e.a,e.b,.ser l e.tree⟩),a.2+b.2+2)

theorem meterExpand_exact (N : List V) (z : V) {u v : V} (t : Tree V u v) :
    (meterExpand N z t).1=expandTree N z t := by
  induction t with
  | tip a b=>simp [meterExpand,expandTree,meterCovers_exact]
  | par l r ih iq | ser l r ih iq=>
    simp [meterExpand,expandTree,ih,iq] <;> rfl

theorem meterExpand_bound (N : List V) (z : V) {u v : V} (t : Tree V u v) :
    (meterExpand N z t).2+2=treeN t*(4*N.length+9) := by
  induction t with
  | tip a b=>simp [meterExpand,treeN,meterCovers_bound]
  | par l r ih iq | ser l r ih iq=>
    simp only [meterExpand,treeN,Nat.add_mul]
    omega

def meterContains (s : State V) (x : V) : Bool×Nat :=
  match s with
  | .empty=>(false,1)
  | .single y=>(decide (x=y),2)
  | .full t=>meterHas x t

theorem meterContains_exact (s : State V) (x : V) :
    (meterContains s x).1=containsV s x := by
  cases s <;> simp [meterContains,containsV,meterHas_exact]

theorem meterContains_bound (s : State V) (x : V) :
    (meterContains s x).2≤4*stateLeaves s+2 := by
  cases s with
  | empty=>simp [meterContains,stateLeaves]
  | single y=>simp [meterContains,stateLeaves]
  | full t=>
    have h:=meterHas_bound x t
    change (meterHas x t).2≤4*treeN t+2
    omega

#print axioms meterHas_exact
#print axioms meterHas_bound
#print axioms meterCovers_exact
#print axioms meterCovers_bound
#print axioms meterExpand_exact
#print axioms meterExpand_bound
#print axioms meterContains_exact
#print axioms meterContains_bound
end R198CompilerTreeMeter

