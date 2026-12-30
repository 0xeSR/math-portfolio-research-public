import CliqueOutput

/-! Fixed rectangular enumeration for the CLIQUE reduction. All target
names have a unique slot. Invalid slots are discarded in constant local
tests, with no search through the vertex set. -/
namespace Gilbert.SlotDecode
open Gilbert.Network Gilbert.ReductionSize Gilbert.FiniteReduction Gilbert.CliqueCut
open Gilbert.CliqueMatrix Finset
variable (I : Inst)

def unedge (x : ECode I) : Option (HE I) :=
  let (g,j,r) := x
  if j=0 then if r=0 then some (.start g) else none
  else if j=1 then if r=0 then some (.fin g) else none
  else if j=3 then some (.jump g r)
  else if h : r.val < I.m then
    if j=2 then some (.byp g ⟨r.val,h⟩)
    else if j=4 then some (.enda g ⟨r.val,h⟩)
    else some (.endb g ⟨r.val,h⟩)
  else none

lemma undo (e : HE I) : unedge I (edgeCode I e) = some e := by
  cases e <;> simp [edgeCode,unedge]

def parse : Code I → Option (Target I)
  | .inr t => some (.inr t)
  | .inl (.inl false) => some (.inl (start I))
  | .inl (.inl true) => some (.inl (finish I))
  | .inl (.inr (.inl u)) => some (.inl ⟨.inl (.x u),True.intro⟩)
  | .inl (.inr (.inr (.inl (g,i)))) =>
    some (.inl ⟨.inl (.c g i),Nat.le_of_lt_succ i.isLt⟩)
  | .inl (.inr (.inr (.inr (e,j,i)))) => do
    let a ← unedge I e
    if h : i.val < len a then some (.inl ⟨.inr (a,j,i.val),h⟩) else none

def name : Target I → Code I
  | .inr t => .inr t
  | .inl x => .inl (tag I x)

lemma undo_name (x : Target I) : parse I (name I x) = some x := by
  rcases x with ⟨((_ | _ | _ | _) | ⟨e,j,i⟩),h⟩|y
  all_goals try rfl
  change i < len e at h
  simp [name,tag,parse,undo,h]

set_option synthInstance.maxSize 256
variable [DecidableEq I.U]

instance decCode : DecidableEq (Code I) := by
  letI : DecidableEq (ECode I) := inferInstance
  letI : DecidableEq (I.Gad × Fin (2*I.m+2)) := inferInstance
  letI : DecidableEq (ECode I × Fin (I.K+1) × Fin I.ell) := inferInstance
  unfold Code
  infer_instance

def decode (x : Code I) : Option (Target I) := do
  let a ← parse I x
  if name I a = x then some a else none

lemma exact_slot (x : Code I) (v : Target I) : decode I x = some v ↔ name I v = x := by
  constructor
  · unfold decode
    cases k : parse I x with
    | none => simp
    | some a =>
      change (if name I a = x then some a else none) = some v → _
      split <;> simp_all
      grind
  · rintro rfl
    simp [decode,undo_name]

def inspect (p : Code I × Code I) : Option (Target I × Target I × ℕ) := do
  let a ← decode I p.1
  let b ← decode I p.2
  pure (a,b,cell I a b)

lemma inspect_iff (p : Code I × Code I) (x y : Target I) (w : ℕ) :
    inspect I p = some (x,y,w) ↔ name I x = p.1 ∧ name I y = p.2 ∧ cell I x y = w := by
  rw [← exact_slot,← exact_slot]
  cases a : decode I p.1 <;> cases b : decode I p.2 <;> simp [inspect,a,b]
  grind

def grid [Fintype I.U] : Finset (Target I × Target I × ℕ) :=
  (univ : Finset (Code I × Code I)).filterMap (inspect I) (by
    rintro p q ⟨x,y,w⟩ h k
    obtain ⟨a,b,_⟩ := (inspect_iff I p x y w).mp h
    obtain ⟨c,d,_⟩ := (inspect_iff I q x y w).mp k
    exact Prod.ext (a.symm.trans c) (b.symm.trans d))

theorem builds [Fintype I.U] : grid I = matrix I := by
  ext z
  rcases z with ⟨x,y,w⟩
  rw [lookup,grid,mem_filterMap]
  constructor
  · rintro ⟨p,_,h⟩
    exact ((inspect_iff I p x y w).mp h).2.2
  · intro h
    exact ⟨(name I x,name I y),mem_univ _,(inspect_iff I _ _ _ _).mpr ⟨rfl,rfl,h⟩⟩

end Gilbert.SlotDecode
#print axioms Gilbert.SlotDecode.builds
