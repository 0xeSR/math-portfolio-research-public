import R198CompilerTreeMeter
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198BagMeter
open GilbertBagCompiler GilbertTreeCompiler R198CompilerSize R198CompilerTreeMeter
variable {V : Type} [DecidableEq V]

def meterFilter (s : State V) : List V→List V×Nat
| []=>([],1)
| z::L=>
  let a:=meterContains s z
  let r:=meterFilter s L
  (if a.1 then z::r.1 else r.1,a.2+r.2+2)

theorem meterFilter_exact (s : State V) (L : List V) :
    (meterFilter s L).1=L.filter (containsV s) := by
  induction L with
  | nil=>rfl
  | cons z L ih=>
    by_cases h:containsV s z=true <;> simp [meterFilter,meterContains_exact,ih,h]

theorem meterFilter_bound (s : State V) (L : List V) (D : Nat) (h : stateLeaves s≤D) :
    (meterFilter s L).2≤L.length*(4*D+4)+1 := by
  induction L with
  | nil=>simp [meterFilter]
  | cons z L ih=>
    have ha:=meterContains_bound s z
    simp only [meterFilter,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def meterIntroduce (K : List V) (s : State V) (z : V) : Option (State V)×Nat :=
  let a:=meterContains s z
  if a.1 then (some s,a.2+1)
  else match s with
  | .empty=>(some (.single z),a.2+2)
  | .single u=>(some (.full (.tip u z)),a.2+3)
  | .full t=>
    let f:=meterFilter s K
    let e:=meterExpand f.1 z t
    (e.1.map (fun q=>State.full q.tree),a.2+f.2+e.2+3)

theorem meterIntroduce_exact (K : List V) (s : State V) (z : V) :
    (meterIntroduce K s z).1=introduce K s z := by
  simp only [meterIntroduce,introduce,meterContains_exact]
  by_cases ha:containsV s z=true
  · simp [ha]
  · simp [ha]
    cases s <;> simp [meterFilter_exact,meterExpand_exact] <;> rfl

def introduceUpper (D B : Nat) : Nat :=
  (4*D+2) + B*(4*D+4)+1+D*(4*B+9)+6

theorem meterIntroduce_bound (K : List V) (s : State V) (z : V) (D B : Nat)
    (h : stateLeaves s≤D) (hK : K.length≤B) :
    (meterIntroduce K s z).2≤introduceUpper D B := by
  have ha:=meterContains_bound s z
  have ha' : (meterContains s z).2≤4*D+2 := by omega
  by_cases hA:(meterContains s z).1=true
  · simp [meterIntroduce,hA]
    unfold introduceUpper
    omega
  · cases s with
    | empty=>
      simp [meterIntroduce,hA]
      unfold introduceUpper
      omega
    | single u=>
      simp [meterIntroduce,hA]
      unfold introduceUpper
      omega
    | full t=>
      let s:=State.full t
      let f:=meterFilter s K
      have hf : f.2≤B*(4*D+4)+1 := by
        have hh:=meterFilter_bound s K D h
        exact Nat.le_trans hh (Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) 1)
      have hfl : f.1.length≤B := by
        rw [meterFilter_exact]
        exact Nat.le_trans (List.length_filter_le _ _) hK
      have he := meterExpand_bound f.1 z t
      have hT : treeN t≤D := h
      have he' : (meterExpand f.1 z t).2≤D*(4*B+9) := by
        have hh := Nat.mul_le_mul hT (show 4*f.1.length+9≤4*B+9 by omega)
        omega
      simp [meterIntroduce,hA]
      change (meterContains s z).2≤4*D+2 at ha'
      change (meterContains s z).2+f.2+(meterExpand f.1 z t).2+3≤introduceUpper D B
      unfold introduceUpper
      omega

def meterProcess (K : List V) : List V→State V→Option (State V)×Nat
| [],s=>(some s,1)
| z::L,s=>
  let a:=meterIntroduce K s z
  match a.1 with
  | none=>(none,a.2+1)
  | some r=>
    let b:=meterProcess K L r
    (b.1,a.2+b.2+1)

theorem meterProcess_exact (K W : List V) (s : State V) :
    (meterProcess K W s).1=process K W s := by
  induction W generalizing s with
  | nil=>rfl
  | cons z W ih=>
    simp only [meterProcess,process,meterIntroduce_exact]
    cases h:introduce K s z <;> simp [ih]

theorem meterProcess_bound (K W : List V) (s : State V) (D B : Nat)
    (h : stateLeaves s+2*W.length≤D) (hK : K.length≤B) :
    (meterProcess K W s).2≤W.length*(introduceUpper D B+1)+1 := by
  induction W generalizing s with
  | nil=>simp [meterProcess]
  | cons z W ih=>
    let a:=meterIntroduce K s z
    have hA : a.2≤introduceUpper D B := meterIntroduce_bound K s z D B (by omega) hK
    change (match a.1 with
      | none=>(none,a.2+1)
      | some r=>((meterProcess K W r).1,a.2+(meterProcess K W r).2+1)).2≤_
    cases ha:a.1 with
    | none=>
      change a.2+1≤_
      rw [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    | some r=>
      have hI : introduce K s z=some r := by
        rw [←meterIntroduce_exact]
        exact ha
      have hs:=introduce_size K s z r hI
      have hR:=ih r (by simp only [List.length_cons] at h;omega)
      change a.2+(meterProcess K W r).2+1≤_
      rw [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

def meterCompile : List (List V)→Option (State V)×Nat
| []=>(some .empty,1)
| K::L=>
  let a:=meterCompile L
  match a.1 with
  | none=>(none,a.2+1)
  | some s=>
    let p:=meterProcess K K s
    (p.1,a.2+p.2+1)

theorem meterCompile_exact (L : List (List V)) : (meterCompile L).1=compileBags L := by
  induction L with
  | nil=>rfl
  | cons K L ih=>
    simp only [meterCompile,compileBags,ih]
    cases h:compileBags L <;> simp [meterProcess_exact]

theorem meterCompile_bound (L : List (List V)) (D B : Nat)
    (h : 2*bagEntries L≤D) (hB : ∀ K∈L,K.length≤B) :
    (meterCompile L).2≤bagEntries L*(introduceUpper D B+1)+2*L.length+1 := by
  induction L with
  | nil=>simp [meterCompile,bagEntries]
  | cons K L ih=>
    have hL : 2*bagEntries L≤D := by simp [bagEntries] at h;omega
    have hK:=hB K (by simp)
    have hTail:=ih hL (fun J hJ=>hB J (by simp [hJ]))
    let a:=meterCompile L
    change (match a.1 with
      | none=>(none,a.2+1)
      | some s=>((meterProcess K K s).1,a.2+(meterProcess K K s).2+1)).2≤_
    cases ha:a.1 with
    | none=>
      change a.2+1≤_
      simp only [bagEntries,List.length_cons,Nat.add_mul]
      change a.2≤bagEntries L*(introduceUpper D B+1)+2*L.length+1 at hTail
      omega
    | some s=>
      have hs : compileBags L=some s := by
        rw [←meterCompile_exact];exact ha
      have hS:=compile_size L s hs
      have hP:=meterProcess_bound K K s D B (by simp [bagEntries] at h;omega) hK
      change a.2+(meterProcess K K s).2+1≤_
      simp only [bagEntries,List.length_cons,Nat.add_mul]
      change a.2≤bagEntries L*(introduceUpper D B+1)+2*L.length+1 at hTail
      omega

#print axioms meterFilter_exact
#print axioms meterFilter_bound
#print axioms meterIntroduce_exact
#print axioms meterIntroduce_bound
#print axioms meterProcess_exact
#print axioms meterProcess_bound
#print axioms meterCompile_exact
#print axioms meterCompile_bound
end R198BagMeter

