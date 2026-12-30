import R198ListMeter
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198CacheMeter
open GilbertQ3 GilbertCachedDP GilbertDPWork R198ListMeter
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def meterRowsAux (ser : Bool) (L R : List (List Bin)) : List Nat → List (List Bin)×Nat
| [] => ([],1)
| c::C =>
  let rawR:=meterRaw ser L R c
  let tidyR:=meteredTidy rawR.1
  let rest:=meterRowsAux ser L R C
  (tidyR.1::rest.1,rawR.2+tidyR.2+rest.2+2)

def meterRows (ser : Bool) (L R : List (List Bin)) (C : Nat) : List (List Bin)×Nat :=
  let a:=meterRowsAux ser L R (List.range (C+1))
  (a.1,a.2+2*(C+1)+1)

theorem meterRowsAux_exact (ser : Bool) (L R : List (List Bin)) (cs : List Nat) :
    (meterRowsAux ser L R cs).1=cs.map (fun c=>tidy (raw ser L R c)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [meterRowsAux,meteredTidy_exact,meterRaw_exact,ih,List.map_cons]

theorem meterRows_exact (ser : Bool) (L R : List (List Bin)) (C : Nat) :
    (meterRows ser L R C).1=(List.range (C+1)).map (fun c=>tidy (raw ser L R c)) :=
  meterRowsAux_exact ser L R _

def rowUpper (N C : Nat) : Nat :=
  ((C+1)*rawListStepUpper (N*(C+1)) C+1) + (rawBound N C+1)*(rawBound N C+1) + 2

def nodeUpper (N C : Nat) : Nat := (C+1)*rowUpper N C+1+2*(C+1)+1

theorem meterRowsAux_bound (_field : K) (io ser : Bool) (p q : Plan) (N C : Nat)
    (hp : GilbertIntervalConnection.leaves p≤N) (hq : GilbertIntervalConnection.leaves q≤N)
    (cs : List Nat) (hcs : ∀ c∈cs,c≤C) :
    (meterRowsAux ser (rows (cache io C p)) (rows (cache io C q)) cs).2≤cs.length*rowUpper N C+1 := by
  let L:=rows (cache io C p)
  let R:=rows (cache io C q)
  induction cs with
  | nil => simp [meterRowsAux]
  | cons c cs ih =>
    have hc := hcs c (by simp)
    have hRaw : (meterRaw ser L R c).2≤(C+1)*rawListStepUpper (N*(C+1)) C+1 :=
      meterRaw_bound (0:K) io ser p q C c N hc hp hq
    have hLen : (meterRaw ser L R c).1.length≤rawBound N C := by
      rw [meterRaw_exact,show L=table io p C from cache_rows io C p,show R=table io q C from cache_rows io C q]
      exact raw_length_bound (0:K) io ser p q N C c hc hp hq
    have hT := meteredTidy_bound (meterRaw ser L R c).1
    have hT' : (meteredTidy (meterRaw ser L R c).1).2≤(rawBound N C+1)*(rawBound N C+1) :=
      Nat.le_trans hT (Nat.mul_le_mul (by omega) (by omega))
    have hRest : (meterRowsAux ser L R cs).2≤cs.length*rowUpper N C+1 := ih (fun a ha=>hcs a (by simp [ha]))
    have hStep : (meterRaw ser L R c).2+(meteredTidy (meterRaw ser L R c).1).2+2≤rowUpper N C := by
      unfold rowUpper
      omega
    change (meterRaw ser L R c).2+(meteredTidy (meterRaw ser L R c).1).2+
      (meterRowsAux ser L R cs).2+2≤(c::cs).length*rowUpper N C+1
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem meterRows_bound (_field : K) (io ser : Bool) (p q : Plan) (N C : Nat)
    (hp : GilbertIntervalConnection.leaves p≤N) (hq : GilbertIntervalConnection.leaves q≤N) :
    (meterRows ser (rows (cache io C p)) (rows (cache io C q)) C).2≤nodeUpper N C := by
  have h := meterRowsAux_bound (0:K) io ser p q N C hp hq (List.range (C+1))
    (by intro c hc; have := List.mem_range.mp hc; omega)
  rw [List.length_range] at h
  change (meterRowsAux ser (rows (cache io C p)) (rows (cache io C q)) (List.range (C+1))).2+2*(C+1)+1≤nodeUpper N C
  unfold nodeUpper
  omega

def meterLeaf (io : Bool) (w C : Nat) : List (List Bin)×Nat :=
  let R:=meterMap (fun c=>[leafBin io w c]) (List.range (C+1))
  (R.1,R.2+2*(C+1)+1)

theorem meterLeaf_exact (io : Bool) (w C : Nat) :
    (meterLeaf io w C).1=(List.range (C+1)).map (fun c=>[leafBin io w c]) ∧
    (meterLeaf io w C).2=4*(C+1)+2 := by
  simp only [meterLeaf,(meterMap_exact _ _).1,(meterMap_exact _ _).2,List.length_range]
  constructor
  · trivial
  · omega

theorem leaf_bound (N C : Nat) : 4*(C+1)+3≤nodeUpper N C+1 := by
  have h : 2≤rowUpper N C := by unfold rowUpper; omega
  have h' := Nat.mul_le_mul_left (C+1) h
  unfold nodeUpper
  omega

def meteredCache (io : Bool) (C : Nat) : (p : Plan) → Cache p × Nat
| .leaf w =>
  let R:=meterLeaf io w C
  (.leaf w R.1,R.2+1)
| .par p q =>
  let l:=meteredCache io C p
  let r:=meteredCache io C q
  let a:=meterRows false (rows l.1) (rows r.1) C
  (.par l.1 r.1 a.1,l.2+r.2+a.2+1)
| .ser p q =>
  let l:=meteredCache io C p
  let r:=meteredCache io C q
  let a:=meterRows true (rows l.1) (rows r.1) C
  (.ser l.1 r.1 a.1,l.2+r.2+a.2+1)

theorem meteredCache_exact (io : Bool) (C : Nat) (p : Plan) :
    (meteredCache io C p).1=cache io C p := by
  induction p with
  | leaf w => simp only [meteredCache,cache,(meterLeaf_exact io w C).1]
  | par p q ih iq => simp only [meteredCache,cache,ih,iq,meterRows_exact]
  | ser p q ih iq => simp only [meteredCache,cache,ih,iq,meterRows_exact]

theorem positive_leaves (p : Plan) : 0<GilbertIntervalConnection.leaves p := by
  induction p <;> simp_all [GilbertIntervalConnection.leaves] <;> omega

theorem meteredCache_bound (_field : K) (io : Bool) (C N : Nat) (p : Plan)
    (h : GilbertIntervalConnection.leaves p≤N) :
    (meteredCache io C p).2≤(2*GilbertIntervalConnection.leaves p-1)*(nodeUpper N C+1) := by
  induction p with
  | leaf w =>
    simp only [meteredCache,GilbertIntervalConnection.leaves,(meterLeaf_exact io w C).2]
    have h := leaf_bound N C
    simpa using h
  | par p q ih iq | ser p q ih iq =>
    have hp : GilbertIntervalConnection.leaves p≤N := by
      change GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q≤N at h; omega
    have hq : GilbertIntervalConnection.leaves q≤N := by
      change GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q≤N at h; omega
    have hL := ih hp
    have hR := iq hq
    have hPosP := positive_leaves p
    have hPosQ := positive_leaves q
    have hN0 := meterRows_bound (0:K) io false p q N C hp hq
    have hN1 := meterRows_bound (0:K) io true p q N C hp hq
    let U:=nodeUpper N C+1
    have hA : (2*GilbertIntervalConnection.leaves p-1)+(2*GilbertIntervalConnection.leaves q-1)+1=
      2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1 := by omega
    have hB : (2*GilbertIntervalConnection.leaves p-1)*U+(2*GilbertIntervalConnection.leaves q-1)*U+U=
      (2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*U := by
      rw [←hA,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    simp only [meteredCache,meteredCache_exact,GilbertIntervalConnection.leaves]
    dsimp [U] at hB
    omega

#print axioms meterRowsAux_exact
#print axioms meterRows_exact
#print axioms meterRowsAux_bound
#print axioms meterRows_bound
#print axioms meterLeaf_exact
#print axioms leaf_bound
#print axioms meteredCache_exact
#print axioms positive_leaves
#print axioms meteredCache_bound
end R198CacheMeter

