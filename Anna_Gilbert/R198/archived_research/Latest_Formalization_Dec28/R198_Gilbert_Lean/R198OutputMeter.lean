import R198ListMeter
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198OutputMeter
open GilbertQ3 GilbertDPBacktrack GilbertCachedDP GilbertOptimalRepair GilbertTraceGraph GilbertReturnedRepair R198ListMeter
open Lean.Grind
variable {V : Type}

def meterFirst : List (List Bin)→Option Nat×Nat
| []=>(none,1)
| r::rs=>
  if r=[] then let q:=meterFirst rs; (q.1.map Nat.succ,q.2+2)
  else (some 0,2)

theorem meterFirst_exact (L : List (List Bin)) : (meterFirst L).1=firstNonempty L := by
  induction L with
  | nil=>rfl
  | cons r rs ih=>
    by_cases h:r=[] <;> simp [meterFirst,firstNonempty,h,ih]

theorem meterFirst_bound (L : List (List Bin)) : (meterFirst L).2≤2*L.length+1 := by
  induction L with
  | nil=>simp [meterFirst]
  | cons r rs ih=>
    by_cases h:r=[] <;> simp [meterFirst,h] <;> omega

def meterMax (w : V→V→Nat) : GilbertPlanMetric.EList V→Nat×Nat
| []=>(1,1)
| e::E=>let q:=meterMax w E; (max (w e.1 e.2) q.1,q.2+3)

theorem meterMax_exact (w : V→V→Nat) (E : GilbertPlanMetric.EList V) :
    (meterMax w E).1=maxInput w E ∧ (meterMax w E).2=3*E.length+1 := by
  induction E with
  | nil=>exact ⟨rfl,rfl⟩
  | cons e E ih=>
    simp only [meterMax,maxInput,List.length_cons,ih.1,ih.2]
    constructor
    · trivial
    · omega

def meterOutput : Plan→Trace→List Nat×Nat
| .leaf w,.leaf x => (if w=0 then [] else [x],2)
| .par p q,.par _ l r =>
  let a:=meterOutput p l
  let b:=meterOutput q r
  let z:=meterAppend a.1 b.1
  (z.1,a.2+b.2+z.2+1)
| .ser p q,.ser _ _ _ l r =>
  let a:=meterOutput p l
  let b:=meterOutput q r
  let z:=meterAppend a.1 b.1
  (z.1,a.2+b.2+z.2+1)
| _,_ => ([],1)

theorem meterOutput_exact (p : Plan) (tr : Trace) : (meterOutput p tr).1=outputValues p tr := by
  induction p generalizing tr with
  | leaf w=>cases tr <;> rfl
  | par p q ih iq=>
    cases tr <;> simp [meterOutput,outputValues,(meterAppend_exact _ _).1,ih,iq]
  | ser p q ih iq=>
    cases tr <;> simp [meterOutput,outputValues,(meterAppend_exact _ _).1,ih,iq]

theorem output_len_bound (p : Plan) (tr : Trace) :
    (outputValues p tr).length≤GilbertIntervalConnection.leaves p := by
  induction p generalizing tr with
  | leaf w=>
    cases tr <;> simp [outputValues,GilbertIntervalConnection.leaves]
    split <;> simp
  | par p q ih iq=>
    cases tr <;> simp [outputValues,GilbertIntervalConnection.leaves]
    exact Nat.add_le_add (ih _) (iq _)
  | ser p q ih iq=>
    cases tr <;> simp [outputValues,GilbertIntervalConnection.leaves]
    exact Nat.add_le_add (ih _) (iq _)

theorem meteredOutput_bound (p : Plan) (tr : Trace) (N : Nat)
    (h : GilbertIntervalConnection.leaves p≤N) :
    (meterOutput p tr).2≤(2*GilbertIntervalConnection.leaves p-1)*(2*N+2) := by
  have hPos : ∀ p : Plan,0<GilbertIntervalConnection.leaves p := by
    intro p; induction p <;> simp_all [GilbertIntervalConnection.leaves] <;> omega
  induction p generalizing tr with
  | leaf w=>cases tr <;> simp [meterOutput,GilbertIntervalConnection.leaves] <;> omega
  | par p q ih iq =>
    have hp : GilbertIntervalConnection.leaves p≤N := by
      change GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q≤N at h;omega
    have hq : GilbertIntervalConnection.leaves q≤N := by
      change GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q≤N at h;omega
    have hP:=hPos p
    have hQ:=hPos q
    let U:=2*N+2
    have hEq:2*GilbertIntervalConnection.leaves p-1+(2*GilbertIntervalConnection.leaves q-1)+1=
      2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1 := by omega
    have hMul:(2*GilbertIntervalConnection.leaves p-1)*U+(2*GilbertIntervalConnection.leaves q-1)*U+U=
      (2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*U := by
      rw [←hEq,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    cases tr with
    | par a l r =>
      have hL:=ih l hp
      have hR:=iq r hq
      have hLen : (meterOutput p l).1.length≤N := by
        rw [meterOutput_exact]
        exact Nat.le_trans (output_len_bound p l) hp
      change (meterOutput p l).2+(meterOutput q r).2+
        (meterAppend (meterOutput p l).1 (meterOutput q r).1).2+1≤_
      rw [(meterAppend_exact _ _).2]
      change _≤(2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*U
      dsimp [U] at hMul ⊢
      omega
    | leaf x =>
      change 1≤(2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*(2*N+2)
      exact Nat.mul_le_mul (by omega : 1≤2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1) (by omega : 1≤2*N+2)
    | ser a u v l r =>
      change 1≤(2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*(2*N+2)
      exact Nat.mul_le_mul (by omega : 1≤2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1) (by omega : 1≤2*N+2)
  | ser p q ih iq =>
    have hp : GilbertIntervalConnection.leaves p≤N := by
      change GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q≤N at h;omega
    have hq : GilbertIntervalConnection.leaves q≤N := by
      change GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q≤N at h;omega
    have hP:=hPos p
    have hQ:=hPos q
    let U:=2*N+2
    have hEq:2*GilbertIntervalConnection.leaves p-1+(2*GilbertIntervalConnection.leaves q-1)+1=
      2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1 := by omega
    have hMul:(2*GilbertIntervalConnection.leaves p-1)*U+(2*GilbertIntervalConnection.leaves q-1)*U+U=
      (2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*U := by
      rw [←hEq,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    cases tr with
    | ser a u v l r =>
      have hL:=ih l hp
      have hR:=iq r hq
      have hLen : (meterOutput p l).1.length≤N := by
        rw [meterOutput_exact]
        exact Nat.le_trans (output_len_bound p l) hp
      change (meterOutput p l).2+(meterOutput q r).2+
        (meterAppend (meterOutput p l).1 (meterOutput q r).1).2+1≤_
      rw [(meterAppend_exact _ _).2]
      change _≤(2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*U
      dsimp [U] at hMul ⊢
      omega
    | leaf x =>
      change 1≤(2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*(2*N+2)
      exact Nat.mul_le_mul (by omega : 1≤2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1) (by omega : 1≤2*N+2)
    | par a l r =>
      change 1≤(2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1)*(2*N+2)
      exact Nat.mul_le_mul (by omega : 1≤2*(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)-1) (by omega : 1≤2*N+2)

#print axioms meterFirst_exact
#print axioms meterFirst_bound
#print axioms meterMax_exact
#print axioms meterOutput_exact
#print axioms output_len_bound
#print axioms meteredOutput_bound
end R198OutputMeter

