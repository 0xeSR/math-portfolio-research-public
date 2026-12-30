import R198CacheMeter
import R198RecoveryMeter
import R198OutputMeter
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198RootMeter
open Lean.Grind GilbertQ3 GilbertCachedDP GilbertDPBacktrack GilbertCachedRepair GilbertOptimalRepair
open GilbertTraceGraph GilbertReturnedRepair GilbertPlanMetric
open R198ListMeter R198CacheMeter R198ScanMeter R198RecoveryMeter R198OutputMeter
variable {V : Type} [DecidableEq V]
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def meterRepairValuesCached (w : V→V→Nat) (E : EList V) (io : Bool) (p : Plan) :
    Option (Nat×List Nat)×Nat :=
  let C:=E.length
  let T:=meteredCache io C p
  let scan:=meterFirst (rows T.1)
  let base:=T.2+scan.2+C+5
  match scan.1 with
  | none => (none,base)
  | some c =>
    let R:=meteredRead (rows T.1) c
    match R.1.head? with
    | none => (none,base+R.2+1)
    | some i =>
      let back:=meteredRecover io T.1 c i.lo
      match back.1 with
      | none => (none,base+R.2+back.2+2)
      | some tr =>
        let out:=meterOutput p tr
        let maxW:=meterMax w E
        let cl:=meterMap (fun n=>min maxW.1 (max 1 n)) out.1
        (some (c,cl.1),base+R.2+back.2+out.2+maxW.2+cl.2+3)

omit [DecidableEq V] in
theorem meterRepairValues_exact (w : V→V→Nat) (E : EList V) (io : Bool) (p : Plan) :
    (meterRepairValuesCached w E io p).1=repairValuesCached w E io p := by
  unfold meterRepairValuesCached repairValuesCached
  simp only [meteredCache_exact,meterFirst_exact,meteredRead_exact,meteredRecover_exact,
    meterOutput_exact,(meterMax_exact _ _).1,(meterMap_exact _ _).1,clampOutput]
  cases hs:firstNonempty (rows (cache io E.length p)) with
  | none=>rfl
  | some c=>
    cases hr:(GilbertQ3.read (rows (cache io E.length p)) c).head? with
    | none=>simp [hr]
    | some i=>
      cases he:recoverCached io (cache io E.length p) c i.lo <;> simp [hr,he]

def rootUpper (N C : Nat) : Nat :=
  (2*N-1)*(R198CacheMeter.nodeUpper N C+1) +
  (2*N-1)*(recoveryNodeUpper N C+6) +
  (2*N-1)*(2*N+2) + 10*(C+1)+2*N+20

omit [DecidableEq V] in
theorem meterRepairValues_bound (_field : K) (w : V→V→Nat) (E : EList V) (io : Bool) (p : Plan) :
    (meterRepairValuesCached w E io p).2≤rootUpper (GilbertIntervalConnection.leaves p) E.length := by
  let N:=GilbertIntervalConnection.leaves p
  let C:=E.length
  let T:=meteredCache io C p
  let scan:=meterFirst (rows T.1)
  let base:=T.2+scan.2+C+5
  have hp : GilbertIntervalConnection.leaves p≤N := Nat.le_refl _
  have hT : T.2≤(2*N-1)*(R198CacheMeter.nodeUpper N C+1) :=
    meteredCache_bound (0:K) io C N p hp
  have hT' : T.1=cache io C p := meteredCache_exact io C p
  have hScan : scan.2≤2*(C+1)+1 := by
    change (meterFirst (rows T.1)).2≤2*(C+1)+1
    have hh:=meterFirst_bound (rows T.1)
    have hLen : (rows T.1).length=C+1 := by rw [hT',cache_rows,table_length]
    rw [hLen] at hh
    exact hh
  have hBase : base≤(2*N-1)*(R198CacheMeter.nodeUpper N C+1)+3*(C+1)+5 := by
    dsimp [base]
    omega
  change (match scan.1 with
    | none => (none,base)
    | some c =>
      let R:=meteredRead (rows T.1) c
      match R.1.head? with
      | none => (none,base+R.2+1)
      | some i =>
        let back:=meteredRecover io T.1 c i.lo
        match back.1 with
        | none => (none,base+R.2+back.2+2)
        | some tr =>
          let out:=meterOutput p tr
          let maxW:=meterMax w E
          let cl:=meterMap (fun n=>min maxW.1 (max 1 n)) out.1
          (some (c,cl.1),base+R.2+back.2+out.2+maxW.2+cl.2+3)).2≤rootUpper N C
  cases hs:scan.1 with
  | none=>
    change base≤rootUpper N C
    unfold rootUpper
    omega
  | some c=>
    have hCS : firstNonempty (rows T.1)=some c := by
      rw [←meterFirst_exact]; exact hs
    have hc : c≤C := by
      have hh:=nonempty_index ((scan_some (rows T.1) c).mp hCS).1
      rw [hT',cache_rows,table_length] at hh
      omega
    let R:=meteredRead (rows T.1) c
    have hR : R.2≤C+1 := Nat.le_trans (meteredRead_bound _ _) (by omega)
    change (match R.1.head? with
      | none => (none,base+R.2+1)
      | some i =>
        let back:=meteredRecover io T.1 c i.lo
        match back.1 with
        | none => (none,base+R.2+back.2+2)
        | some tr =>
          let out:=meterOutput p tr
          let maxW:=meterMax w E
          let cl:=meterMap (fun n=>min maxW.1 (max 1 n)) out.1
          (some (c,cl.1),base+R.2+back.2+out.2+maxW.2+cl.2+3)).2≤rootUpper N C
    cases hr:R.1.head? with
    | none=>
      change base+R.2+1≤rootUpper N C
      unfold rootUpper
      omega
    | some i=>
      let back:=meteredRecover io T.1 c i.lo
      have hRec : back.2≤(2*N-1)*(recoveryNodeUpper N C+6) := by
        dsimp only [back]
        rw [hT']
        exact meteredRecover_bound (0:K) io p N C c i.lo hp hc
      change (match back.1 with
        | none => (none,base+R.2+back.2+2)
        | some tr =>
          let out:=meterOutput p tr
          let maxW:=meterMax w E
          let cl:=meterMap (fun n=>min maxW.1 (max 1 n)) out.1
          (some (c,cl.1),base+R.2+back.2+out.2+maxW.2+cl.2+3)).2≤rootUpper N C
      cases he:back.1 with
      | none=>
        change base+R.2+back.2+2≤rootUpper N C
        unfold rootUpper
        omega
      | some tr=>
        let out:=meterOutput p tr
        let maxW:=meterMax w E
        let cl:=meterMap (fun n=>min maxW.1 (max 1 n)) out.1
        change base+R.2+back.2+out.2+maxW.2+cl.2+3≤rootUpper N C
        have hOut : out.2≤(2*N-1)*(2*N+2) := meteredOutput_bound p tr N hp
        have hLen : out.1.length≤N := by
          rw [meterOutput_exact]
          exact output_len_bound p tr
        have hMax : maxW.2=3*C+1 := (meterMax_exact w E).2
        have hCl : cl.2≤2*N+1 := by
          dsimp only [cl]
          rw [(meterMap_exact _ _).2]
          omega
        unfold rootUpper
        omega

#print axioms meterRepairValues_exact
#print axioms meterRepairValues_bound
end R198RootMeter

