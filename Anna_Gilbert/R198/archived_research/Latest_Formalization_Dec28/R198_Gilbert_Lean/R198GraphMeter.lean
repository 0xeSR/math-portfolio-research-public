import R198BagMeter
import R198TreeOutputMeter
import R198RootMeter
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198GraphMeter
open Lean.Grind GilbertQ3 GilbertTreeCompiler GilbertBagCompiler GilbertTreeToPlan GilbertExecutableRepair GilbertCachedRepair
open R198CompilerSize R198CompilerTreeMeter R198BagMeter R198TreeOutputMeter R198RootMeter
variable {V : Type} [DecidableEq V]
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def meterRepairBags (L : List (List V)) (adj : V→V→Bool) (w : V→V→Nat) (io : Bool) :
    Option (RepairResult V)×Nat :=
  let a:=meterCompile L
  match a.1 with
  | none => (none,a.2+1)
  | some .empty | some (.single _) => (some (⟨.leaf 0,[],0,[]⟩ : RepairResult V),a.2+3)
  | some (.full t) =>
    let p:=meterPlan adj w t
    let E:=meterEdges adj t
    let r:=meterRepairValuesCached w E.1 io p.1
    (r.1.map (fun (q : Nat×List Nat)=>(⟨p.1,E.1,q.1,q.2⟩ : RepairResult V)),a.2+p.2+E.2+r.2+4)

theorem meterRepairBags_exact (L : List (List V)) (adj : V→V→Bool) (w : V→V→Nat) (io : Bool) :
    (meterRepairBags L adj w io).1=repairBagsCached L adj w io := by
  simp only [meterRepairBags,repairBagsCached,meterCompile_exact,meterPlan_exact,meterEdges_exact,meterRepairValues_exact]
  cases hs:compileBags L with
  | none=>rfl
  | some s=>
    cases s with
    | empty=>rfl
    | single x=>rfl
    | full t=>
      cases hr:repairValuesCached w (toEdges adj t) io (toPlan adj w t) <;> simp [hr]

def compileUpper (b : Nat) : Nat :=
  3*b*(introduceUpper (6*b) 3+1)+2*b+1

theorem compile_charge_bag_bound (L : List (List V)) (hSize : ∀ B∈L,B.length≤3) :
    (meterCompile L).2≤compileUpper L.length := by
  have hb:=bag_entries_bound L 3 hSize
  have hm:=meterCompile_bound L (6*L.length) 3 (by omega) hSize
  have hmul:=Nat.mul_le_mul_right (introduceUpper (6*L.length) 3+1) hb
  unfold compileUpper
  omega

def graphUpper (b N C : Nat) : Nat :=
  compileUpper b + 5*N + (2*N-1)*(2*N+3)+rootUpper N C+4

theorem meterRepairBags_bound (_field : K) (L : List (List V)) (adj : V→V→Bool) (w : V→V→Nat)
    (io : Bool) (hSize : ∀ B∈L,B.length≤3) :
    ∃ N C, N≤6*L.length ∧ C≤N ∧
      (meterRepairBags L adj w io).2≤graphUpper L.length N C := by
  let a:=meterCompile L
  have hA : a.2≤compileUpper L.length := compile_charge_bag_bound L hSize
  change ∃ N C,N≤6*L.length ∧ C≤N ∧ (match a.1 with
    | none=>(none,a.2+1)
    | some .empty | some (.single _)=>(some (⟨.leaf 0,[],0,[]⟩ : RepairResult V),a.2+3)
    | some (.full t)=>
      let p:=meterPlan adj w t
      let E:=meterEdges adj t
      let r:=meterRepairValuesCached w E.1 io p.1
      (r.1.map (fun (q : Nat×List Nat)=>(⟨p.1,E.1,q.1,q.2⟩ : RepairResult V)),a.2+p.2+E.2+r.2+4)).2≤graphUpper L.length N C
  cases ha:a.1 with
  | none=>
    refine ⟨0,0,by omega,by omega,?_⟩
    change a.2+1≤graphUpper L.length 0 0
    unfold graphUpper
    omega
  | some s=>
    have hs : compileBags L=some s := by rw [←meterCompile_exact];exact ha
    cases s with
    | empty=>
      refine ⟨0,0,by omega,by omega,?_⟩
      change a.2+3≤graphUpper L.length 0 0
      unfold graphUpper
      omega
    | single x=>
      refine ⟨0,0,by omega,by omega,?_⟩
      change a.2+3≤graphUpper L.length 0 0
      unfold graphUpper
      omega
    | full t=>
      let p:=meterPlan adj w t
      let E:=meterEdges adj t
      let r:=meterRepairValuesCached w E.1 io p.1
      let N:=treeN t
      let C:=E.1.length
      have hN : N≤6*L.length := by
        have hh:=compile_size L (.full t) hs
        have hb:=bag_entries_bound L 3 hSize
        change N≤2*bagEntries L at hh
        omega
      have hC : C≤N := by
        dsimp only [C,E,N]
        rw [meterEdges_exact]
        exact toEdges_size adj t
      have hP : p.2≤5*N := by
        have hh:=meterPlan_bound adj w t
        change p.2+1=5*N at hh
        omega
      have hE : E.2≤(2*N-1)*(2*N+3) := meterEdges_bound adj t N (Nat.le_refl _)
      have hR : r.2≤rootUpper N C := by
        have hh:=meterRepairValues_bound (0:K) w E.1 io p.1
        have hp : GilbertIntervalConnection.leaves p.1=N := by
          dsimp only [p,N]
          rw [meterPlan_exact,toPlan_leaves]
        rw [hp] at hh
        exact hh
      refine ⟨N,C,hN,hC,?_⟩
      change a.2+p.2+E.2+r.2+4≤graphUpper L.length N C
      unfold graphUpper
      omega

#print axioms meterRepairBags_exact
#print axioms compile_charge_bag_bound
#print axioms meterRepairBags_bound
end R198GraphMeter

