import GilbertCachedDP
namespace GilbertCachedRepair
open GilbertPlanMetric GilbertQ3 GilbertOptimalRepair GilbertDPBacktrack GilbertTraceGraph GilbertReturnedRepair GilbertExecutableRepair GilbertTreeToPlan GilbertBagCompiler GilbertCachedDP
variable {V:Type} [DecidableEq V]
def repairValuesCached (w:V→V→Nat)(E:EList V)(io:Bool)(p:Plan):Option (Nat×List Nat):=do
 let C:=E.length
 let T:=cache io C p
 let c←firstNonempty (rows T)
 let i←(GilbertQ3.read (rows T) c).head?
 let tr←recoverCached io T c i.lo
 pure (c,clampOutput (maxInput w E) (outputValues p tr))
omit [DecidableEq V] in
theorem cached_values_exact (w:V→V→Nat)(E:EList V)(io:Bool)(p:Plan):
 repairValuesCached w E io p=repairValues w E io p:=by
 let C:=E.length
 let T:=cache io C p
 change (do let c←firstNonempty (rows T);let i←(GilbertQ3.read (rows T) c).head?;let tr←recoverCached io T c i.lo;pure (c,clampOutput (maxInput w E) (outputValues p tr)))=_
 have hT:rows T=table io p C:=cache_rows io C p
 rw[hT]
 unfold repairValues optimalBudget
 change (do let c←firstNonempty (table io p C);let i←(GilbertQ3.read (table io p C) c).head?;let tr←recoverCached io T c i.lo;pure (c,clampOutput (maxInput w E) (outputValues p tr)))=_
 cases h:firstNonempty (table io p C) with
 |none=>rfl
 |some c=>
   have hSc:=(scan_some (table io p C) c).mp h
   have hc:c≤C:=by have H:=nonempty_index hSc.1;rw[table_length] at H;omega
   change (do let i←(GilbertQ3.read (table io p C) c).head?;let tr←recoverCached io T c i.lo;pure (c,clampOutput (maxInput w E) (outputValues p tr)))=(do let i←(GilbertQ3.read (table io p C) c).head?;let tr←recover io p c i.lo;pure (c,clampOutput (maxInput w E) (outputValues p tr)))
   have hE:∀i:Bin,recoverCached io T c i.lo=recover io p c i.lo:=fun i=>recoverCached_exact io p C c i.lo hc
   cases hi:(GilbertQ3.read (table io p C) c).head? with
   |none=>rfl
   |some i=>simp[hE i]
def repairBagsCached (L:List (List V))(adj:V→V→Bool)(w:V→V→Nat)(io:Bool):Option (RepairResult V):=do
 let s←compileBags L
 match s with
 |.empty|.single _=>pure ⟨.leaf 0,[],0,[]⟩
 |.full t=>
   let p:=toPlan adj w t
   let E:=toEdges adj t
   let (c,ns)←repairValuesCached w E io p
   pure ⟨p,E,c,ns⟩
theorem cached_bags_exact (L:List (List V))(adj:V→V→Bool)(w:V→V→Nat)(io:Bool):
 repairBagsCached L adj w io=repairBags L adj w io:=by
 unfold repairBagsCached repairBags
 cases h:compileBags L with
 |none=>rfl
 |some s=>
   cases s with
   |empty|single _=>rfl
   |full t=>simp only[cached_values_exact] <;> rfl
end GilbertCachedRepair
#print axioms GilbertCachedRepair.cached_bags_exact
