import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Basic
namespace LedgerCircuit
set_option maxRecDepth 20000
set_option maxHeartbeats 0
-- Exact original 112 signed basis amplitudes (i,j,i,j) and (i,j,j,i).
def tagAmp : List (Nat×Int):=
  (List.range 8).flatMap (fun i=>
    (List.range 8).flatMap (fun j=>
      if i=j then [] else [(i*512+j*64+i*8+j,1),(i*512+j*64+j*8+i,-1)]))
def bitTake (x:Nat) (positions:List Nat):Nat:=
  positions.foldl (fun acc p=>2*acc+if x.testBit (11-p) then 1 else 0) 0
def kept (m:Nat):List Nat:=[0,1,2]++((List.range 6).filter (fun k=>m.testBit k)).map (·+6)
def dropped (m:Nat):List Nat:=(List.range 12).filter (fun k=>!(kept m).contains k)

-- Sparse association lists; structural recursion permits kernel evaluation.
def insertGroup {V:Type} (p:Nat×V) : List (Nat×List V)→List (Nat×List V)
  | []=>[(p.1,[p.2])]
  | g::rest=>if g.1=p.1 then (g.1,p.2::g.2)::rest else g::insertGroup p rest
def grouped {V:Type} (xs:List (Nat×V)):List (Nat×List V):=
  xs.foldl (fun acc p=>insertGroup p acc) []

def projections (m:Nat):List (Nat×(Nat×Int)):=
  tagAmp.map (fun a=>(bitTake a.1 (dropped m),(bitTake a.1 (kept m),a.2)))
def tagColumns (m:Nat):List (Nat×List (Nat×Int)):=grouped (projections m)

def pairEntries (m:Nat):List (Nat×Int):=
  (tagColumns m).flatMap (fun col=>col.2.flatMap (fun a=>col.2.map (fun b=>(a.1*512+b.1,a.2*b.2))))

-- Partition the exact row-pair keys into disjoint blocks of eight rows.
-- This preserves each complete Gram entry and avoids resource-heavy global
-- sparse grouping in one kernel computation.
def gramShard (xs:List (Nat×Int)) (shard:Nat):List (Nat×Int):=
  (grouped (xs.filter (fun p=>p.1/4096=shard))).map (fun g=>(g.1,g.2.sum))
def shardCheck (xs:List (Nat×Int)) (shard:Nat):Int×Int:=
  let G:=gramShard xs shard
  (((G.filter (fun g=>g.1/512=g.1%512)).map Prod.snd).sum,
     (G.map (fun g=>g.2*g.2)).sum)
def nShards (m:Nat):Nat:=2^(kept m).length/8
def allShards (m:Nat):List (Int×Int):=
  (List.range (nShards m)).map (shardCheck (pairEntries m))
def gramTrace (m:Nat):Int:=((allShards m).map Prod.fst).sum
def gramPurity (m:Nat):Int:=((allShards m).map Prod.snd).sum

def oneSide (m:Nat):Bool:=(m%8=0)||(m/8=0)
def crossingMasks : List Nat:=(List.range 64).filter (fun m=> !oneSide m && !oneSide (63-m))
theorem tag_amplitude_count : tagAmp.length=112:=by decide
theorem tag_masks_count : crossingMasks.length=36:=by decide

-- Small certificate replay, no native_decide.
#print axioms tag_amplitude_count
#print axioms tag_masks_count
end LedgerCircuit
