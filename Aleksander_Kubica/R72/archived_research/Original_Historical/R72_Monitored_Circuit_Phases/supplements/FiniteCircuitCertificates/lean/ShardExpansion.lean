import QubitTagGram
namespace LedgerCircuit
def shardFromList (xs:List (Nat×Int)):Int×Int:=
  let G:=(grouped xs).map (fun g=>(g.1,g.2.sum))
  (((G.filter (fun g=>g.1/512=g.1%512)).map Prod.snd).sum,
     (G.map (fun g=>g.2*g.2)).sum)

theorem shardCheck_filter (xs:List (Nat×Int)) (s:Nat):
  shardCheck xs s=shardFromList (xs.filter (fun p=>p.1/4096=s)):=rfl

#print axioms shardCheck_filter
end LedgerCircuit
