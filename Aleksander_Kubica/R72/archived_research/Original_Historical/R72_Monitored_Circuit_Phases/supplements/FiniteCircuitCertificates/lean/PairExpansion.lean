import QubitTagGram
namespace LedgerCircuit
def expandColumns (cols:List (Nat×List (Nat×Int))):List (Nat×Int):=
  cols.flatMap (fun col=>col.2.flatMap (fun a=>col.2.map (fun b=>(a.1*512+b.1,a.2*b.2))))

theorem pairEntries_expand (m:Nat):pairEntries m=expandColumns (tagColumns m):=rfl
theorem expand_append (a b:List (Nat×List (Nat×Int))):
    expandColumns (a++b)=expandColumns a++expandColumns b:=by
  simp [expandColumns,List.flatMap_append]

-- Row-pair key injectivity in the exact address range.
theorem row_pair_key_injective (a b c d:Nat) (hb:b<512) (hd:d<512)
    (he:a*512+b=c*512+d):a=c∧b=d:=by omega

#print axioms pairEntries_expand
#print axioms expand_append
#print axioms row_pair_key_injective
end LedgerCircuit
