import QubitTagGram
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
namespace LedgerCircuit
set_option linter.unusedSimpArgs false
universe u
variable {V:Type}

def flattenGroups (gs:List (Nat×List V)):List (Nat×V):=
  gs.flatMap (fun g=>g.2.map (fun v=>(g.1,v)))

theorem flatten_insert (p:Nat×V) (gs:List (Nat×List V)):
    (flattenGroups (insertGroup p gs)).Perm (p::flattenGroups gs):=by
  induction gs with
  | nil=>simp [flattenGroups,insertGroup]
  | cons g rest ih=>
    rcases g with ⟨k,vs⟩
    rcases p with ⟨a,v⟩
    by_cases h:k=a
    · subst k;simp [insertGroup,flattenGroups]
    · simp only [insertGroup,Prod.fst,Prod.snd,if_neg h,flattenGroups,List.flatMap_cons] at *
      have hp:=List.Perm.append_left (vs.map (fun v=>(k,v))) ih
      exact hp.trans List.perm_middle

theorem flatten_fold (xs:List (Nat×V)) (gs:List (Nat×List V)):
    (flattenGroups (xs.foldl (fun acc p=>insertGroup p acc) gs)).Perm
    (xs.reverse++flattenGroups gs):=by
  induction xs generalizing gs with
  | nil=>simp
  | cons p rest ih=>
    simp only [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (ih (insertGroup p gs)).trans (List.Perm.append_left rest.reverse (flatten_insert p gs))

theorem grouping_preserves_entries (xs:List (Nat×V)):
    (flattenGroups (grouped xs)).Perm xs:=by
  unfold grouped
  have h:=flatten_fold xs []
  simp [flattenGroups] at h
  exact h

theorem insert_key_mem (p:Nat×V) (gs:List (Nat×List V)) (k:Nat):
    k∈(insertGroup p gs).map Prod.fst↔k=p.1∨k∈gs.map Prod.fst:=by
  induction gs with
  | nil=>simp [insertGroup]
  | cons g rest ih=>
    rcases g with ⟨a,vs⟩
    by_cases h:a=p.1
    · simp [insertGroup,h]
    · simp [insertGroup,h,ih,or_assoc,or_left_comm,or_comm]

theorem insert_keys_nodup (p:Nat×V) (gs:List (Nat×List V))
    (h:List.Nodup (gs.map Prod.fst)):
    List.Nodup ((insertGroup p gs).map Prod.fst):=by
  induction gs with
  | nil=>simp [insertGroup]
  | cons g rest ih=>
    rcases g with ⟨a,vs⟩
    simp only [List.map_cons,Prod.fst,List.nodup_cons] at h
    by_cases he:a=p.1
    · simpa [insertGroup,he] using h
    · simp only [insertGroup,Prod.fst,if_neg he,List.map_cons,List.nodup_cons]
      constructor
      · rw [insert_key_mem]
        exact fun hh=>hh.elim he h.1
      · exact ih h.2

theorem fold_keys_nodup (xs:List (Nat×V)) (gs:List (Nat×List V))
    (h:List.Nodup (gs.map Prod.fst)):
    List.Nodup ((xs.foldl (fun acc p=>insertGroup p acc) gs).map Prod.fst):=by
  induction xs generalizing gs with
  | nil=>exact h
  | cons p rest ih=>
    exact ih (insertGroup p gs) (insert_keys_nodup p gs h)

theorem grouping_unique_keys (xs:List (Nat×V)):List.Nodup ((grouped xs).map Prod.fst):=by
  exact fold_keys_nodup xs [] (by simp)

-- Every grouped entry's sum is the corresponding original coefficient sum.
def entryValue (xs:List (Nat×Int)) (k:Nat):Int:=
    (xs.map (fun p=>if p.1=k then p.2 else 0)).sum
def groupValue (gs:List (Nat×List Int)) (k:Nat):Int:=
    (gs.map (fun g=>if g.1=k then g.2.sum else 0)).sum

theorem flatten_value (gs:List (Nat×List Int)) (k:Nat):
    entryValue (flattenGroups gs) k=groupValue gs k:=by
  induction gs with
  | nil=>simp [entryValue,flattenGroups,groupValue]
  | cons g rest ih=>
    rcases g with ⟨a,vs⟩
    unfold entryValue groupValue flattenGroups at *
    simp [List.map_append,List.sum_append,ih]
    by_cases h:a=k
    · simp [h,Function.comp_def]
    · simp [h,Function.comp_def]

theorem grouping_exact_value (xs:List (Nat×Int)) (k:Nat):
    groupValue (grouped xs) k=entryValue xs k:=by
  rw [←flatten_value]
  exact ((grouping_preserves_entries xs).map (fun p=>if p.1=k then p.2 else 0)).sum_eq

theorem gram_shard_preserves_key (xs:List (Nat×Int)) (k shard:Nat)
    (h:k/4096=shard):
    entryValue (gramShard xs shard) k=entryValue xs k:=by
  unfold gramShard
  have hh:entryValue ((grouped (xs.filter (fun p=>p.1/4096=shard))).map
      (fun g=>(g.1,g.2.sum))) k=groupValue (grouped (xs.filter (fun p=>p.1/4096=shard))) k:=by
    simp [entryValue,groupValue,List.map_map,Function.comp_def]
  rw [hh,grouping_exact_value]
  clear hh
  unfold entryValue
  induction xs with
  | nil=>simp
  | cons p rest ih=>
    rcases p with ⟨a,v⟩
    by_cases ha:a=k
    · subst a;simp [h,ih]
    · by_cases hs:a/4096=shard <;> simp [ha,hs,ih]

#print axioms flatten_insert
#print axioms flatten_fold
#print axioms grouping_preserves_entries
#print axioms insert_key_mem
#print axioms insert_keys_nodup
#print axioms fold_keys_nodup
#print axioms grouping_unique_keys
#print axioms flatten_value
#print axioms grouping_exact_value
#print axioms gram_shard_preserves_key
end LedgerCircuit
