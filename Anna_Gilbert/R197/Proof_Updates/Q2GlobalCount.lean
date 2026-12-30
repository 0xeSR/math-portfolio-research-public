import Q2SignedDictionary
namespace GilbertQ2GlobalCount
open GilbertQ2Repair GilbertQ2LongDictionary GilbertQ2SignedDictionary
set_option autoImplicit false

/- Canonical reference choice is not assumed in the final count.
   If no coordinate is long, use any slot and the short code alone. -/
def reference (isLong:Profile→Fin 6→Bool) (p:Profile) : Fin 6 :=
  ((List.ofFn (fun i:Fin 6=>i)).find? (isLong p)).getD 0

theorem reference_long (isLong:Profile→Fin 6→Bool) (p:Profile) (i:Fin 6)
    (hi:isLong p i=true) : isLong p (reference isLong p)=true := by
  let L:=List.ofFn (fun i:Fin 6=>i)
  have hm:i∈L:=by simp [L]; omega
  unfold reference
  cases h:L.find? (isLong p) with
  | none =>
    have hn:=List.find?_eq_none.mp h i hm
    simp [hi] at hn
  | some j =>
    have hj:=List.find?_some h
    simpa [L,h] using hj

theorem principal_table_count
    (atoms:List Int) (labels:List Nat) (extreme:Bool→Nat→Int→Int→Int)
    (rows:List Profile) (isLong:Profile→Fin 6→Bool)
    (hn:rows.Nodup)
    (anti:∀ a,a∈rows→∀ b,b∈rows→dominates a b→a=b)
    (short:∀ a,a∈rows→∀ i,isLong a i=false→a i∈words atoms 50)
    (pair:∀ a,a∈rows→∀ i j,isLong a i=true→isLong a j=true→
      a i-a j∈tailDifferences (signedCenters (centers (words atoms 50) labels extreme)) (words atoms 50)) :
    rows.length≤6*(atoms.length^50+
      (2*(atoms.length^50+2*labels.length*atoms.length^50*atoms.length^50))*atoms.length^50*atoms.length^50)^6 := by
  apply signed_profile_dictionary_count atoms labels extreme rows isLong (reference isLong) hn anti short
  intro a ha i hi
  exact pair a ha i (reference isLong a) hi (reference_long isLong a i hi)

#print axioms reference_long
#print axioms principal_table_count
end GilbertQ2GlobalCount
