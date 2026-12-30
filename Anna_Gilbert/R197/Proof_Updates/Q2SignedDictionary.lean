import Q2CenterPrincipal
namespace GilbertQ2SignedDictionary
open GilbertQ2Repair GilbertQ2LongDictionary
set_option autoImplicit false
set_option maxHeartbeats 4000000

def signedCenters (C:List Int) : List Int := C++C.map (fun x=>-x)

theorem signedCenters_length (C:List Int) : (signedCenters C).length=2*C.length := by simp [signedCenters];omega

theorem positive_center (C:List Int) (x:Int) (h:x∈C) : x∈signedCenters C := by simp [signedCenters,h]
theorem negative_center (C:List Int) (x:Int) (h:x∈C) : -x∈signedCenters C := by
  simp only [signedCenters,List.mem_append,List.mem_map]
  exact Or.inr ⟨x,h,rfl⟩

/- The signed difference can be oriented either way: mixed centers
   are initially positive D+R; the corresponding negative center is
   explicitly included. Same-layer center zero is a simple value. -/
theorem actual_pair_difference (atoms:List Int) (labels:List Nat) (extreme:Bool→Nat→Int→Int→Int)
    (left right c l r:Int) (hz:0∈atoms)
    (hc:c∈centers (words atoms 50) labels extreme∨-c∈centers (words atoms 50) labels extreme)
    (hl:WordRep atoms 29 l) (hr:WordRep atoms 29 r) (he:left-right=c+l-r) :
    left-right∈tailDifferences (signedCenters (centers (words atoms 50) labels extreme)) (words atoms 50) := by
  rw [he]
  have hL:=rep_mem_words atoms l 50 hz (rep_weaken _ 29 50 _ hl (by decide))
  have hR:=rep_mem_words atoms r 50 hz (rep_weaken _ 29 50 _ hr (by decide))
  apply tailDifference_mem _ _ c l r ?_ hL hR
  rcases hc with h|h
  · exact positive_center _ c h
  · have hh:=negative_center _ (-c) h
    simpa using hh

theorem signed_profile_dictionary_count
    (A:List Int) (labels:List Nat) (extreme:Bool→Nat→Int→Int→Int)
    (rows:List Profile) (classification:Profile→Fin 6→Bool) (ref:Profile→Fin 6)
    (hn:rows.Nodup)
    (anti:∀ a,a∈rows→∀ b,b∈rows→dominates a b→a=b)
    (hs:∀ a,a∈rows→∀ i,classification a i=false→a i∈words A 50)
    (hd:∀ a,a∈rows→∀ i,classification a i=true→
      a i-a (ref a)∈tailDifferences (signedCenters (centers (words A 50) labels extreme)) (words A 50)) :
    rows.length≤6*(A.length^50+
      (2*(A.length^50+2*labels.length*A.length^50*A.length^50))*A.length^50*A.length^50)^6 := by
  have h:=variable_reference_count rows classification ref (words A 50)
    (tailDifferences (signedCenters (centers (words A 50) labels extreme)) (words A 50)) hn anti hs hd
  simpa only [tailDifferences_length,signedCenters_length,centers_length,words_length] using h

#print axioms actual_pair_difference
#print axioms signed_profile_dictionary_count
end GilbertQ2SignedDictionary
