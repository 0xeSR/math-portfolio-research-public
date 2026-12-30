import Q2TraceDictionary
namespace GilbertQ2LongDictionary
open GilbertQ2Repair GilbertQ2TraceDictionary
set_option autoImplicit false

def WordRep (A:List Int) (n:Nat) (x:Int) : Prop :=
  ∃ xs:List Int, xs.length≤n ∧ xs.sum=x ∧ ∀ v,v∈xs→v∈A

theorem rep_single (A:List Int) (x:Int) (hx:x∈A) : WordRep A 1 x := by
  refine ⟨[x],by simp,by simp,?_⟩
  intro v hv
  simpa using (List.mem_singleton.mp hv).symm ▸ hx

theorem rep_weaken (A:List Int) (n m:Nat) (x:Int) (hx:WordRep A n x) (h:n≤m) :
    WordRep A m x := by
  obtain ⟨xs,hlen,hsum,hmem⟩:=hx
  exact ⟨xs,by omega,hsum,hmem⟩

theorem rep_add (A:List Int) (n m:Nat) (x y:Int)
    (hx:WordRep A n x) (hy:WordRep A m y) : WordRep A (n+m) (x+y) := by
  obtain ⟨xs,hxl,hxs,hxm⟩:=hx
  obtain ⟨ys,hyl,hys,hym⟩:=hy
  refine ⟨xs++ys,?_,?_,?_⟩
  · simp only [List.length_append]; omega
  · rw [List.sum_append,hxs,hys]
  · intro v hv
    rcases List.mem_append.mp hv with h|h
    · exact hxm v h
    · exact hym v h

theorem list_sum_neg (xs:List Int) : (xs.map (fun x=>-x)).sum = -xs.sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem rep_neg (A:List Int) (n:Nat) (x:Int) (hx:WordRep A n x)
    (hneg:∀ v,v∈A→ -v∈A) : WordRep A n (-x) := by
  obtain ⟨xs,hlen,hsum,hmem⟩:=hx
  refine ⟨xs.map (fun v=>-v),by simpa,?_,?_⟩
  · rw [list_sum_neg,hsum]
  · intro v hv
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hv
    exact hneg q (hmem q hq)

theorem rep_sub (A:List Int) (n m:Nat) (x y:Int)
    (hx:WordRep A n x) (hy:WordRep A m y)
    (hneg:∀ v,v∈A→ -v∈A) : WordRep A (n+m) (x-y) := by
  have h:=rep_add A n m x (-y) hx (rep_neg A m y hy hneg)
  simpa only [Int.sub_eq_add_neg] using h

theorem rep_mem_words (A:List Int) (n:Int) (budget:Nat)
    (hzero:0∈A) (h:WordRep A budget n) : n∈words A budget := by
  obtain ⟨xs,hx,hs,hm⟩:=h
  rw [←hs]
  exact pad_sum_mem A xs budget hzero hx hm

theorem trace_rep (S:Nat→Slot→Int) (A:List Int) (T t:Nat) (i:Slot)
    (es:List Event) (hI:hasIntervals A S T) (hT:t+es.length≤T)
    (hv:valid S A t i es) :
    WordRep A (2*specials es+1) (total es) := by
  obtain ⟨l,r,_,hsum,hlen,hmem⟩:=trace_compress S A T t i es hI hT hv
  exact ⟨scheduled S t i l::r,hlen,hsum,hmem⟩

theorem short_tail_rep (S:Nat→Slot→Int) (A:List Int) (T t:Nat) (i:Slot)
    (es:List Event) (hI:hasIntervals A S T) (hT:t+es.length≤T)
    (hv:valid S A t i es) (hs:specials es≤2) :
    WordRep A 5 (total es) := by
  exact rep_weaken A (2*specials es+1) 5 (total es)
    (trace_rep S A T t i es hI hT hv) (by omega)

/- Same-layer prior meeting cancels its unbounded common coordinate:
four short tails each consume at most five atoms, and the mark
consumes one. The shared numerical value itself never enters the
polynomial dictionary. -/
theorem prior_meeting_difference (A:List Int) (V x y a b k D S : Int)
    (hx:WordRep A 5 x) (hy:WordRep A 5 y)
    (ha:WordRep A 5 a) (hb:WordRep A 5 b)
    (hk:k∈A) (hneg:∀ v,v∈A→ -v∈A)
    (hD:D=V+x+a) (hS:S=V+y-k+b) :
    WordRep A 21 (D-S) := by
  have h1:=rep_sub A 5 5 x y hx hy hneg
  have h2:=rep_add A 10 1 (x-y) k h1 (rep_single A k hk)
  have h3:=rep_add A 11 5 (x-y+k) a h2 ha
  have h4:=rep_sub A 16 5 (x-y+k+a) b h3 hb hneg
  have he:D-S=x-y+k+a-b := by omega
  rw [he]
  exact h4

/- If two earlier distance histories are disjoint, the later-born
one has at most one ordinary switch until the mark. Its birth and
the two short surrounding pieces give a simple value. -/
theorem later_born_simple (A:List Int) (birth pre mark post : Int)
    (hb:birth∈A) (hp:WordRep A 3 pre) (hm:mark∈A) (ht:WordRep A 5 post) :
    WordRep A 10 (birth+pre+mark+post) := by
  have h1:=rep_add A 1 3 birth pre (rep_single A birth hb) hp
  have h2:=rep_add A 4 1 (birth+pre) mark h1 (rep_single A mark hm)
  exact rep_add A 5 5 (birth+pre+mark) post h2 ht

/- A simultaneous common origin borne during the overlap has a
birth plus the two-switch initial tail. -/
theorem overlap_birth_simple (A:List Int) (birth tail:Int)
    (hb:birth∈A) (ht:WordRep A 5 tail) :
    WordRep A 6 (birth+tail) :=
  rep_add A 1 5 birth tail (rep_single A birth hb) ht

theorem center_simple_mem (W:List Int) (labels:List Nat)
    (extreme:Bool→Nat→Int→Int→Int) (x:Int) (hx:x∈W) :
    x∈centers W labels extreme := by
  simp only [centers,List.mem_append]
  exact Or.inl hx

theorem center_extreme_mem (W:List Int) (labels:List Nat)
    (extreme:Bool→Nat→Int→Int→Int) (k:Bool) (l:Nat) (h a:Int)
    (hl:l∈labels) (hh:h∈W) (ha:a∈W) :
    extreme k l h a∈centers W labels extreme := by
  simp only [centers,List.mem_append,List.mem_flatMap,List.mem_map]
  refine Or.inr ⟨k,?_,l,hl,h,hh,a,ha,rfl⟩
  cases k <;> simp

theorem tailDifference_mem (C W:List Int) (c a b:Int)
    (hc:c∈C) (ha:a∈W) (hb:b∈W) :
    c+a-b∈tailDifferences C W := by
  simp only [tailDifferences,List.mem_flatMap,List.mem_map]
  exact ⟨c,hc,a,ha,b,hb,rfl⟩

/- The global offset descriptions are now produced from actual
short trace sums (no assumption that their numerical magnitudes
are bounded), a center already encoded by simple cancellation or
an extremal value, and two terminal tails. -/
theorem long_difference_dictionary
    (A:List Int) (labels:List Nat) (extreme:Bool→Nat→Int→Int→Int)
    (c a b:Int) (hz:0∈A)
    (hc:WordRep A 50 c ∨
      ∃ k l h f,l∈labels∧WordRep A 50 h∧WordRep A 50 f∧c=extreme k l h f)
    (ha:WordRep A 29 a) (hb:WordRep A 29 b) :
    c+a-b∈tailDifferences (centers (words A 50) labels extreme) (words A 50) := by
  have hma:=rep_mem_words A a 50 hz (rep_weaken A 29 50 a ha (by decide))
  have hmb:=rep_mem_words A b 50 hz (rep_weaken A 29 50 b hb (by decide))
  apply tailDifference_mem _ _ c a b ?_ hma hmb
  rcases hc with h|h
  · exact center_simple_mem _ _ _ c (rep_mem_words A c 50 hz h)
  · obtain ⟨k,l,h,f,hl,hh,hf,rfl⟩:=h
    exact center_extreme_mem _ _ _ k l h f hl
      (rep_mem_words A h 50 hz hh) (rep_mem_words A f 50 hz hf)

/- The table may choose a reference separately for each row.
Including its index in the finite code costs only a factor six. -/
def chooseCodes (A:List (Bool×Int)) : List (Fin 6 × List (Bool×Int)) :=
  (List.ofFn (fun i:Fin 6=>i)).flatMap
    (fun ref => (enumWords A 6).map (fun w=>(ref,w)))

theorem chooseCodes_length (A:List (Bool×Int)) :
    (chooseCodes A).length=6*A.length^6 := by
  unfold chooseCodes
  rw [flatMap_const_len _ _ (A.length^6)
    (fun _ _=>by simp [enumWords_length])]
  simp

theorem variable_reference_count
    (rows:List Profile) (classification:Profile→Fin 6→Bool)
    (ref:Profile→Fin 6) (short longVals:List Int)
    (hn:rows.Nodup)
    (anti:∀ a,a∈rows→∀ b,b∈rows→dominates a b→a=b)
    (hs:∀ a,a∈rows→∀ i,classification a i=false→a i∈short)
    (hd:∀ a,a∈rows→∀ i,classification a i=true→a i-a (ref a)∈longVals) :
    rows.length≤6*(short.length+longVals.length)^6 := by
  let code := fun a:Profile => (ref a,rowCode (classification a) (ref a) a)
  have hcount:=counted_antichain rows code (chooseCodes (tagAlphabet short longVals)) hn ?_ ?_
  · simpa [chooseCodes_length,tagAlphabet] using hcount
  · intro a ha b hb he
    have hr:ref a=ref b:=congrArg Prod.fst he
    have hc:rowCode (classification a) (ref a) a=
        rowCode (classification b) (ref b) b:=congrArg Prod.snd he
    rw [←hr] at hc
    have hm:=(rowCode_matches (classification a) (classification b) (ref a) a b hc).2
    rcases same_code_comparable _ a b (ref a) hm with h|h
    · exact anti a ha b hb h
    · exact (anti b hb a ha h).symm
  · intro a ha
    have hm:=rowCode_mem short longVals (classification a) (ref a) a (hs a ha) (hd a ha)
    simp only [code,chooseCodes,List.mem_flatMap,List.mem_map,List.mem_ofFn]
    exact ⟨ref a,⟨ref a,rfl⟩,rowCode (classification a) (ref a) a,hm,rfl⟩

theorem variable_reference_dictionary_count
    (A:List Int) (labels:List Nat) (extreme:Bool→Nat→Int→Int→Int)
    (rows:List Profile) (classification:Profile→Fin 6→Bool) (ref:Profile→Fin 6)
    (hn:rows.Nodup)
    (anti:∀ a,a∈rows→∀ b,b∈rows→dominates a b→a=b)
    (hs:∀ a,a∈rows→∀ i,classification a i=false→a i∈words A 50)
    (hd:∀ a,a∈rows→∀ i,classification a i=true→
      a i-a (ref a)∈tailDifferences (centers (words A 50) labels extreme) (words A 50)) :
    rows.length≤6*(A.length^50+
      (A.length^50+2*labels.length*A.length^50*A.length^50)*A.length^50*A.length^50)^6 := by
  have h:=variable_reference_count rows classification ref (words A 50)
    (tailDifferences (centers (words A 50) labels extreme) (words A 50)) hn anti hs hd
  simpa only [tailDifferences_length,centers_length,words_length] using h

#print axioms prior_meeting_difference
#print axioms later_born_simple
#print axioms long_difference_dictionary
#print axioms variable_reference_dictionary_count
end GilbertQ2LongDictionary
