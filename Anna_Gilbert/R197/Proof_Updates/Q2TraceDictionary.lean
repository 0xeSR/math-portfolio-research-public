import Q2Principal
namespace GilbertQ2TraceDictionary
open GilbertQ2Repair
set_option autoImplicit false

/- A contiguous actual coordinate history. An ordinary stay at time t
has exactly the nominal slot-motion cost; a switch or mark contributes
one local constant. The recurrence proof supplies these hypotheses. -/
abbrev Slot := Fin 3
structure Event where
  special : Bool
  dest : Slot
  delta : Int

def scheduled (S:Nat→Slot→Int) (t:Nat) (i:Slot) : Nat→Int
  | 0 => 0
  | n+1 => S t i+scheduled S (t+1) i n

def total : List Event→Int
  | [] => 0
  | e::t => e.delta+total t

def specials : List Event→Nat
  | [] => 0
  | e::t => (if e.special then 1 else 0)+specials t

def valid (S:Nat→Slot→Int) (A:List Int) (t:Nat) (i:Slot) : List Event→Prop
  | [] => True
  | e::es =>
    (if e.special then e.delta∈A else e.dest=i ∧ e.delta=S t i) ∧
    valid S A (t+1) e.dest es

def intervalDict (S:Nat→Slot→Int) (T:Nat) : List Int :=
  (List.range (T+1)).flatMap (fun t =>
    (List.ofFn (fun i:Slot=>i)).flatMap (fun i =>
      (List.range (T+1)).map (fun len=>scheduled S t i len)))

theorem intervalDict_length (S:Nat→Slot→Int) (T:Nat) :
    (intervalDict S T).length=3*(T+1)*(T+1) := by
  unfold intervalDict
  rw [flatMap_const_len _ _ (3*(T+1))]
  · simp [Nat.mul_comm]
  · intro t _
    rw [flatMap_const_len _ _ (T+1) (fun _ _=>by simp)]
    simp

theorem scheduled_in_dict (S:Nat→Slot→Int) (T t len:Nat) (i:Slot)
    (ht:t≤T) (hl:len≤T) : scheduled S t i len∈intervalDict S T := by
  simp only [intervalDict,List.mem_flatMap,List.mem_map,List.mem_range,List.mem_ofFn]
  exact ⟨t,by omega,i,⟨i,rfl⟩,len,by omega,rfl⟩

def hasIntervals (A:List Int) (S:Nat→Slot→Int) (T:Nat) : Prop :=
  ∀ t i len,t+len≤T→scheduled S t i len∈A

theorem dict_includes_intervals (A:List Int) (S:Nat→Slot→Int) (T:Nat) :
    hasIntervals (A++intervalDict S T) S T := by
  intro t i len h
  simp only [List.mem_append]
  exact Or.inr (scheduled_in_dict S T t len i (by omega) (by omega))

/- The witness always starts with its maximal initial stay block,
possibly empty. Its tail contains the remaining blocks separated by
one local constant per special event. This construction compresses
arbitrarily many stays and does not bound the number of time steps. -/
theorem trace_compress (S:Nat→Slot→Int) (A:List Int) (T t:Nat) (i:Slot)
    (es:List Event) (hI:hasIntervals A S T) (hT:t+es.length≤T)
    (hv:valid S A t i es) :
    ∃ lead rest,
      lead≤es.length ∧
      (scheduled S t i lead::rest).sum=total es ∧
      (scheduled S t i lead::rest).length≤2*specials es+1 ∧
      (∀ x,x∈scheduled S t i lead::rest→x∈A) := by
  induction es generalizing t i with
  | nil =>
    refine ⟨0,[],by simp,by simp [scheduled,total],by simp [specials],?_⟩
    intro x hx
    have hzero:x=scheduled S t i 0 := by simpa using hx
    rw [hzero]
    exact hI t i 0 (by simpa using hT)
  | cons e es ih =>
    have hnext:t+1+es.length≤T := by simp only [List.length_cons] at hT; omega
    have he:(if e.special then e.delta∈A else e.dest=i∧e.delta=S t i) ∧
      valid S A (t+1) e.dest es:=hv
    obtain ⟨lead,rest,hlead,hsum,hlen,hmem⟩:=ih (t+1) e.dest hnext he.2
    by_cases hs:e.special=true
    · have hdelta:e.delta∈A := by simpa [hs] using he.1
      refine ⟨0,e.delta::scheduled S (t+1) e.dest lead::rest,by simp,?_,?_,?_⟩
      · simp only [scheduled,List.sum_cons,total] at hsum ⊢
        omega
      · simp only [List.length_cons,specials,hs,if_true] at hlen ⊢
        omega
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with hx|hx|hx
        · subst x; exact hI t i 0 (by omega)
        · subst x; exact hdelta
        · exact hmem x (by simpa only [List.mem_cons] using hx)
    · have hsf:e.special=false := by cases h:e.special <;> simp_all
      have hd:e.dest=i ∧ e.delta=S t i := by simpa [hsf] using he.1
      refine ⟨lead+1,rest,?_,?_,?_,?_⟩
      · simp only [List.length_cons]; omega
      · simp only [scheduled,List.sum_cons,total] at hsum ⊢
        rw [hd.1] at hsum
        omega
      · simp only [List.length_cons,specials,hsf,Bool.false_eq_true,if_false] at hlen ⊢
        omega
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with hx|hx
        · subst x; exact hI t i (lead+1) (by omega)
        · exact hmem x (List.mem_cons_of_mem _ hx)

/- A short trace including its birth uses at most 44 entries; a tail
after a common segment uses at most 29. The cap 50 is only for the
counting dictionary, not the actual solver. -/
theorem short_trace_dictionary (S:Nat→Slot→Int) (A:List Int) (T t:Nat) (i:Slot)
    (es:List Event) (b:Int) (hzero:0∈A) (hb:b∈A)
    (hI:hasIntervals A S T) (hT:t+es.length≤T)
    (hv:valid S A t i es) (hs:specials es≤21) :
    b+total es∈words A 50 := by
  obtain ⟨l,r,_,hsum,hlen,hmem⟩:=trace_compress S A T t i es hI hT hv
  let L:=b::scheduled S t i l::r
  have hL:L.length≤50 := by
    simp only [L,List.length_cons] at hlen ⊢
    omega
  have hsumL:L.sum=b+total es := by
    simp only [L,List.sum_cons] at hsum ⊢
    omega
  rw [←hsumL]
  apply pad_sum_mem A L 50 hzero hL
  intro x hx
  simp only [L,List.mem_cons] at hx
  rcases hx with h|h|h
  · simpa [h] using hb
  · exact hmem x (List.mem_cons.mpr (Or.inl h))
  · exact hmem x (List.mem_cons.mpr (Or.inr h))

theorem tail_trace_dictionary (S:Nat→Slot→Int) (A:List Int) (T t:Nat) (i:Slot)
    (es:List Event) (hzero:0∈A) (hI:hasIntervals A S T)
    (hT:t+es.length≤T) (hv:valid S A t i es) (hs:specials es≤14) :
    total es∈words A 50 := by
  obtain ⟨l,r,_,hsum,hlen,hmem⟩:=trace_compress S A T t i es hI hT hv
  rw [←hsum]
  apply pad_sum_mem A _ 50 hzero
  · omega
  · exact hmem

#print axioms intervalDict_length
#print axioms trace_compress
#print axioms short_trace_dictionary
#print axioms tail_trace_dictionary
end GilbertQ2TraceDictionary
