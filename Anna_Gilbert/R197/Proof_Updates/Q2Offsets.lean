import Q2Priority
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2Offsets
open Q2TraceBuild Q2ChosenTrace GilbertQ2Repair

def selectedOrigin (ops : Nat→Op) (init : State) (t : Nat) (n : Node) : Origin :=
  (chosen (ops t) (rows ops init t) t n).origin

theorem selected_origin_spec (ops : Nat→Op) (init : State) (t : Nat) (n : Node) :
    selectedOrigin ops init t n∈origins (ops t) n ∧
    rows ops init (t+1) n=(evaluate (rows ops init t) t n (selectedOrigin ops init t n)).label := by
  obtain ⟨a,ha,he⟩ := (chosen_spec (ops t) (rows ops init t) t n).1
  have hh : selectedOrigin ops init t n=a := congrArg Candidate.origin he
  exact ⟨hh.symm ▸ ha,hh.symm ▸ congrArg Candidate.label he⟩

def switches (ops : Nat→Op) (init : State) : Nat→Node→Nat
| 0,_ => 0
| t+1,n => match selectedOrigin ops init t n with
  | .born _ => 0
  | .ordinary j _ => switches ops init t (n.1,j)+(if j=n.2 then 0 else 1)
  | .mark j _ => switches ops init t (false,j)

def marks (ops : Nat→Op) (init : State) : Nat→Node→Nat
| 0,_ => 0
| t+1,n => match selectedOrigin ops init t n with
  | .born _ => 0
  | .ordinary j _ => marks ops init t (n.1,j)
  | .mark j _ => marks ops init t (false,j)+1

theorem distance_marks_zero (ops : Nat→Op) (init : State) (t : Nat) (i : Fin 3) :
    marks ops init t (false,i)=0 := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have hm := (selected_origin_spec ops init t (false,i)).1
    cases h : selectedOrigin ops init t (false,i) with
    | born v => simp [marks,h]
    | ordinary j d => simp [marks,h,ih]
    | mark j d =>
      rw [h] at hm
      have hh := mark_only_demand _ _ _ _ hm
      contradiction

theorem selected_marks_le_one (ops : Nat→Op) (init : State) (t : Nat) (n : Node) :
    marks ops init t n≤1 := by
  induction t generalizing n with
  | zero => simp [marks]
  | succ t ih =>
    cases h : selectedOrigin ops init t n with
    | born v => simp [marks,h]
    | ordinary j d => simpa [marks,h] using ih (n.1,j)
    | mark j d => simp [marks,h,distance_marks_zero]

abbrev Motion := Nat→Fin 3→Int

def motionPrefix (M : Motion) (i : Fin 3) : Nat→Int
| 0 => 0
| t+1 => motionPrefix M i t+M t i

def stay (M : Motion) (i : Fin 3) (a b : Nat) : Int := motionPrefix M i b-motionPrefix M i a

theorem stay_extend (M : Motion) (i : Fin 3) (a b : Nat) :
    stay M i a (b+1)=stay M i a b+M b i := by
  simp only [stay,motionPrefix]
  omega

theorem stay_zero (M : Motion) (i : Fin 3) (t : Nat) : stay M i t t=0 := by
  simp [stay]

def motion (o : Op) (i : Fin 3) : Int :=
  match o with
  | .keep c w => if i=c then 0 else w
  | .remove c q _ _ => if i=c then 0 else q
  | _ => 0

theorem other_ne (c i : Fin 3) (h : c≠i) : other c i≠i := by
  unfold other
  split
  · rename_i hh
    exact Ne.symm hh.2
  · split
    · rename_i hh
      exact Ne.symm hh.2
    · intro hi
      subst i
      rcases Q2Profiles.fin3_cases c with rfl|rfl|rfl <;> simp_all

theorem ordinary_stay_motion (o : Op) (i : Fin 3) (d : Int)
    (h : Origin.ordinary i d∈ordinaryArcs o i) : d=motion o i := by
  cases o with
  | idle => simpa [ordinaryArcs,motion] using h
  | lower c q => simpa [ordinaryArcs,motion] using h
  | keep c w => simpa [ordinaryArcs,motion] using h
  | remove c q K io =>
    by_cases h0 : i=c <;> simp [ordinaryArcs,motion,h0] at h ⊢
    exact h
  | upper c w =>
    by_cases h0 : i=c
    · simpa [ordinaryArcs,motion,h0] using h
    · simp [ordinaryArcs,motion,h0] at h ⊢
      rcases h with h|⟨he,_⟩
      · exact h
      · exact False.elim (other_ne c i (Ne.symm h0) he.symm)

def literal (o : Origin) : Int :=
  match o with
  | .born v => v
  | .ordinary _ d => d
  | .mark _ d => d

structure DictionaryOK (ops : Nat→Op) (init : State) (M : Motion) (T : Nat) (A : List Int) : Prop where
  zero : 0∈A
  initial : ∀ n,init n∈A
  origin : ∀ t<T,∀ n a,a∈origins (ops t) n → literal a∈A
  stay : ∀ i a b,a≤b→b≤T→stay M i a b∈A
  compatible : ∀ t<T,∀ i : Fin 3,M t i=motion (ops t) i

theorem offset_decomposition (ops : Nat→Op) (init : State) (M : Motion) (T : Nat) (A : List Int)
    (H : DictionaryOK ops init M T A) (t : Nat) (ht : t≤T) (n : Node) :
    ∃ L : List Int, ∃ a : Nat, a≤t ∧
      L.length≤1+2*(switches ops init t n+marks ops init t n) ∧
      (∀ v∈L,v∈A) ∧
      (rows ops init t n).value=L.sum+stay M n.2 a t := by
  induction t generalizing n with
  | zero =>
    exact ⟨[init n],0,Nat.le_refl _,by simp [switches,marks],by
      intro v hv
      have he : v=init n := by simpa using hv
      subst v;exact H.initial n,by simp [rows,stay_zero]⟩
  | succ t ih =>
    have hT : t<T := by omega
    have hspec := selected_origin_spec ops init t n
    cases h : selectedOrigin ops init t n with
    | born v =>
      have hv : v∈A := H.origin t hT n (.born v) (h ▸ hspec.1)
      refine ⟨[v],t+1,Nat.le_refl _,by simp [switches,marks,h],?_,?_⟩
      · intro x hx
        have he : x=v := by simpa using hx
        subst x; exact hv
      · rw [h] at hspec
        rw [hspec.2]
        simp [evaluate,makeBirth,stay_zero]
    | ordinary j d =>
      obtain ⟨L,a,ha,hlen,hmem,hval⟩ := ih (by omega) (n.1,j)
      have hd : d∈A := H.origin t hT n (.ordinary j d) (h ▸ hspec.1)
      have hlabel : (rows ops init (t+1) n).value=(rows ops init t (n.1,j)).value+d := by
        rw [h] at hspec
        rw [hspec.2]
        rfl
      by_cases hj : j=n.2
      · subst j
        have hor := (ordinary_shared (ops t) n.2 n.2 d n.1).mp (h ▸ hspec.1)
        have hmotion := ordinary_stay_motion (ops t) n.2 d hor
        have hM := (H.compatible t hT n.2).trans hmotion.symm
        refine ⟨L,a,by omega,?_,hmem,?_⟩
        · simp [switches,marks,h]
          exact hlen
        · rw [hlabel,hval,stay_extend,hM]
          dsimp
          omega
      · let L' := L++[stay M j a t,d]
        refine ⟨L',t+1,Nat.le_refl _,?_,?_,?_⟩
        · simp [L',switches,marks,h,hj]
          omega
        · intro v hv
          simp only [L',List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hv
          rcases hv with hv|hv|hv
          · exact hmem v hv
          · rw [hv]; exact H.stay j a t ha (by omega)
          · rw [hv]; exact hd
        · rw [hlabel,hval]
          simp [L',stay_zero]
          omega
    | mark j d =>
      obtain ⟨L,a,ha,hlen,hmem,hval⟩ := ih (by omega) (false,j)
      have hd : d∈A := H.origin t hT n (.mark j d) (h ▸ hspec.1)
      have hlabel : (rows ops init (t+1) n).value=(rows ops init t (false,j)).value+d := by
        rw [h] at hspec
        rw [hspec.2]
        rfl
      let L' := L++[stay M j a t,d]
      refine ⟨L',t+1,Nat.le_refl _,?_,?_,?_⟩
      · simp [L',switches,marks,h]
        omega
      · intro v hv
        simp only [L',List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hv
        rcases hv with hv|hv|hv
        · exact hmem v hv
        · rw [hv]; exact H.stay j a t ha (by omega)
        · rw [hv]; exact hd
      · rw [hlabel,hval]
        simp [L',stay_zero]
        omega

theorem short_value_word (ops : Nat→Op) (init : State) (M : Motion) (T : Nat) (A : List Int)
    (H : DictionaryOK ops init M T A) (t : Nat) (ht : t≤T) (n : Node)
    (hs : switches ops init t n≤20) :
    (rows ops init t n).value∈words A 50 := by
  obtain ⟨L,a,ha,hlen,hmem,hval⟩ := offset_decomposition ops init M T A H t ht n
  have hmarks := selected_marks_le_one ops init t n
  let L' := L++[stay M n.2 a t]
  have hL' : L'.length≤50 := by simp [L']; omega
  have hm : ∀ v∈L',v∈A := by
    intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · exact hmem v hv
    · have he : v=stay M n.2 a t := by simpa using hv
      subst v
      exact H.stay n.2 a t ha ht
  have hh := pad_sum_mem A L' 50 H.zero hL' hm
  have he : L'.sum=(rows ops init t n).value := by simp [L',hval]
  rwa [he] at hh

def slots : List (Fin 3) := List.finRange 3
def nodes : List Node := [false,true].flatMap fun b => slots.map (fun i => (b,i))

theorem node_mem (n : Node) : n∈nodes := by
  obtain ⟨s,i⟩ := n
  apply List.mem_flatMap.mpr
  exact ⟨s,by cases s <;> simp,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩

theorem nodes_length : nodes.length=6 := by decide

theorem origin_bound (o : Op) (n : Node) : (origins o n).length≤4 := by
  obtain ⟨s,i⟩ := n
  cases o with
  | idle => simp [origins,ordinaryArcs,freshArcs]
  | upper c w => cases s <;> by_cases h : i=c <;> simp [origins,ordinaryArcs,freshArcs,h]
  | lower c q => cases s <;> by_cases h : i=c <;> simp [origins,ordinaryArcs,freshArcs,h]
  | keep c w => cases s <;> by_cases h : i=c <;> simp [origins,ordinaryArcs,freshArcs,h]
  | remove c q K io => cases io <;> cases s <;> by_cases h : i=c <;>
      simp [origins,ordinaryArcs,freshArcs,h]

def opLiterals (o : Op) : List Int :=
  nodes.flatMap fun n => (origins o n).map literal

def motionLiterals (M : Motion) (T : Nat) : List Int :=
  (List.range (T+1)).flatMap fun a =>
    (List.range (T+1)).flatMap fun b =>
      slots.map fun i=>stay M i a b

def dictionary (init : State) (M : Motion) (T : Nat) (choices : Nat→List Op) : List Int :=
  [0] ++ nodes.map init ++
    ((List.range T).flatMap fun t => (choices t).flatMap opLiterals) ++ motionLiterals M T

theorem dictionary_valid (ops : Nat→Op) (init : State) (M : Motion) (T : Nat) (choices : Nat→List Op)
    (hchoices : ∀ t<T,ops t∈choices t)
    (hmotion : ∀ t<T,∀ i,M t i=motion (ops t) i) :
    DictionaryOK ops init M T (dictionary init M T choices) := by
  constructor
  · simp [dictionary]
  · intro n
    unfold dictionary
    have hh : init n∈nodes.map init := List.mem_map.mpr ⟨n,node_mem n,rfl⟩
    simp [hh]
  · intro t ht n a ha
    have h1 : literal a∈opLiterals (ops t) := List.mem_flatMap.mpr
      ⟨n,node_mem n,List.mem_map.mpr ⟨a,ha,rfl⟩⟩
    have h2 : literal a∈(choices t).flatMap opLiterals :=
      List.mem_flatMap.mpr ⟨ops t,hchoices t ht,h1⟩
    have h3 : literal a∈(List.range T).flatMap (fun k => (choices k).flatMap opLiterals) :=
      List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ht,h2⟩
    unfold dictionary
    simp [h3]
  · intro i a b ha hb
    have h1 : stay M i a b∈slots.map (fun j=>stay M j a b) :=
      List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    have h2 : stay M i a b∈(List.range (T+1)).flatMap (fun j=>slots.map (fun k=>stay M k a j)) :=
      List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),h1⟩
    have h3 : stay M i a b∈motionLiterals M T :=
      List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),h2⟩
    unfold dictionary
    simp [h3]
  · exact hmotion

theorem flatMap_bound {α β : Type} (L : List α) (f : α→List β) (C : Nat)
    (h : ∀ a∈L,(f a).length≤C) : (L.flatMap f).length≤L.length*C := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun a ha=>h a (by simp [ha]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem op_literals_bound (o : Op) : (opLiterals o).length≤24 := by
  have h := flatMap_bound nodes (fun n=>(origins o n).map literal) 4
    (fun n _=>by simpa using origin_bound o n)
  rw [nodes_length] at h
  exact h

theorem motion_literals_length (M : Motion) (T : Nat) :
    (motionLiterals M T).length=(T+1)*((T+1)*3) := by
  unfold motionLiterals
  rw [flatMap_const_len _ _ ((T+1)*3)]
  · simp
  · intro a _
    rw [flatMap_const_len _ _ 3]
    · simp
    · intro b _
      simp [slots]

theorem dictionary_length (init : State) (M : Motion) (T : Nat) (choices : Nat→List Op)
    (C : Nat) (hC : ∀ t<T,(choices t).length≤C) :
    (dictionary init M T choices).length≤7+T*(C*24)+(T+1)*((T+1)*3) := by
  have h : ((List.range T).flatMap fun t=>(choices t).flatMap opLiterals).length≤T*(C*24) := by
    have hh := flatMap_bound (List.range T) (fun t=>(choices t).flatMap opLiterals) (C*24)
      (fun t ht=>Nat.le_trans (flatMap_bound (choices t) opLiterals 24 (fun o _=>op_literals_bound o))
        (Nat.mul_le_mul_right _ (hC t (List.mem_range.mp ht))))
    simpa using hh
  unfold dictionary
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,nodes_length,
    motion_literals_length]
  omega

theorem actual_short_dictionary (ops : Nat→Op) (init : State) (M : Motion) (T : Nat)
    (choices : Nat→List Op) (C : Nat) (hC : ∀ t<T,(choices t).length≤C)
    (hchoices : ∀ t<T,ops t∈choices t) (hmotion : ∀ t<T,∀ i,M t i=motion (ops t) i) :
    let A := dictionary init M T choices
    A.length≤7+T*(C*24)+(T+1)*((T+1)*3) ∧
    ∀ t≤T,∀ n,switches ops init t n≤20 → (rows ops init t n).value∈words A 50 :=
  ⟨dictionary_length init M T choices C hC,
    fun t ht n hs=>short_value_word ops init M T _ (dictionary_valid ops init M T choices hchoices hmotion) t ht n hs⟩

#print axioms dictionary_valid
#print axioms dictionary_length
#print axioms actual_short_dictionary
#print axioms selected_origin_spec
#print axioms selected_marks_le_one
#print axioms ordinary_stay_motion
#print axioms offset_decomposition
#print axioms short_value_word
end Q2Offsets
