import Q2History
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2Tails
open Q2TraceBuild Q2ChosenTrace Q2Offsets Q2History GilbertQ2Repair Q2Disjoint

theorem history_value_step {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (k : Nat) (hk : H.start≤k) (hT : k<T) :
    (rows ops init (k+1) (H.path (k+1))).value =
      (rows ops init k (H.path k)).value+H.delta k := by
  rcases H.steps k hk hT with h|h
  · have hv := ordinary_value h.2
    rw [←rows_numeric,←rows_numeric] at hv
    have hnode : ((H.path k).1,(H.path k).2)=H.path k := Prod.eta _
    have hnode' : ((H.path k).1,(H.path (k+1)).2)=H.path (k+1) := by rw [h.1]
    rw [hnode,hnode'] at hv
    exact hv
  · have hv := selected_origin_spec ops init k (H.path (k+1))
    rw [h.2] at hv
    have he := congrArg Label.value hv.2
    change (rows ops init (k+1) (H.path (k+1))).value=
      (rows ops init k (false,(H.path k).2)).value+H.delta k at he
    have hh : (false,(H.path k).2)=H.path k := by rw [←h.1.1]
    rwa [hh] at he

theorem segment_decompose {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (M : Motion) (A : List Int) (hD : DictionaryOK ops init M T A)
    (a b : Nat) (ha : H.start≤a) (hab : a≤b) (hb : b≤T) :
    ∃ L : List Int, ∃ c, a≤c ∧ c≤b ∧
      L.length≤2*(hits (SwitchAt H.path) a (b-a)+hits (MarkAt H.path) a (b-a)) ∧
      (∀ v∈L,v∈A) ∧
      (rows ops init b (H.path b)).value-(rows ops init a (H.path a)).value=L.sum+stay M (H.path b).2 c b := by
  have aux (len : Nat) (hL : a+len≤T) :
      ∃ L : List Int, ∃ c, a≤c ∧ c≤a+len ∧
        L.length≤2*(hits (SwitchAt H.path) a len+hits (MarkAt H.path) a len) ∧
        (∀ v∈L,v∈A) ∧
        (rows ops init (a+len) (H.path (a+len))).value-(rows ops init a (H.path a)).value=
          L.sum+stay M (H.path (a+len)).2 c (a+len) := by
    induction len with
    | zero =>
      refine ⟨[],a,Nat.le_refl _,by omega,by simp [hits],by simp,?_⟩
      simp [stay_zero]
    | succ len ih =>
      let k := a+len
      have hkt : k<T := by unfold k; omega
      have hka : H.start≤k := by unfold k; omega
      obtain ⟨L,c,hac,hck,hlen,hmem,hval⟩ := ih (by omega)
      have hstep := H.steps k hka hkt
      have hv := history_value_step H k hka hkt
      have htime : a+(len+1)=k+1 := by unfold k;omega
      rw [hits_succ,hits_succ,htime]
      change ∃ L : List Int,∃ c,a≤c ∧ c≤k+1 ∧
        L.length≤2*((hits (SwitchAt H.path) a len+if SwitchAt H.path k then 1 else 0)+
          (hits (MarkAt H.path) a len+if MarkAt H.path k then 1 else 0)) ∧
        (∀ v∈L,v∈A) ∧
        (rows ops init (k+1) (H.path (k+1))).value-(rows ops init a (H.path a)).value=
          L.sum+stay M (H.path (k+1)).2 c (k+1)
      have hval' : (rows ops init k (H.path k)).value-(rows ops init a (H.path a)).value=
          L.sum+stay M (H.path k).2 c k := hval
      rcases hstep with hs|hm
      · have hNoMark : ¬MarkAt H.path k := by
          intro hh
          have hfalse : false=true := hh.1.symm.trans (hs.1.trans hh.2)
          cases hfalse
        by_cases hPair : (H.path k).2=(H.path (k+1)).2
        · have hNoSwitch : ¬SwitchAt H.path k := fun hh=>hh.2 hPair
          have hOrd : Origin.ordinary (H.path k).2 (H.delta k)∈ordinaryArcs (ops k) (H.path k).2 := by
            have hh := ordinary_available hs.2
            rwa [←hPair] at hh
          have hDelta := ordinary_stay_motion (ops k) (H.path k).2 (H.delta k) hOrd
          have hM := (hD.compatible k hkt (H.path k).2).trans hDelta.symm
          refine ⟨L,c,hac,by omega,?_,hmem,?_⟩
          · simpa [hNoSwitch,hNoMark] using hlen
          · rw [←hPair,stay_extend,hM,hv]
            omega
        · have hYes : SwitchAt H.path k := ⟨hs.1,hPair⟩
          have hdelta : H.delta k∈A := by
            have hO := ordinary_available hs.2
            exact hD.origin k hkt ((H.path k).1,(H.path (k+1)).2) (.ordinary (H.path k).2 (H.delta k))
              ((ordinary_shared _ _ _ _ _).mpr hO)
          let L' := L++[stay M (H.path k).2 c k,H.delta k]
          refine ⟨L',k+1,by omega,Nat.le_refl _,?_,?_,?_⟩
          · simp [L',hYes,hNoMark]
            omega
          · intro v hv
            simp only [L',List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hv
            rcases hv with hv|hv|hv
            · exact hmem v hv
            · rw [hv]; exact hD.stay _ _ _ hck (by omega)
            · rw [hv]; exact hdelta
          · rw [hv]
            simp [L',stay_zero]
            omega
      · have hNoSwitch : ¬SwitchAt H.path k := by
          intro hh
          have hfalse : false=true := hm.1.1.symm.trans (hh.1.trans hm.1.2)
          cases hfalse
        have hdelta : H.delta k∈A := by
          have hO := (selected_origin_spec ops init k (H.path (k+1))).1
          rw [hm.2] at hO
          exact hD.origin k hkt (H.path (k+1)) (.mark (H.path k).2 (H.delta k)) hO
        let L' := L++[stay M (H.path k).2 c k,H.delta k]
        refine ⟨L',k+1,by omega,Nat.le_refl _,?_,?_,?_⟩
        · simp [L',hNoSwitch,hm.1]
          omega
        · intro v hv
          simp only [L',List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hv
          rcases hv with hv|hv|hv
          · exact hmem v hv
          · rw [hv]; exact hD.stay _ _ _ hck (by omega)
          · rw [hv]; exact hdelta
        · rw [hv]
          simp [L',stay_zero]
          omega
  have h := aux (b-a) (by omega)
  rwa [show a+(b-a)=b by omega] at h

theorem mark_segment_bound {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (a b : Nat) (ha : H.start≤a) (hab : a≤b) (hb : b≤T) :
    hits (MarkAt H.path) a (b-a)≤1 := by
  have h1 := hits_split (MarkAt H.path) H.start (a-H.start) (T-a)
  rw [show (a-H.start)+(T-a)=T-H.start by omega,show H.start+(a-H.start)=a by omega,H.marks_eq] at h1
  have h2 := hits_split (MarkAt H.path) a (b-a) (T-b)
  rw [show (b-a)+(T-b)=T-a by omega,show a+(b-a)=b by omega] at h2
  have h3 := selected_marks_le_one ops init T n
  omega

theorem tail_word {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (M : Motion) (A : List Int) (hD : DictionaryOK ops init M T A)
    (a b : Nat) (ha : H.start≤a) (hab : a≤b) (hb : b≤T)
    (hs : swBetween H a b≤12) :
    (rows ops init b (H.path b)).value-(rows ops init a (H.path a)).value∈words A 50 := by
  obtain ⟨L,c,hac,hcb,hlen,hmem,hval⟩ := segment_decompose H M A hD a b ha hab hb
  have hm := mark_segment_bound H a b ha hab hb
  unfold swBetween at hs
  let L' := L++[stay M (H.path b).2 c b]
  have hlen' : L'.length≤50 := by simp [L']; omega
  have hmem' : ∀ v∈L',v∈A := by
    intro v hv
    simp only [L',List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with hv|hv
    · exact hmem v hv
    · rw [hv]; exact hD.stay _ _ _ hcb hb
  have hh := pad_sum_mem A L' 50 hD.zero hlen' hmem'
  have hEq : L'.sum=(rows ops init b (H.path b)).value-(rows ops init a (H.path a)).value := by simp [L',hval]
  rwa [hEq] at hh

theorem tail_rep {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (M : Motion) (A : List Int) (hD : DictionaryOK ops init M T A)
    (a b : Nat) (ha : H.start≤a) (hab : a≤b) (hb : b≤T)
    (hs : swBetween H a b≤12) :
    ∃ L : List Int,L.length≤29 ∧ (∀ v∈L,v∈A) ∧
      L.sum=(rows ops init b (H.path b)).value-(rows ops init a (H.path a)).value := by
  obtain ⟨L,c,hac,hcb,hlen,hmem,hval⟩ := segment_decompose H M A hD a b ha hab hb
  have hm := mark_segment_bound H a b ha hab hb
  unfold swBetween at hs
  let L' := L++[stay M (H.path b).2 c b]
  refine ⟨L',by simp [L'];omega,?_,?_⟩
  · intro v hv
    simp only [L',List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with hv|hv
    · exact hmem v hv
    · rw [hv]; exact hD.stay _ _ _ hcb hb
  · simp [L',hval]

#print axioms tail_rep
#print axioms history_value_step
#print axioms segment_decompose
#print axioms mark_segment_bound
#print axioms tail_word
end Q2Tails
