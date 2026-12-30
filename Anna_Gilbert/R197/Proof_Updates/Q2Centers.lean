import Q2Tails
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2Centers
open Q2TraceBuild Q2ChosenTrace Q2Offsets Q2History Q2Disjoint Q2Tails

theorem ordinary_nonnegative (o : Op) (i j : Fin 3) (d : Int)
    (h : Origin.ordinary i d∈ordinaryArcs o j)
    (hu : ∀ c w,o=.upper c w→0<w) (hk : ∀ c w,o=.keep c w→0≤w) : 0≤d := by
  cases o with
  | idle => simp [ordinaryArcs] at h; omega
  | lower c w => simp [ordinaryArcs] at h; omega
  | keep c w =>
    have hw := hk c w rfl
    simp [ordinaryArcs] at h
    rcases h with ⟨_,h⟩
    split at h <;> omega
  | remove c q K io =>
    by_cases he : j=c <;> simp [ordinaryArcs,he] at h
    omega
  | upper c w =>
    have hw := hu c w rfl
    by_cases he : j=c <;> simp [ordinaryArcs,he] at h
    · omega
    · rcases h with h|h <;> omega

theorem ordinary_delta_unique (o : Op) (i j : Fin 3) (d e : Int)
    (h : Origin.ordinary i d∈ordinaryArcs o j) (h' : Origin.ordinary i e∈ordinaryArcs o j) : d=e := by
  cases o with
  | idle => simp [ordinaryArcs] at h h'; omega
  | lower c w => simp [ordinaryArcs] at h h'; omega
  | keep c w => simp [ordinaryArcs] at h h'; omega
  | remove c q K io =>
    by_cases he : j=c <;> simp [ordinaryArcs,he] at h h'
    omega
  | upper c w =>
    by_cases he : j=c
    · simp [ordinaryArcs,he] at h h'; omega
    · simp [ordinaryArcs,he] at h h'
      rcases h with h|h <;> rcases h' with h'|h'
      · omega
      · exact False.elim (other_ne c j (Ne.symm he) (h'.1.symm.trans h.1))
      · exact False.elim (other_ne c j (Ne.symm he) (h.1.symm.trans h'.1))
      · omega

theorem sign_true_future {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (a b : Nat) (ha : H.start≤a) (hab : a≤b) (hb : b≤T)
    (h : (H.path a).1=true) : (H.path b).1=true := by
  have aux (len : Nat) (hl : a+len≤T) : (H.path (a+len)).1=true := by
    induction len with
    | zero => simpa using h
    | succ len ih =>
      exact sign_step H (a+len) (by omega) (by omega) (ih (by omega))
  have hh := aux (b-a) (by omega)
  rwa [show a+(b-a)=b by omega] at hh

theorem demand_value_earlier {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (a b : Nat) (ha : H.start≤a) (hab : a≤b) (hb : b≤T)
    (h : (H.path a).1=true)
    (hu : ∀ k<T,∀ c w,ops k=.upper c w→0<w)
    (hk : ∀ k<T,∀ c w,ops k=.keep c w→0≤w) :
    (rows ops init a (H.path a)).value≤(rows ops init b (H.path b)).value := by
  have aux (len : Nat) (hl : a+len≤T) :
      (rows ops init a (H.path a)).value≤(rows ops init (a+len) (H.path (a+len))).value := by
    induction len with
    | zero => simp
    | succ len ih =>
      let k := a+len
      have hkT : k<T := by unfold k; omega
      have hsign := sign_true_future H a k ha (by unfold k;omega) (by omega) h
      have hNo : ¬MarkAt H.path k := by intro hh; exact Bool.noConfusion (hsign.symm.trans hh.1)
      have hOrd := (ordinary_if_nomark H k (by unfold k;omega) hkT hNo).2
      have hdelta := ordinary_nonnegative (ops k) _ _ _ (ordinary_available hOrd) (hu k hkT) (hk k hkT)
      have hv := history_value_step H k (by unfold k;omega) hkT
      have hprev := ih (by omega)
      change (rows ops init a (H.path a)).value≤(rows ops init (k+1) (H.path (k+1))).value
      change (rows ops init a (H.path a)).value≤(rows ops init k (H.path k)).value at hprev
      omega
  have hh := aux (b-a) (by omega)
  rwa [show a+(b-a)=b by omega] at hh

theorem joint_difference_constant {ops : Nat→Op} {init : State} {T : Nat} {n m : Node}
    (H : Hist ops init T n) (G : Hist ops init T m) (a b : Nat)
    (ha : H.start≤a) (hGa : G.start≤a) (hab : a≤b) (hb : b≤T)
    (hmeet : ∀ k,a≤k→k≤b→(H.path k).2=(G.path k).2)
    (hNo : ∀ k,a≤k→k<b→¬MarkAt H.path k ∧ ¬MarkAt G.path k) :
    (rows ops init b (H.path b)).value-(rows ops init b (G.path b)).value=
    (rows ops init a (H.path a)).value-(rows ops init a (G.path a)).value := by
  have aux (len : Nat) (hl : a+len≤b) :
      (rows ops init (a+len) (H.path (a+len))).value-(rows ops init (a+len) (G.path (a+len))).value=
      (rows ops init a (H.path a)).value-(rows ops init a (G.path a)).value := by
    induction len with
    | zero => simp
    | succ len ih =>
      let k := a+len
      have hk : k<b := by unfold k;omega
      have h1 := (ordinary_if_nomark H k (by unfold k;omega) (by omega) (hNo k (by unfold k;omega) hk).1).2
      have h2 := (ordinary_if_nomark G k (by unfold k;omega) (by omega) (hNo k (by unfold k;omega) hk).2).2
      have ha1 := ordinary_available h1
      have ha2 := ordinary_available h2
      rw [←hmeet k (by unfold k;omega) (by omega),←hmeet (k+1) (by unfold k;omega) (by omega)] at ha2
      have hd := ordinary_delta_unique _ _ _ _ _ ha1 ha2
      have hv1 := history_value_step H k (by unfold k;omega) (by omega)
      have hv2 := history_value_step G k (by unfold k;omega) (by omega)
      have hp := ih (by omega)
      change (rows ops init (k+1) (H.path (k+1))).value-(rows ops init (k+1) (G.path (k+1))).value=_
      change (rows ops init k (H.path k)).value-(rows ops init k (G.path k)).value=_ at hp
      omega
  have hh := aux (b-a) (by omega)
  rwa [show a+(b-a)=b by omega] at hh

theorem joint_switch_form {ops : Nat→Op} {init : State} {t : Nat} {i j : Fin 3} {d e : Int}
    (hx : Ordinary ops init t false i j d) (hy : Ordinary ops init t true i j e)
    (hne : i≠j) (hp : Norm (numerical ops init t)) (hq : Norm (numerical ops init (t+1)))
    (hu : ∀ c w,ops t=.upper c w→0<w) (hR : 0<R (numerical ops init (t+1)) j) :
    ∃ c w A B H,ops t=.upper c w ∧ i≠c ∧ j≠c ∧
      0<w ∧ A≥B ∧ B>w ∧ 0≤H ∧ H≤w ∧
      A=D (numerical ops init t) i ∧ B=R (numerical ops init t) i ∧
      D (numerical ops init (t+1)) i=A ∧ D (numerical ops init (t+1)) j=A+w ∧
      D (numerical ops init (t+1)) c=w ∧
      R (numerical ops init (t+1)) i=B ∧ R (numerical ops init (t+1)) j=B-w ∧
      R (numerical ops init (t+1)) c=H := by
  obtain ⟨c,w,hop,hic,hjc,hd⟩ := switch_upper (ordinary_available hx) hne
  have he := ordinary_delta_unique (ops t) i j d e (ordinary_available hx) (ordinary_available hy)
  have hw := hu c w hop
  have hD := ordinary_value hx
  have hS := ordinary_value hy
  rw [hd] at hD
  rw [←he,hd] at hS
  let p := numerical ops init t
  let q := numerical ops init (t+1)
  have hD' : D q j=D p i+w := hD
  have hR' : R q j=R p i-w := by unfold R p q; omega
  have hqEq : q=update (.upper c w) p := by unfold q p; rw [numerical,hop]
  have hb := upper_bounds c w p
  rw [←hqEq] at hb
  have hi := hb.2.1 j
  have hj := hb.2.2 j
  have hOther : other c i=j := other_eq_third c i j (Ne.symm hic) (Ne.symm hjc) hne
  have hDi : D q i=D p i := by
    rw [hqEq,upperD,if_neg hic,hOther]
    omega
  have hRi : R q i=R p i := by
    rw [hqEq,upperR,if_neg hic,hOther]
    omega
  have hCap := cap_attains hop hx hne hp
  have hAB := (hp.1 i).2
  have hH := hq.1 c
  change 0<R q j at hR
  change D q c=w at hCap
  change R p i≤D p i at hAB
  change 0≤R q c ∧ R q c≤D q c at hH
  exact ⟨c,w,D p i,R p i,R q c,hop,hic,hjc,hw,hAB,by omega,
    hH.1,by omega,rfl,rfl,hDi,hD',hCap,hRi,hR',rfl⟩

theorem distance_backward {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (a b : Nat) (ha : H.start≤a) (hab : a≤b) (hb : b≤T)
    (h : (H.path b).1=false) : (H.path a).1=false := by
  cases he : (H.path a).1
  · rfl
  · have hh := sign_true_future H a b ha hab hb he
    have hfalse : false=true := h.symm.trans hh
    cases hfalse

theorem birth_value_mem {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (M : Motion) (A : List Int) (hD : DictionaryOK ops init M T A) :
    (rows ops init H.start (H.path H.start)).value∈A := by
  cases he : H.start with
  | zero => exact hD.initial _
  | succ t =>
    have hn := H.birth
    rw [he] at hn
    have hspec := selected_origin_spec ops init t (H.path (t+1))
    have ht : t<T := by have := H.leT; omega
    rw [hspec.2] at hn
    cases h : selectedOrigin ops init t (H.path (t+1)) with
    | born v =>
      rw [hspec.2,h]
      exact hD.origin t ht (H.path (t+1)) (.born v) (h ▸ hspec.1)
    | ordinary j d =>
      rw [h] at hn
      change (rows ops init t ((H.path (t+1)).1,j)).birth=t+1 at hn
      obtain ⟨_,hp⟩ := selected_trace ops init t ((H.path (t+1)).1,j)
      have hh := (trace_timestamp_bound hp).1
      omega
    | mark j d =>
      rw [h] at hn
      change (rows ops init t (false,j)).birth=t+1 at hn
      obtain ⟨_,hp⟩ := selected_trace ops init t (false,j)
      have hh := (trace_timestamp_bound hp).1
      omega

def Rep (A : List Int) (bound : Nat) (v : Int) : Prop :=
  ∃ L : List Int,L.length≤bound ∧ (∀ x∈L,x∈A) ∧ L.sum=v
def Symmetric (A : List Int) : Prop := ∀ x∈A,-x∈A

theorem rep_atom {A : List Int} {v : Int} (h : v∈A) : Rep A 1 v :=
  ⟨[v],by simp,by
    intro x hx
    have he : x=v := by simpa using hx
    exact he.symm ▸ h,by simp⟩

theorem rep_add {A : List Int} {m n : Nat} {x y : Int} (hx : Rep A m x) (hy : Rep A n y) :
    Rep A (m+n) (x+y) := by
  obtain ⟨L,hL,hmemL,hsL⟩ := hx
  obtain ⟨M,hM,hmemM,hsM⟩ := hy
  refine ⟨L++M,by simp;omega,?_,by simp [hsL,hsM]⟩
  intro v hv
  rcases List.mem_append.mp hv with h|h
  · exact hmemL v h
  · exact hmemM v h

theorem rep_neg {A : List Int} {m : Nat} {x : Int} (hA : Symmetric A) (hx : Rep A m x) :
    Rep A m (-x) := by
  obtain ⟨L,hlen,hmem,hs⟩ := hx
  refine ⟨L.map (fun v=>-v),by simpa using hlen,?_,?_⟩
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact hA a (hmem a ha)
  · rw [←hs]
    have hh (K : List Int) : (K.map (fun v=>-v)).sum = -K.sum := by
      induction K with
      | nil => simp
      | cons a K ih =>
        simp only [List.map_cons,List.sum_cons]
        rw [ih]
        omega
    exact hh L

theorem rep_mono {A : List Int} {m n : Nat} {v : Int} (h : Rep A m v) (hle : m≤n) : Rep A n v := by
  obtain ⟨L,hlen,hmem,hs⟩ := h
  exact ⟨L,Nat.le_trans hlen hle,hmem,hs⟩

theorem segment_rep_nomark {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (M : Motion) (A : List Int) (hD : DictionaryOK ops init M T A)
    (a b s : Nat) (ha : H.start≤a) (hab : a≤b) (hb : b≤T)
    (hs : swBetween H a b≤s) (hm : ∀ k,a≤k→k<b→¬MarkAt H.path k) :
    Rep A (2*s+1) ((rows ops init b (H.path b)).value-(rows ops init a (H.path a)).value) := by
  obtain ⟨L,c,hac,hcb,hlen,hmem,hval⟩ := segment_decompose H M A hD a b ha hab hb
  have hm0 := hits_none (MarkAt H.path) a (b-a) (fun k h1 h2=>hm k h1 (by omega))
  unfold swBetween at hs
  let L' := L++[stay M (H.path b).2 c b]
  refine ⟨L',by simp [L'];omega,?_,by simp [L',hval]⟩
  intro v hv
  simp only [L',List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with hv|hv
  · exact hmem v hv
  · rw [hv]; exact hD.stay _ _ _ hcb hb

theorem birth_prefix_rep {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (M : Motion) (A : List Int) (hD : DictionaryOK ops init M T A)
    (b s : Nat) (hab : H.start≤b) (hb : b≤T)
    (hs : swBetween H H.start b≤s) (hm : ∀ k,H.start≤k→k<b→¬MarkAt H.path k) :
    Rep A (2*s+2) (rows ops init b (H.path b)).value := by
  have h1 := rep_atom (birth_value_mem H M A hD)
  have h2 := segment_rep_nomark H M A hD H.start b s (Nat.le_refl _) hab hb hs hm
  have h := rep_add h1 h2
  have he : (rows ops init H.start (H.path H.start)).value+
      ((rows ops init b (H.path b)).value-(rows ops init H.start (H.path H.start)).value)=
      (rows ops init b (H.path b)).value := by omega
  rw [he] at h
  exact rep_mono h (by omega)

theorem hist_phase_details {ops : Nat→Op} {init : State} {T : Nat} {n m : Node}
    (H : Hist ops init T n) (G : Hist ops init T m)
    (a b : Nat) (hHa : H.start≤a) (hGa : G.start≤a) (hab : a≤b) (hbT : b≤T)
    (hn : ∀ k≤T,Norm (numerical ops init k))
    (hu : ∀ k<T,∀ c w,ops k=.upper c w→0<w)
    (hk : ∀ k<T,∀ c w,ops k=.keep c w→0≤w)
    (hm : ∀ k,a≤k→k<b→¬MarkAt H.path k ∧ ¬MarkAt G.path k) :
    (swBetween H a b≤1 ∧ swBetween G a b≤1) ∨
      ∃ lo hi,a≤lo ∧ lo≤hi ∧ hi≤b ∧
        (∀ k,a≤k→k≤b→((H.path k).2=(G.path k).2↔lo≤k ∧ k≤hi)) ∧
        swBetween H a lo≤2 ∧ swBetween G a lo≤2 ∧
        swBetween H hi b≤2 ∧ swBetween G hi b≤2 := by
  let x := fun k => (H.path (a+k)).2
  let y := fun k => (G.path (a+k)).2
  have hsignH := signs_const H a b hHa hab hbT (fun k h1 h2=>(hm k h1 h2).1)
  have hsignG := signs_const G a b hGa hab hbT (fun k h1 h2=>(hm k h1 h2).2)
  have hx (k : Nat) (h : k<b-a) : Ordinary ops init (a+k) (H.path a).1 (x k) (x (k+1)) (H.delta (a+k)) := by
    have h1 := (ordinary_if_nomark H (a+k) (by omega) (by omega) ((hm (a+k) (by omega) (by omega)).1)).2
    rw [hsignH (a+k) (by omega) (by omega)] at h1
    simpa [x,Nat.add_assoc] using h1
  have hy (k : Nat) (h : k<b-a) : Ordinary ops init (a+k) (G.path a).1 (y k) (y (k+1)) (G.delta (a+k)) := by
    have h1 := (ordinary_if_nomark G (a+k) (by omega) (by omega) ((hm (a+k) (by omega) (by omega)).2)).2
    rw [hsignG (a+k) (by omega) (by omega)] at h1
    simpa [y,Nat.add_assoc] using h1
  have hphase := Q2Phase.actual_phase ops init (H.path a).1 (G.path a).1 a (b-a) x y
    (fun k=>H.delta (a+k)) (fun k=>G.delta (a+k)) hx hy
    (fun k h=>hn (a+k) (by omega)) (fun k h=>hu (a+k) (by omega)) (fun k h=>hk (a+k) (by omega))
  have hcountH (lo hi : Nat) (hlh : lo≤hi) (hhb : hi≤b-a) :
      swBetween H (a+lo) (a+hi)=Q2Phase.count x lo (hi-lo) := by
    unfold swBetween
    rw [switch_count_phase H (a+lo) (a+hi) (by omega) (by omega) (by omega)
      (fun k h1 h2=>(hm k (by omega) (by omega)).1)]
    rw [show (a+hi)-(a+lo)=hi-lo by omega]
    exact (count_shift_general (fun k=>(H.path k).2) a lo (hi-lo)).symm
  have hcountG (lo hi : Nat) (hlh : lo≤hi) (hhb : hi≤b-a) :
      swBetween G (a+lo) (a+hi)=Q2Phase.count y lo (hi-lo) := by
    unfold swBetween
    rw [switch_count_phase G (a+lo) (a+hi) (by omega) (by omega) (by omega)
      (fun k h1 h2=>(hm k (by omega) (by omega)).2)]
    rw [show (a+hi)-(a+lo)=hi-lo by omega]
    exact (count_shift_general (fun k=>(G.path k).2) a lo (hi-lo)).symm
  rcases hphase with h|h
  · left
    have hAllH := hcountH 0 (b-a) (by omega) (by omega)
    have hAllG := hcountG 0 (b-a) (by omega) (by omega)
    rw [Nat.add_zero,show a+(b-a)=b by omega,Nat.sub_zero] at hAllH hAllG
    rw [hAllH,hAllG]
    exact h
  · obtain ⟨lo,hi,hlo,hhi,hmeet,hpreH,hpreG,hpostH,hpostG,hcom,hSumH,hSumG⟩ := h
    right
    refine ⟨a+lo,a+hi,by omega,by omega,by omega,?_,?_,?_,?_,?_⟩
    · intro k hka hkb
      have hh := hmeet (k-a) (by omega)
      unfold x y at hh
      rw [show a+(k-a)=k by omega] at hh
      constructor
      · intro he
        have h := hh.mp he
        omega
      · intro h
        exact hh.mpr ⟨by omega,by omega⟩
    · have h := hcountH 0 lo (by omega) (by omega)
      rw [Nat.add_zero,Nat.sub_zero] at h
      rw [h];exact hpreH
    · have h := hcountG 0 lo (by omega) (by omega)
      rw [Nat.add_zero,Nat.sub_zero] at h
      rw [h];exact hpreG
    · have h := hcountH hi (b-a) hhi (by omega)
      rw [show a+(b-a)=b by omega] at h
      rw [h];exact hpostH
    · have h := hcountG hi (b-a) hhi (by omega)
      rw [show a+(b-a)=b by omega] at h
      rw [h];exact hpostG

def JointSwitch {ops : Nat→Op} {init : State} {T : Nat} {n m : Node}
    (H : Hist ops init T n) (G : Hist ops init T m) (k : Nat) : Prop :=
  (H.path k).2=(G.path k).2 ∧ (H.path (k+1)).2=(G.path (k+1)).2 ∧
    SwitchAt H.path k ∧ SwitchAt G.path k

theorem pre_first_joint_bound {ops : Nat→Op} {init : State} {T : Nat} {n m : Node}
    (H : Hist ops init T n) (G : Hist ops init T m)
    (a b : Nat) (hHa : H.start≤a) (hGa : G.start≤a) (hab : a≤b) (hbT : b≤T)
    (hn : ∀ k≤T,Norm (numerical ops init k))
    (hu : ∀ k<T,∀ c w,ops k=.upper c w→0<w)
    (hk : ∀ k<T,∀ c w,ops k=.keep c w→0≤w)
    (hm : ∀ k,a≤k→k<b→¬MarkAt H.path k ∧ ¬MarkAt G.path k)
    (hend : (H.path b).2=(G.path b).2)
    (hfirst : ∀ k,a≤k→k<b→¬JointSwitch H G k) :
    swBetween H a b≤2 ∧ swBetween G a b≤2 := by
  rcases hist_phase_details H G a b hHa hGa hab hbT hn hu hk hm with h|h
  · omega
  · obtain ⟨lo,hi,hlo,hlohi,hhi,hmeet,hpreH,hpreG,hpostH,hpostG⟩ := h
    have he : hi=b := by have hh := (hmeet b hab (Nat.le_refl _)).mp hend; omega
    subst hi
    have hNoH : ∀ k,lo≤k→k<b→¬SwitchAt H.path k := by
      intro k hk' hkb hh
      have hm0 := (hmeet k (by omega) (by omega)).mpr ⟨hk',by omega⟩
      have hm1 := (hmeet (k+1) (by omega) (by omega)).mpr ⟨by omega,by omega⟩
      have hGsign := (ordinary_if_nomark G k (by omega) (by omega) (hm k (by omega) hkb).2).1
      have hGs : SwitchAt G.path k := ⟨hGsign,by intro h; exact hh.2 (hm0.trans (h.trans hm1.symm))⟩
      exact hfirst k (by omega) hkb ⟨hm0,hm1,hh,hGs⟩
    have hNoG : ∀ k,lo≤k→k<b→¬SwitchAt G.path k := by
      intro k hk' hkb hh
      have hm0 := (hmeet k (by omega) (by omega)).mpr ⟨hk',by omega⟩
      have hm1 := (hmeet (k+1) (by omega) (by omega)).mpr ⟨by omega,by omega⟩
      have hHsign := (ordinary_if_nomark H k (by omega) (by omega) (hm k (by omega) hkb).1).1
      have hHs : SwitchAt H.path k := ⟨hHsign,by intro h; exact hh.2 (hm0.symm.trans (h.trans hm1))⟩
      exact hfirst k (by omega) hkb ⟨hm0,hm1,hHs,hh⟩
    have hzeroH : swBetween H lo b=0 := hits_none _ _ _ (fun k h1 h2=>hNoH k h1 (by omega))
    have hzeroG : swBetween G lo b=0 := hits_none _ _ _ (fun k h1 h2=>hNoG k h1 (by omega))
    rw [sw_split H a lo b hlo hlohi,sw_split G a lo b hlo hlohi,hzeroH,hzeroG]
    omega

theorem segment_rep_any {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (M : Motion) (A : List Int) (hD : DictionaryOK ops init M T A)
    (a b s : Nat) (ha : H.start≤a) (hab : a≤b) (hb : b≤T)
    (hs : swBetween H a b≤s) :
    Rep A (2*(s+1)+1) ((rows ops init b (H.path b)).value-(rows ops init a (H.path a)).value) := by
  obtain ⟨L,c,hac,hcb,hlen,hmem,hval⟩ := segment_decompose H M A hD a b ha hab hb
  have hm := mark_segment_bound H a b ha hab hb
  unfold swBetween at hs
  let L' := L++[stay M (H.path b).2 c b]
  refine ⟨L',by simp [L'];omega,?_,by simp [L',hval]⟩
  intro v hv
  simp only [L',List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with hv|hv
  · exact hmem v hv
  · rw [hv]; exact hD.stay _ _ _ hcb hb

theorem noMarkDistance {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (b : Nat) (hb : b≤T) (h : (H.path b).1=false) :
    ∀ k,H.start≤k→k<b→¬MarkAt H.path k := by
  intro k hk hkb hm
  have hh := distance_backward H (k+1) b (by omega) (by omega) hb h
  exact Bool.noConfusion (hh.symm.trans hm.2)

theorem noMarkDemand {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (a b : Nat) (ha : H.start≤a) (hb : b≤T) (h : (H.path a).1=true) :
    ∀ k,a≤k→k<b→¬MarkAt H.path k := by
  intro k hk hkb hm
  have hh := sign_true_future H a k ha hk (by omega) h
  exact Bool.noConfusion (hh.symm.trans hm.1)

theorem mixed_before_first_simple {ops : Nat→Op} {init : State} {T : Nat} {n m : Node}
    (H : Hist ops init T n) (G : Hist ops init T m)
    (M : Motion) (A : List Int) (hD : DictionaryOK ops init M T A) (hSym : Symmetric A)
    (t mark : Nat) (hHt : H.start≤t) (hGt : G.start≤mark) (hmt : mark≤t) (htT : t≤T)
    (hHsign : (H.path t).1=false) (hGmark : (G.path mark).1=true)
    (hBefore : ∀ k,G.start≤k→k<mark→(G.path k).1=false)
    (hmeet : (H.path t).2=(G.path t).2)
    (hfirst : ∀ k,max H.start mark≤k→k<t→¬JointSwitch H G k)
    (hn : ∀ k≤T,Norm (numerical ops init k))
    (hu : ∀ k<T,∀ c w,ops k=.upper c w→0<w)
    (hk : ∀ k<T,∀ c w,ops k=.keep c w→0≤w) :
    Rep A 50 (rows ops init t (H.path t)).value ∨
    Rep A 50 (-(rows ops init t (G.path t)).value) ∨
    Rep A 50 ((rows ops init t (H.path t)).value-(rows ops init t (G.path t)).value) := by
  have hHd := noMarkDistance H t htT hHsign
  have hGd := noMarkDemand G mark t hGt htT hGmark
  let a := max H.start mark
  have hHa : H.start≤a := by unfold a;omega
  have hGa : G.start≤a := by unfold a;omega
  have haT : a≤t := by unfold a;omega
  have hmarkA : mark≤a := by unfold a;omega
  have hpre := pre_first_joint_bound H G a t hHa hGa haT htT hn hu hk
    (fun k hka hkt => ⟨hHd k (by omega) hkt,hGd k (by omega) hkt⟩) hmeet hfirst
  by_cases hMH : mark≤H.start
  · left
    have ha : a=H.start := by unfold a;omega
    rw [ha] at hpre
    exact rep_mono (birth_prefix_rep H M A hD t 2 hHt htT hpre.1 hHd) (by omega)
  · have ha : a=mark := by unfold a;omega
    rw [ha] at hpre
    by_cases hBorn : mark=G.start
    · right
      left
      have hpreG := hpre.2
      rw [hBorn] at hpreG
      have hGNo : ∀ k,G.start≤k→k<t→¬MarkAt G.path k := by
        intro k h1 h2
        exact hGd k (by omega) h2
      exact rep_mono (rep_neg hSym (birth_prefix_rep G M A hD t 2 (by omega) htT hpreG hGNo)) (by omega)
    · let p := mark-1
      have hpM : p+1=mark := by unfold p;omega
      have hpH : H.start≤p := by unfold p;omega
      have hpG : G.start≤p := by unfold p;omega
      have hpT : p<t := by unfold p;omega
      have hGp := hBefore p hpG (by unfold p;omega)
      have hHp := distance_backward H p t hpH (by omega) htT hHsign
      have hMarked : MarkAt G.path p := ⟨hGp,by rw [hpM]; exact hGmark⟩
      have hz := break_zero H G p hpH hpG (by omega) (Or.inr hMarked)
      rw [hpM] at hz
      have hpostH : swBetween H p t≤2 := by rw [sw_split H p mark t (by omega) hmt,hz.1];omega
      have hpostG : swBetween G p t≤2 := by rw [sw_split G p mark t (by omega) hmt,hz.2];omega
      let b := max H.start G.start
      have hbH : H.start≤b := by unfold b;omega
      have hbG : G.start≤b := by unfold b;omega
      have hbp : b≤p := by unfold b;omega
      have hGpre := noMarkDistance G p (by omega) hGp
      have hOld := hist_phase_details H G b p hbH hbG hbp (by omega) hn hu hk
        (fun k hkb hkp => ⟨hHd k (by omega) (by omega),hGpre k (by omega) hkp⟩)
      rcases hOld with hsmall|hmeet0
      · have hLater : b=H.start ∨ b=G.start := by unfold b;omega
        rcases hLater with hb|hb
        · left
          have hh := hsmall.1
          rw [hb] at hh
          have h1 := birth_prefix_rep H M A hD p 1 hpH (by omega) hh
            (fun k h1 h2=>hHd k h1 (by omega))
          have h2 := segment_rep_any H M A hD p t 2 hpH (by omega) htT hpostH
          have h3 := rep_add h1 h2
          have he : (rows ops init p (H.path p)).value+
              ((rows ops init t (H.path t)).value-(rows ops init p (H.path p)).value)=
              (rows ops init t (H.path t)).value := by omega
          rw [he] at h3
          exact rep_mono h3 (by omega)
        · right
          left
          have hh := hsmall.2
          rw [hb] at hh
          have h1 := birth_prefix_rep G M A hD p 1 hpG (by omega) hh hGpre
          have h2 := segment_rep_any G M A hD p t 2 hpG (by omega) htT hpostG
          have h3 := rep_add h1 h2
          have he : (rows ops init p (G.path p)).value+
              ((rows ops init t (G.path t)).value-(rows ops init p (G.path p)).value)=
              (rows ops init t (G.path t)).value := by omega
          rw [he] at h3
          exact rep_mono (rep_neg hSym h3) (by omega)
      · right
        right
        obtain ⟨lo,hi,hlo,hlohi,hhip,hmeet',hpreH,hpreG,hTailH,hTailG⟩ := hmeet0
        have hmeetHi := (hmeet' hi (by omega) hhip).mpr ⟨hlohi,Nat.le_refl _⟩
        have hHhi := distance_backward H hi t (by omega) (by omega) htT hHsign
        have hGhi := distance_backward G hi p (by omega) hhip (by omega) hGp
        have hNode : H.path hi=G.path hi := by
          exact Prod.ext (hHhi.trans hGhi.symm) hmeetHi
        have hsumH : swBetween H hi t≤4 := by rw [sw_split H hi p t hhip (by omega)];omega
        have hsumG : swBetween G hi t≤4 := by rw [sw_split G hi p t hhip (by omega)];omega
        have h1 := segment_rep_any H M A hD hi t 4 (by omega) (by omega) htT hsumH
        have h2 := segment_rep_any G M A hD hi t 4 (by omega) (by omega) htT hsumG
        have h3 := rep_add h1 (rep_neg hSym h2)
        have he : ((rows ops init t (H.path t)).value-(rows ops init hi (H.path hi)).value)+
            -((rows ops init t (G.path t)).value-(rows ops init hi (G.path hi)).value)=
            (rows ops init t (H.path t)).value-(rows ops init t (G.path t)).value := by
          rw [hNode]
          omega
        rw [he] at h3
        exact rep_mono h3 (by omega)

theorem hist_common_between {ops : Nat→Op} {init : State} {T : Nat} {n m : Node}
    (H : Hist ops init T n) (G : Hist ops init T m) (a b : Nat)
    (hHa : H.start≤a) (hGa : G.start≤a) (hab : a≤b) (hbT : b≤T)
    (hm : ∀ k,a≤k→k<b→¬MarkAt H.path k ∧ ¬MarkAt G.path k)
    (h1 : (H.path a).2=(G.path a).2) (h2 : (H.path b).2=(G.path b).2) :
    ∀ k,a≤k→k≤b→(H.path k).2=(G.path k).2 := by
  let x := fun k => (H.path (a+k)).2
  let y := fun k => (G.path (a+k)).2
  have hsignH := signs_const H a b hHa hab hbT (fun k h1 h2=>(hm k h1 h2).1)
  have hsignG := signs_const G a b hGa hab hbT (fun k h1 h2=>(hm k h1 h2).2)
  have hx (k : Nat) (h : k<b-a) : Ordinary ops init (a+k) (H.path a).1 (x k) (x (k+1)) (H.delta (a+k)) := by
    have h1 := (ordinary_if_nomark H (a+k) (by omega) (by omega) ((hm (a+k) (by omega) (by omega)).1)).2
    rw [hsignH (a+k) (by omega) (by omega)] at h1
    simpa [x,Nat.add_assoc] using h1
  have hy (k : Nat) (h : k<b-a) : Ordinary ops init (a+k) (G.path a).1 (y k) (y (k+1)) (G.delta (a+k)) := by
    have h1 := (ordinary_if_nomark G (a+k) (by omega) (by omega) ((hm (a+k) (by omega) (by omega)).2)).2
    rw [hsignG (a+k) (by omega) (by omega)] at h1
    simpa [y,Nat.add_assoc] using h1
  have hroute := Q2Priority.actual_common_route ops init (H.path a).1 (G.path a).1 a (b-a)
    x y (fun k=>H.delta (a+k)) (fun k=>G.delta (a+k))
    (by simpa [x,y] using h1) (by simp only [x,y];rw [show a+(b-a)=b by omega];exact h2) hx hy
  intro k hka hkb
  have hh := hroute (k-a) (by omega)
  unfold x y at hh
  rwa [show a+(k-a)=k by omega] at hh

theorem hits_singleBound (P : Nat→Prop) [DecidablePred P] (a len j : Nat)
    (h : ∀ k,a≤k→k<a+len→P k→k=j) : hits P a len≤1 := by
  induction len with
  | zero => simp [hits]
  | succ len ih =>
    rw [hits_succ]
    by_cases hP : P (a+len)
    · have hj := h (a+len) (by omega) (by omega) hP
      have hz := hits_none P a len (fun k hka hkl hk => by have hh:=h k hka (by omega) hk;omega)
      simp [hP,hz]
    · have hb := ih (fun k hka hkl hp=>h k hka (by omega) hp)
      simp [hP]
      exact hb

theorem hist_meta_nomark {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (a b : Nat) (ha : H.start≤a) (hab : a≤b) (hb : b≤T)
    (hm : ∀ k,a≤k→k<b→¬MarkAt H.path k) :
    (rows ops init b (H.path b)).birth=(rows ops init a (H.path a)).birth ∧
    (rows ops init b (H.path b)).mark=(rows ops init a (H.path a)).mark := by
  have aux (len : Nat) (hl : a+len≤b) :
      (rows ops init (a+len) (H.path (a+len))).birth=(rows ops init a (H.path a)).birth ∧
      (rows ops init (a+len) (H.path (a+len))).mark=(rows ops init a (H.path a)).mark := by
    induction len with
    | zero => simp
    | succ len ih =>
      let k := a+len
      have hkt : k<b := by unfold k;omega
      have hOrd := ordinary_if_nomark H k (by unfold k;omega) (by omega) (hm k (by unfold k;omega) hkt)
      have hh := (Q2Priority.chosen_ordinary_eq ops init (H.path k).1 k (H.path k).2 (H.path (k+1)).2 (H.delta k) hOrd.2).1
      have hn : ((H.path k).1,(H.path (k+1)).2)=H.path (k+1) := by rw [hOrd.1]
      rw [hn,Prod.eta] at hh
      have hprev := ih (by omega)
      change (rows ops init (k+1) (H.path (k+1))).birth=_ ∧
        (rows ops init (k+1) (H.path (k+1))).mark=_
      rw [hh]
      exact hprev
  have hh := aux (b-a) (by omega)
  rwa [show a+(b-a)=b by omega] at hh

theorem cap_birth_latest {ops : Nat→Op} {init : State} {t : Nat} {c : Fin 3} {w : Int}
    (hop : ops t=.upper c w) (hcap : D (numerical ops init (t+1)) c=w) :
    (rows ops init (t+1) (false,c)).birth=t+1 := by
  have hmem : Origin.born w∈origins (ops t) (false,c) := by
    rw [hop]
    simp [origins,ordinaryArcs,freshArcs]
  have hp := cand_label ((chosen_spec (ops t) (rows ops init t) t (false,c)).2 _ hmem)
  have hval := rows_numeric ops init (t+1) (false,c)
  have hv : (rows ops init (t+1) (false,c)).value=w := hval.trans hcap
  obtain ⟨_,ht⟩ := selected_trace ops init (t+1) (false,c)
  have hb := (trace_timestamp_bound ht).1
  have hm := (distance_no_marks ht rfl).2
  change (rows ops init (t+1) (false,c)).prefer (makeBirth (false,c) w (t+1)) at hp
  unfold Label.prefer makeBirth at hp
  dsimp at hp
  omega

theorem mixed_joint_actual {ops : Nat→Op} {init : State} {T : Nat} {n m : Node}
    (H : Hist ops init T n) (G : Hist ops init T m)
    (M : Motion) (A : List Int) (hD : DictionaryOK ops init M T A) (hSym : Symmetric A)
    (lo hi : Nat) (hHa : H.start≤lo) (hGa : G.start≤lo) (hbT : hi≤T)
    (hBlock : JointBlock H G lo hi)
    (hHsign : (H.path hi).1=false) (hGsign : (G.path hi).1=true)
    (hGneg : (rows ops init T m).value<0)
    (hn : ∀ k≤T,Norm (numerical ops init k))
    (hu : ∀ k<T,∀ c w,ops k=.upper c w→0<w)
    (hk : ∀ k<T,∀ c w,ops k=.keep c w→0≤w) :
    ∃ t u : Nat,∃ c : Fin 3,∃ w X Y Z : Int,
      t<u ∧ u<hi ∧ JointSwitch H G t ∧ JointSwitch H G u ∧
      H.start≤t ∧ G.start≤t ∧
      (∀ k,t≤k→k≤hi→(H.path k).1=false ∧ (G.path k).1=true) ∧
      (∀ k,t≤k→k<hi→¬MarkAt H.path k ∧ ¬MarkAt G.path k) ∧
      (rows ops init u (H.path u)).birth≤t ∧ (rows ops init u (G.path u)).mark≤t ∧
      (rows ops init (t+1) (false,c)).birth=t+1 ∧
      (∀ k,t+1≤k→k≤u→(H.path k).2=(H.path (t+1)).2 ∧ (G.path k).2=(H.path (t+1)).2) ∧
      ops t=.upper c w ∧ (H.path t).2≠c ∧ (H.path (t+1)).2≠c ∧
      0<w ∧ X≥Y ∧ Y>w ∧ 0≤Z ∧ Z≤w ∧
      D (numerical ops init (t+1)) (H.path t).2=X ∧
      D (numerical ops init (t+1)) (H.path (t+1)).2=X+w ∧ D (numerical ops init (t+1)) c=w ∧
      R (numerical ops init (t+1)) (H.path t).2=Y ∧
      R (numerical ops init (t+1)) (H.path (t+1)).2=Y-w ∧ R (numerical ops init (t+1)) c=Z ∧
      (Rep A 50 X ∨ Rep A 50 Y ∨ Rep A 50 (X+Y)) ∧
      (rows ops init hi (H.path hi)).value-(rows ops init hi (G.path hi)).value=X+Y := by
  have hlohi := hBlock.1
  have hMeet := hBlock.2.1
  have hNoBlock := hBlock.2.2.1
  have hCount := hBlock.2.2.2.1
  have hGLo : (G.path lo).1=true := by
    have hh := signs_const G lo hi hGa hlohi hbT (fun k h1 h2=>(hNoBlock k h1 h2).2) hi hlohi (Nat.le_refl _)
    exact hh.symm.trans hGsign
  obtain ⟨mark,⟨hmG,hmhi,hmSign⟩,hLeast⟩ := Q2GraphWalk.exists_least
    (fun t=>G.start≤t ∧ t≤hi ∧ (G.path t).1=true) ⟨lo,hGa,hlohi,hGLo⟩
  have hmlo := hLeast lo ⟨hGa,hlohi,hGLo⟩
  have hBefore (k : Nat) (h1 : G.start≤k) (h2 : k<mark) : (G.path k).1=false := by
    cases he : (G.path k).1
    · rfl
    · have hh := hLeast k ⟨h1,by omega,he⟩
      omega
  let a := max H.start mark
  have haLo : a≤lo := by unfold a;omega
  have hHa' : H.start≤a := by unfold a;omega
  have hGa' : G.start≤a := by unfold a;omega
  have hMa : mark≤a := by unfold a;omega
  have hNo (k : Nat) (hka : a≤k) (hkt : k<hi) : ¬MarkAt H.path k ∧ ¬MarkAt G.path k :=
    ⟨noMarkDistance H hi hbT hHsign k (by omega) hkt,
      noMarkDemand G mark hi hmG hbT hmSign k (by omega) hkt⟩
  have blockSwitch (k : Nat) (hkl : lo≤k) (hkh : k<hi) (hs : SwitchAt H.path k) : JointSwitch H G k := by
    have h0 := hMeet k hkl (by omega)
    have h1 := hMeet (k+1) (by omega) (by omega)
    have hG := (ordinary_if_nomark G k (by omega) (by omega) (hNoBlock k hkl hkh).2).1
    exact ⟨h0,h1,hs,⟨hG,fun he=>hs.2 (h0.trans (he.trans h1.symm))⟩⟩
  obtain ⟨k,hkl,hkh,hks⟩ := hits_exists (SwitchAt H.path) lo (hi-lo) (by unfold swBetween at hCount;omega)
  have hkh' : k<hi := by omega
  obtain ⟨t,⟨hta,hthi,hjt⟩,hFirst⟩ := Q2GraphWalk.exists_least
    (fun k=>a≤k ∧ k<hi ∧ JointSwitch H G k) ⟨k,by omega,hkh',blockSwitch k hkl hkh' hks⟩
  have hfirst (k : Nat) (hka : a≤k) (hkt : k<t) : ¬JointSwitch H G k := by
    intro h
    have hh := hFirst k ⟨hka,by omega,h⟩
    omega
  have hLater : ∃ k,t<k ∧ k<hi ∧ JointSwitch H G k := by
    by_cases hh : ∃ k,t<k ∧ k<hi ∧ JointSwitch H G k
    · exact hh
    · exfalso
      have hSingle : ∀ k,lo≤k→k<lo+(hi-lo)→SwitchAt H.path k→k=t := by
        intro k hkl hkh hks
        have hj := blockSwitch k hkl (by omega) hks
        have hmin := hFirst k ⟨by omega,by omega,hj⟩
        by_cases h' : t<k
        · exact False.elim (hh ⟨k,h',by omega,hj⟩)
        · omega
      have h1 := hits_singleBound (SwitchAt H.path) lo (hi-lo) t hSingle
      unfold swBetween at hCount
      omega
  obtain ⟨u,⟨htu,huhi,hju⟩,hSecond⟩ := Q2GraphWalk.exists_least
    (fun k=>t<k ∧ k<hi ∧ JointSwitch H G k) hLater
  have hCommonAll := hist_common_between H G (t+1) hi (by omega) (by omega) (by omega) hbT
    (fun k h1 h2=>hNo k (by omega) h2) hjt.2.1 (hMeet hi hlohi (Nat.le_refl _))
  have hNoSwitch (k : Nat) (hkt : t+1≤k) (hku : k<u) : (H.path k).2=(H.path (k+1)).2 := by
    by_cases hEq : (H.path k).2=(H.path (k+1)).2
    · exact hEq
    · have h0 := hCommonAll k hkt (by omega)
      have h1 := hCommonAll (k+1) (by omega) (by omega)
      have hHs := (ordinary_if_nomark H k (by omega) (by omega) (hNo k (by omega) (by omega)).1).1
      have hGs := (ordinary_if_nomark G k (by omega) (by omega) (hNo k (by omega) (by omega)).2).1
      have hJ : JointSwitch H G k := ⟨h0,h1,⟨hHs,hEq⟩,⟨hGs,fun he=>hEq (h0.trans (he.trans h1.symm))⟩⟩
      have hh := hSecond k ⟨by omega,by omega,hJ⟩
      omega
  have hStay (k : Nat) (hkt : t+1≤k) (hku : k≤u) :
      (H.path k).2=(H.path (t+1)).2 ∧ (G.path k).2=(H.path (t+1)).2 := by
    have aux (len : Nat) (hl : t+1+len≤u) : (H.path (t+1+len)).2=(H.path (t+1)).2 := by
      induction len with
      | zero => simp
      | succ len ih =>
        exact (hNoSwitch (t+1+len) (by omega) (by omega)).symm.trans (ih (by omega))
    have hh := aux (k-(t+1)) (by omega)
    rw [show t+1+(k-(t+1))=k by omega] at hh
    exact ⟨hh,(hCommonAll k hkt (by omega)).symm.trans hh⟩
  have hHt := distance_backward H t hi (by omega) (by omega) hbT hHsign
  have hGt := sign_true_future G mark t hmG (by omega) (by omega) hmSign
  have hHOrd := (ordinary_if_nomark H t (by omega) (by omega) (hNo t hta hthi).1).2
  have hGOrd := (ordinary_if_nomark G t (by omega) (by omega) (hNo t hta hthi).2).2
  rw [hHt] at hHOrd
  rw [hGt,←hjt.1,←hjt.2.1] at hGOrd
  have hGpost := sign_true_future G mark (t+1) hmG (by omega) (by omega) hmSign
  have hHpost := distance_backward H (t+1) hi (by omega) (by omega) hbT hHsign
  have hneg := demand_value_earlier G (t+1) T (by omega) (by omega) (Nat.le_refl _) hGpost hu hk
  rw [G.endpoint] at hneg
  have hGNode : G.path (t+1)=(true,(H.path (t+1)).2) := Prod.ext hGpost hjt.2.1.symm
  rw [hGNode,rows_numeric] at hneg
  have hR : 0<R (numerical ops init (t+1)) (H.path (t+1)).2 := by unfold R;omega
  obtain ⟨c,w,X,Y,Z,hop,hic,hjc,hw,hXY,hYw,hZ,hZw,hXp,hYp,hDX,hDY,hDC,hRX,hRY,hRC⟩ :=
    joint_switch_form hHOrd hGOrd hjt.2.2.1.2 (hn t (by omega)) (hn (t+1) (by omega)) (hu t (by omega)) hR
  have hRep := mixed_before_first_simple H G M A hD hSym t mark (by omega) hmG (by omega) (by omega)
    hHt hmSign hBefore hjt.1 hfirst hn hu hk
  have hHNode : H.path t=(false,(H.path t).2) := Prod.ext hHt rfl
  have hGNode' : G.path t=(true,(H.path t).2) := Prod.ext hGt hjt.1.symm
  rw [hHNode,hGNode',rows_numeric,rows_numeric] at hRep
  have hRep' : Rep A 50 X ∨ Rep A 50 Y ∨ Rep A 50 (X+Y) := by
    unfold D at hXp
    unfold R at hYp
    rw [hXp,hYp]
    exact hRep.elim Or.inl (fun h=>h.elim (fun h=>Or.inr (Or.inl h)) (fun h=>Or.inr (Or.inr (by
      have he : numerical ops init t (false,(H.path t).2)+ -numerical ops init t (true,(H.path t).2)=
        numerical ops init t (false,(H.path t).2)-numerical ops init t (true,(H.path t).2) := by omega
      rwa [he]))))
  have hCenter := joint_difference_constant H G (t+1) hi (by omega) (by omega) (by omega) hbT hCommonAll
    (fun k h1 h2=>hNo k (by omega) h2)
  have hHNode' : H.path (t+1)=(false,(H.path (t+1)).2) := Prod.ext hHpost rfl
  have hPost : (rows ops init (t+1) (H.path (t+1))).value-(rows ops init (t+1) (G.path (t+1))).value=X+Y := by
    rw [hHNode',hGNode,rows_numeric,rows_numeric]
    unfold D at hDY
    unfold R at hRY
    omega
  have hC := hCenter.trans hPost
  have hmetaH := hist_meta_nomark H t u (by omega) (by omega) (by omega) (fun k h1 h2=>(hNo k (by omega) (by omega)).1)
  have hmetaG := hist_meta_nomark G t u (by omega) (by omega) (by omega) (fun k h1 h2=>(hNo k (by omega) (by omega)).2)
  obtain ⟨_,hTH⟩ := selected_trace ops init t (H.path t)
  obtain ⟨_,hTG⟩ := selected_trace ops init t (G.path t)
  have hBirth := (trace_timestamp_bound hTH).1
  have hMark := (trace_timestamp_bound hTG).2
  refine ⟨t,u,c,w,X,Y,Z,htu,huhi,hjt,hju,by omega,by omega,?_,?_,by omega,by omega,cap_birth_latest hop hDC,
    hStay,hop,hic,hjc,hw,hXY,hYw,hZ,hZw,hDX,hDY,hDC,hRX,hRY,hRC,hRep',hC⟩
  · intro k h1 h2
    exact ⟨distance_backward H k hi (by omega) h2 hbT hHsign,
      sign_true_future G mark k hmG (by omega) (by omega) hmSign⟩
  · intro k h1 h2
    exact hNo k (by omega) h2

#print axioms hist_meta_nomark
#print axioms cap_birth_latest
#print axioms mixed_joint_actual
#print axioms segment_rep_any
#print axioms mixed_before_first_simple
#print axioms hist_phase_details
#print axioms pre_first_joint_bound
#print axioms birth_value_mem
#print axioms segment_rep_nomark
#print axioms birth_prefix_rep
#print axioms rep_neg
#print axioms joint_switch_form
#print axioms ordinary_delta_unique
#print axioms demand_value_earlier
#print axioms joint_difference_constant
end Q2Centers
