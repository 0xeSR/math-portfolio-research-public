import Q2Phase
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2History
open Q2TraceBuild Q2ChosenTrace Q2Offsets Q2Disjoint

def SwitchAt (path : Nat→Node) (k : Nat) : Prop :=
  (path k).1=(path (k+1)).1 ∧ (path k).2≠(path (k+1)).2
def MarkAt (path : Nat→Node) (k : Nat) : Prop :=
  (path k).1=false ∧ (path (k+1)).1=true

instance (p : Nat→Node) (k : Nat) : Decidable (SwitchAt p k) := by unfold SwitchAt; infer_instance
instance (p : Nat→Node) (k : Nat) : Decidable (MarkAt p k) := by unfold MarkAt; infer_instance

def hits (P : Nat→Prop) [DecidablePred P] (start : Nat) : Nat→Nat
| 0 => 0
| n+1 => hits P start n + if P (start+n) then 1 else 0

theorem hits_succ (P : Nat→Prop) [DecidablePred P] (start n : Nat) :
    hits P start (n+1)=hits P start n + if P (start+n) then 1 else 0 := rfl

theorem hits_zero (P : Nat→Prop) [DecidablePred P] (start : Nat) : hits P start 0=0 := rfl

theorem hits_congr (P Q : Nat→Prop) [DecidablePred P] [DecidablePred Q] (a len : Nat)
    (h : ∀ k,a≤k→k<a+len→(P k↔Q k)) :
    hits P a len=hits Q a len := by
  induction len with
  | zero => simp [hits]
  | succ len ih =>
    rw [hits_succ,hits_succ,ih (fun k hk hk'=>h k hk (by omega))]
    by_cases hp : P (a+len)
    · have hq := (h (a+len) (by omega) (by omega)).mp hp
      simp [hp,hq]
    · have hq : ¬Q (a+len) := fun he=>hp ((h (a+len) (by omega) (by omega)).mpr he)
      simp [hp,hq]

theorem hits_split (P : Nat→Prop) [DecidablePred P] (start a b : Nat) :
    hits P start (a+b)=hits P start a+hits P (start+a) b := by
  induction b with
  | zero => simp [hits]
  | succ b ih =>
    rw [show a+(b+1)=a+b+1 by omega,hits_succ,hits_succ,ih]
    simp [Nat.add_assoc]

structure Hist (ops : Nat→Op) (init : State) (T : Nat) (n : Node) where
  start : Nat
  path : Nat→Node
  delta : Nat→Int
  leT : start≤T
  endpoint : path T=n
  birth : (rows ops init start (path start)).birth=start
  steps : ∀ k,start≤k→k<T→
    ((path k).1=(path (k+1)).1 ∧ Ordinary ops init k (path k).1 (path k).2 (path (k+1)).2 (delta k)) ∨
    (MarkAt path k ∧ selectedOrigin ops init k (path (k+1))=Origin.mark (path k).2 (delta k))
  sw : hits (SwitchAt path) start (T-start)=switches ops init T n
  marks_eq : hits (MarkAt path) start (T-start)=marks ops init T n

def replaceAt {α : Type} (f : Nat→α) (t : Nat) (a : α) : Nat→α :=
  fun k=>if k=t then a else f k

theorem replaceAt_ne {α : Type} (f : Nat→α) (t : Nat) (a : α) (k : Nat) (h : k≠t) :
    replaceAt f t a k=f k := by simp [replaceAt,h]

theorem replaceAt_eq {α : Type} (f : Nat→α) (t : Nat) (a : α) :
    replaceAt f t a t=a := by simp [replaceAt]

noncomputable def history (ops : Nat→Op) (init : State) (T : Nat) (n : Node) : Hist ops init T n := by
  induction T generalizing n with
  | zero =>
    exact ⟨0,fun _=>n,fun _=>0,by omega,rfl,rfl,by intro k ha hb; omega,
      by simp [hits,switches],by simp [hits,marks]⟩
  | succ T ih =>
    have hs := selected_origin_spec ops init T n
    cases h : selectedOrigin ops init T n with
    | born v =>
      refine ⟨T+1,fun _=>n,fun _=>0,by omega,rfl,?_,by intro k ha hb; omega,?_,?_⟩
      · rw [h] at hs
        rw [hs.2]
        rfl
      · simp [hits,switches,h]
      · simp [hits,marks,h]
    | ordinary j d =>
      let H := ih (n.1,j)
      let p := replaceAt H.path (T+1) n
      let del := replaceAt H.delta T d
      have hp (k : Nat) (hk : k≤T) : p k=H.path k := replaceAt_ne _ _ _ _ (by omega)
      have hd (k : Nat) (hk : k<T) : del k=H.delta k := replaceAt_ne _ _ _ _ (by omega)
      have he : p T=(n.1,j) := (hp T (Nat.le_refl _)).trans H.endpoint
      have hpen : p (T+1)=n := replaceAt_eq _ _ _
      have hdel : del T=d := replaceAt_eq _ _ _
      refine ⟨H.start,p,del,by have := H.leT;omega,hpen,?_,?_,?_,?_⟩
      · rw [hp _ H.leT]; exact H.birth
      · intro k ha hb
        by_cases hk : k=T
        · subst k
          left
          rw [he,hpen,hdel]
          exact ⟨rfl,h⟩
        · have hk' : k<T := by omega
          have hh := H.steps k ha hk'
          unfold MarkAt at hh ⊢
          rw [hp k (by omega),hp (k+1) (by omega),hd k hk']
          exact hh
      · have hlen : T+1-H.start=(T-H.start)+1 := by have := H.leT;omega
        rw [hlen,hits_succ]
        have hc : hits (SwitchAt p) H.start (T-H.start)=hits (SwitchAt H.path) H.start (T-H.start) := by
          apply hits_congr
          intro k h1 h2
          unfold SwitchAt
          rw [hp k (by omega),hp (k+1) (by omega)]
        rw [hc,H.sw]
        have htime : H.start+(T-H.start)=T := by have := H.leT;omega
        rw [htime]
        by_cases hj : j=n.2 <;> simp [switches,h,SwitchAt,he,hpen,hj]
      · have hlen : T+1-H.start=(T-H.start)+1 := by have := H.leT;omega
        rw [hlen,hits_succ]
        have hc : hits (MarkAt p) H.start (T-H.start)=hits (MarkAt H.path) H.start (T-H.start) := by
          apply hits_congr
          intro k h1 h2
          unfold MarkAt
          rw [hp k (by omega),hp (k+1) (by omega)]
        rw [hc,H.marks_eq]
        have htime : H.start+(T-H.start)=T := by have := H.leT;omega
        rw [htime]
        cases hsign : n.1 <;> simp [marks,h,MarkAt,he,hpen,hsign]
    | mark j d =>
      have hm := mark_only_demand (ops T) n j d (h ▸ hs.1)
      let H := ih (false,j)
      let p := replaceAt H.path (T+1) n
      let del := replaceAt H.delta T d
      have hp (k : Nat) (hk : k≤T) : p k=H.path k := replaceAt_ne _ _ _ _ (by omega)
      have hd (k : Nat) (hk : k<T) : del k=H.delta k := replaceAt_ne _ _ _ _ (by omega)
      have he : p T=(false,j) := (hp T (Nat.le_refl _)).trans H.endpoint
      have hpen : p (T+1)=n := replaceAt_eq _ _ _
      have hdel : del T=d := replaceAt_eq _ _ _
      refine ⟨H.start,p,del,by have := H.leT;omega,hpen,?_,?_,?_,?_⟩
      · rw [hp _ H.leT]; exact H.birth
      · intro k ha hb
        by_cases hk : k=T
        · subst k
          right
          unfold MarkAt
          rw [he,hpen,hdel]
          exact ⟨⟨rfl,hm⟩,h⟩
        · have hk' : k<T := by omega
          have hh := H.steps k ha hk'
          unfold MarkAt at hh ⊢
          rw [hp k (by omega),hp (k+1) (by omega),hd k hk']
          exact hh
      · have hlen : T+1-H.start=(T-H.start)+1 := by have := H.leT;omega
        rw [hlen,hits_succ]
        have hc : hits (SwitchAt p) H.start (T-H.start)=hits (SwitchAt H.path) H.start (T-H.start) := by
          apply hits_congr
          intro k h1 h2
          unfold SwitchAt
          rw [hp k (by omega),hp (k+1) (by omega)]
        rw [hc,H.sw]
        have htime : H.start+(T-H.start)=T := by have := H.leT;omega
        rw [htime]
        simp [switches,h,SwitchAt,he,hpen,hm]
      · have hlen : T+1-H.start=(T-H.start)+1 := by have := H.leT;omega
        rw [hlen,hits_succ]
        have hc : hits (MarkAt p) H.start (T-H.start)=hits (MarkAt H.path) H.start (T-H.start) := by
          apply hits_congr
          intro k h1 h2
          unfold MarkAt
          rw [hp k (by omega),hp (k+1) (by omega)]
        rw [hc,H.marks_eq]
        have htime : H.start+(T-H.start)=T := by have := H.leT;omega
        rw [htime]
        simp [marks,h,MarkAt,he,hpen,hm]

theorem sign_step {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (k : Nat) (hk : H.start≤k) (hT : k<T) :
    (H.path k).1=true→(H.path (k+1)).1=true := by
  intro h
  rcases H.steps k hk hT with h1|h1
  · exact h1.1.symm.trans h
  · exact h1.1.2

theorem ordinary_if_nomark {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (k : Nat) (hk : H.start≤k) (hT : k<T)
    (hm : ¬MarkAt H.path k) :
    (H.path k).1=(H.path (k+1)).1 ∧
      Ordinary ops init k (H.path k).1 (H.path k).2 (H.path (k+1)).2 (H.delta k) := by
  rcases H.steps k hk hT with h|h
  · exact h
  · exact False.elim (hm h.1)

theorem mark_not_upper (o : Op) (n : Node) (j : Fin 3) (d : Int)
    (h : Origin.mark j d∈origins o n) : ∀ c w,o≠.upper c w := by
  intro c w he
  subst o
  obtain ⟨s,i⟩ := n
  cases s <;> by_cases hh : i=c <;> simp [origins,ordinaryArcs,freshArcs,hh] at h

theorem marked_step_not_upper {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (k : Nat) (hk : H.start≤k) (hT : k<T) (hm : MarkAt H.path k) :
    ∀ c w,ops k≠.upper c w := by
  rcases H.steps k hk hT with h|h
  · unfold MarkAt at hm
    have hh : false=true := hm.1.symm.trans (h.1.trans hm.2)
    cases hh
  · have hv := (selected_origin_spec ops init k (H.path (k+1))).1
    rw [h.2] at hv
    exact mark_not_upper _ _ _ _ hv

theorem switch_step_upper {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (k : Nat) (hk : H.start≤k) (hT : k<T) (hs : SwitchAt H.path k) :
    ∃ c w,ops k=.upper c w := by
  rcases H.steps k hk hT with h|h
  · have he := switch_upper (ordinary_available h.2) hs.2
    obtain ⟨c,w,he,_,_,_⟩ := he
    exact ⟨c,w,he⟩
  · unfold MarkAt at h
    unfold SwitchAt at hs
    have hh : false=true := h.1.1.symm.trans (hs.1.trans h.1.2)
    cases hh

theorem hits_none (P : Nat→Prop) [DecidablePred P] (a len : Nat)
    (h : ∀ k,a≤k→k<a+len→¬P k) : hits P a len=0 := by
  induction len with
  | zero => rfl
  | succ len ih =>
    have h0 := ih (fun k hk hk' =>h k hk (by omega))
    rw [hits_succ,h0,if_neg (h (a+len) (by omega) (by omega))]

theorem hits_exists (P : Nat→Prop) [DecidablePred P] (a len : Nat)
    (h : 0<hits P a len) : ∃ k,a≤k ∧ k<a+len ∧ P k := by
  by_cases he : ∃ k,a≤k ∧ k<a+len ∧ P k
  · exact he
  · have hz := hits_none P a len (fun k hk hk' hp =>he ⟨k,hk,hk',hp⟩)
    omega

theorem hits_or_bound (P Q : Nat→Prop) [DecidablePred P] [DecidablePred Q] (a len : Nat) :
    hits (fun k=>P k ∨ Q k) a len≤hits P a len+hits Q a len := by
  induction len with
  | zero => exact Nat.le_refl _
  | succ len ih =>
    rw [hits_succ,hits_succ,hits_succ]
    by_cases hp : P (a+len) <;> by_cases hq : Q (a+len) <;> simp [hp,hq] <;> omega

theorem signs_const {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (a b : Nat) (ha : H.start≤a) (_hab : a≤b) (hb : b≤T)
    (hm : ∀ k,a≤k→k<b→¬MarkAt H.path k) :
    ∀ k,a≤k→k≤b→(H.path k).1=(H.path a).1 := by
  have aux (j : Nat) (hj : a+j≤b) : (H.path (a+j)).1=(H.path a).1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hh := ordinary_if_nomark H (a+j) (by omega) (by omega) (hm (a+j) (by omega) (by omega))
      rw [Nat.add_succ]
      exact hh.1.symm.trans (ih (by omega))
  intro k hk hkb
  have h := aux (k-a) (by omega)
  rwa [show a+(k-a)=k by omega] at h

theorem switch_count_phase {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (a b : Nat) (ha : H.start≤a) (hab : a≤b) (hb : b≤T)
    (hm : ∀ k,a≤k→k<b→¬MarkAt H.path k) :
    hits (SwitchAt H.path) a (b-a)=Q2Phase.count (fun k=>(H.path k).2) a (b-a) := by
  have hc := signs_const H a b ha hab hb hm
  have aux (len : Nat) (hl : a+len≤b) :
      hits (SwitchAt H.path) a len=Q2Phase.count (fun k=>(H.path k).2) a len := by
    induction len with
    | zero => rfl
    | succ len ih =>
      rw [hits_succ,Q2Phase.count,ih (by omega)]
      have h1 := hc (a+len) (by omega) (by omega)
      have h2 := hc (a+len+1) (by omega) (by omega)
      have he : (H.path (a+len)).1=(H.path (a+len+1)).1 := h1.trans h2.symm
      by_cases hh : (H.path (a+len)).2=(H.path (a+len+1)).2 <;> simp [SwitchAt,he,hh]
  exact aux (b-a) (by omega)

def swBetween {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (a b : Nat) : Nat := hits (SwitchAt H.path) a (b-a)

theorem sw_split {ops : Nat→Op} {init : State} {T : Nat} {n : Node}
    (H : Hist ops init T n) (a k b : Nat) (ha : a≤k) (hb : k≤b) :
    swBetween H a b=swBetween H a k+swBetween H k b := by
  unfold swBetween
  have h := hits_split (SwitchAt H.path) a (k-a) (b-k)
  rwa [show (k-a)+(b-k)=b-a by omega,show a+(k-a)=k by omega] at h

theorem count_shift_general (x : Nat→Fin 3) (a b len : Nat) :
    Q2Phase.count (fun k=>x (a+k)) b len=Q2Phase.count x (a+b) len := by
  induction len with
  | zero => rfl
  | succ len ih => simp [Q2Phase.count,ih,Nat.add_assoc]

def JointBlock {ops : Nat→Op} {init : State} {T : Nat} {n m : Node}
    (H : Hist ops init T n) (G : Hist ops init T m) (a b : Nat) : Prop :=
  a≤b ∧ (∀ k,a≤k→k≤b→(H.path k).2=(G.path k).2) ∧
  (∀ k,a≤k→k<b→¬MarkAt H.path k ∧ ¬MarkAt G.path k) ∧
  2≤swBetween H a b ∧ 2≤swBetween G a b

theorem phase_from_hist {ops : Nat→Op} {init : State} {T : Nat} {n m : Node}
    (H : Hist ops init T n) (G : Hist ops init T m)
    (a b : Nat) (hHa : H.start≤a) (hGa : G.start≤a) (hab : a≤b) (hbT : b≤T)
    (hn : ∀ k≤T,Norm (numerical ops init k))
    (hu : ∀ k<T,∀ c w,ops k=.upper c w→0<w)
    (hk : ∀ k<T,∀ c w,ops k=.keep c w→0≤w)
    (hm : ∀ k,a≤k→k<b→¬MarkAt H.path k ∧ ¬MarkAt G.path k) :
    (swBetween H a b≤5 ∧ swBetween G a b≤5) ∨
    ∃ lo hi,a≤lo ∧ hi≤b ∧ JointBlock H G lo hi ∧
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
  have hAllH := hcountH 0 (b-a) (by omega) (by omega)
  have hAllG := hcountG 0 (b-a) (by omega) (by omega)
  rw [Nat.add_zero,show a+(b-a)=b by omega,Nat.sub_zero] at hAllH hAllG
  rcases hphase with h|h
  · left
    rw [hAllH,hAllG]
    omega
  · obtain ⟨lo,hi,hlo,hhi,hmeet,hpreH,hpreG,hpostH,hpostG,hcom,hSumH,hSumG⟩ := h
    by_cases hLong : 2≤Q2Phase.count x lo (hi-lo)
    · right
      refine ⟨a+lo,a+hi,by omega,by omega,?_,?_,?_⟩
      · refine ⟨by omega,?_,?_,?_,?_⟩
        · intro k hkl hkh
          have hh := (hmeet (k-a) (by omega)).mpr ⟨by omega,by omega⟩
          unfold x y at hh
          rwa [show a+(k-a)=k by omega] at hh
        · intro k h1 h2
          exact hm k (by omega) (by omega)
        · rw [hcountH lo hi hlo hhi]
          exact hLong
        · rw [hcountG lo hi hlo hhi,←hcom]
          exact hLong
      · have hh := hcountH hi (b-a) hhi (by omega)
        rw [show a+(b-a)=b by omega] at hh
        rw [hh]
        exact hpostH
      · have hh := hcountG hi (b-a) hhi (by omega)
        rw [show a+(b-a)=b by omega] at hh
        rw [hh]
        exact hpostG
    · left
      rw [hAllH,hAllG]
      omega

def markEither {ops : Nat→Op} {init : State} {T : Nat} {n m : Node}
    (H : Hist ops init T n) (G : Hist ops init T m) (k : Nat) : Prop :=
  MarkAt H.path k ∨ MarkAt G.path k

instance {ops : Nat→Op} {init : State} {T : Nat} {n m : Node}
    (H : Hist ops init T n) (G : Hist ops init T m) (k : Nat) : Decidable (markEither H G k) := by
  unfold markEither
  infer_instance

theorem break_zero {ops : Nat→Op} {init : State} {T : Nat} {n m : Node}
    (H : Hist ops init T n) (G : Hist ops init T m) (k : Nat)
    (hH : H.start≤k) (hG : G.start≤k) (hT : k<T) (hm : markEither H G k) :
    swBetween H k (k+1)=0 ∧ swBetween G k (k+1)=0 := by
  have hNoUpper : ∀ c w,ops k≠.upper c w := by
    rcases hm with hm|hm
    · exact marked_step_not_upper H k hH hT hm
    · exact marked_step_not_upper G k hG hT hm
  have h1 : ¬SwitchAt H.path k := by
    intro h
    obtain ⟨c,w,he⟩ := switch_step_upper H k hH hT h
    exact hNoUpper c w he
  have h2 : ¬SwitchAt G.path k := by
    intro h
    obtain ⟨c,w,he⟩ := switch_step_upper G k hG hT h
    exact hNoUpper c w he
  unfold swBetween
  rw [show k+1-k=1 by omega]
  simp [hits,h1,h2]

theorem pair_phases {ops : Nat→Op} {init : State} {T : Nat} {n m : Node}
    (H : Hist ops init T n) (G : Hist ops init T m)
    (a b M : Nat) (hHa : H.start≤a) (hGa : G.start≤a) (hab : a≤b) (hbT : b≤T)
    (hn : ∀ k≤T,Norm (numerical ops init k))
    (hu : ∀ k<T,∀ c w,ops k=.upper c w→0<w)
    (hk : ∀ k<T,∀ c w,ops k=.keep c w→0≤w)
    (hc : hits (markEither H G) a (b-a)≤M) :
    (swBetween H a b≤5*(M+1) ∧ swBetween G a b≤5*(M+1)) ∨
    ∃ lo hi,a≤lo ∧ hi≤b ∧ JointBlock H G lo hi ∧
      swBetween H hi b≤2+5*M ∧ swBetween G hi b≤2+5*M := by
  induction M using Nat.strongRecOn generalizing b with
  | ind M ih =>
    by_cases hbreak : ∃ k,a≤k ∧ k<b ∧ markEither H G k
    · obtain ⟨k,⟨hak,hkb,hm⟩,hmax⟩ :=
        Q2RawDecomp.exists_greatest (fun k=>a≤k ∧ k<b ∧ markEither H G k) b
          (fun k h=>Nat.le_of_lt h.2.1) hbreak
      have hSuf := phase_from_hist H G (k+1) b (by omega) (by omega) (by omega) hbT hn hu hk
        (fun j hj hj' => by
          have hNo : ¬markEither H G j := by intro h; have hh:=hmax j ⟨by omega,hj',h⟩; omega
          exact ⟨fun h=>hNo (Or.inl h),fun h=>hNo (Or.inr h)⟩)
      have h1 := hits_split (markEither H G) a (k-a) (b-k)
      rw [show (k-a)+(b-k)=b-a by omega,show a+(k-a)=k by omega] at h1
      have h2 := hits_split (markEither H G) k 1 (b-(k+1))
      rw [show 1+(b-(k+1))=b-k by omega] at h2
      have h3 : hits (markEither H G) k 1=1 := by simp [hits,hm]
      have hM : hits (markEither H G) a (k-a)≤M-1 := by omega
      have hMpos : 0<M := by omega
      have hz := break_zero H G k (by omega) (by omega) (by omega) hm
      rcases hSuf with hshort|hjoint
      · have hPre := ih (M-1) (by omega) k hak (by omega) hM
        have hEqH : swBetween H a b=swBetween H a k+swBetween H (k+1) b := by
          rw [sw_split H a k b hak (by omega),sw_split H k (k+1) b (by omega) (by omega),hz.1]
          omega
        have hEqG : swBetween G a b=swBetween G a k+swBetween G (k+1) b := by
          rw [sw_split G a k b hak (by omega),sw_split G k (k+1) b (by omega) (by omega),hz.2]
          omega
        rcases hPre with hshort'|hjoint'
        · left
          omega
        · right
          obtain ⟨lo,hi,hlo,hhi,hJ,hTailH,hTailG⟩ := hjoint'
          refine ⟨lo,hi,hlo,by omega,hJ,?_,?_⟩
          · rw [sw_split H hi k b hhi (by omega),sw_split H k (k+1) b (by omega) (by omega),hz.1]
            omega
          · rw [sw_split G hi k b hhi (by omega),sw_split G k (k+1) b (by omega) (by omega),hz.2]
            omega
      · right
        obtain ⟨lo,hi,hlo,hhi,hJ,hTailH,hTailG⟩ := hjoint
        exact ⟨lo,hi,by omega,hhi,hJ,by omega,by omega⟩
    · have hPhase := phase_from_hist H G a b hHa hGa hab hbT hn hu hk
        (fun j hj hj' => by
          have hNo : ¬markEither H G j := fun h=>hbreak ⟨j,hj,hj',h⟩
          exact ⟨fun h=>hNo (Or.inl h),fun h=>hNo (Or.inr h)⟩)
      rcases hPhase with hshort|hjoint
      · left
        omega
      · right
        obtain ⟨lo,hi,hlo,hhi,hJ,hTailH,hTailG⟩ := hjoint
        exact ⟨lo,hi,hlo,hhi,hJ,by omega,by omega⟩

theorem paired_marks_at_most_two {ops : Nat→Op} {init : State} {T : Nat} {n m : Node}
    (H : Hist ops init T n) (G : Hist ops init T m)
    (a b : Nat) (hHa : H.start≤a) (hGa : G.start≤a) (hab : a≤b) (hbT : b≤T) :
    hits (markEither H G) a (b-a)≤2 := by
  have h1 := hits_or_bound (MarkAt H.path) (MarkAt G.path) a (b-a)
  have h2 := hits_split (MarkAt H.path) H.start (a-H.start) (T-a)
  have h3 := hits_split (MarkAt G.path) G.start (a-G.start) (T-a)
  rw [show (a-H.start)+(T-a)=T-H.start by omega,show H.start+(a-H.start)=a by omega,H.marks_eq] at h2
  rw [show (a-G.start)+(T-a)=T-G.start by omega,show G.start+(a-G.start)=a by omega,G.marks_eq] at h3
  have h4 := hits_split (MarkAt H.path) a (b-a) (T-b)
  have h5 := hits_split (MarkAt G.path) a (b-a) (T-b)
  rw [show (b-a)+(T-b)=T-a by omega,show a+(b-a)=b by omega] at h4 h5
  have h6 := selected_marks_le_one ops init T n
  have h7 := selected_marks_le_one ops init T m
  exact Nat.le_trans h1 (by omega)

theorem two_long_joint (ops : Nat→Op) (init : State) (T : Nat) (n m : Node)
    (hn : ∀ k≤T,Norm (numerical ops init k))
    (hu : ∀ k<T,∀ c w,ops k=.upper c w→0<w)
    (hk : ∀ k<T,∀ c w,ops k=.keep c w→0≤w)
    (hN : 20<switches ops init T n) (hM : 20<switches ops init T m) :
    let H := history ops init T n
    let G := history ops init T m
    ∃ lo hi,max H.start G.start≤lo ∧ hi≤T ∧ JointBlock H G lo hi ∧
      swBetween H hi T≤12 ∧ swBetween G hi T≤12 := by
  let H := history ops init T n
  let G := history ops init T m
  let a := max H.start G.start
  have hHa : H.start≤a := by unfold a;omega
  have hGa : G.start≤a := by unfold a;omega
  have haT : a≤T := by unfold a; have h1:=H.leT;have h2:=G.leT;omega
  have hc := paired_marks_at_most_two H G a T hHa hGa haT (Nat.le_refl _)
  rcases pair_phases H G a T 2 hHa hGa haT (Nat.le_refl _) hn hu hk hc with hs|hj
  · have hLater : a=H.start ∨ a=G.start := by unfold a; omega
    rcases hLater with h|h
    · rw [h] at hs
      have h1 := hs.1
      unfold swBetween at h1
      rw [H.sw] at h1
      omega
    · rw [h] at hs
      have h1 := hs.2
      unfold swBetween at h1
      rw [G.sw] at h1
      omega
  · exact hj

#print axioms pair_phases
#print axioms paired_marks_at_most_two
#print axioms two_long_joint
#print axioms phase_from_hist
#print axioms switch_step_upper
#print axioms marked_step_not_upper
#print axioms signs_const
#print axioms switch_count_phase
#print axioms hits_split
#print axioms history
end Q2History
