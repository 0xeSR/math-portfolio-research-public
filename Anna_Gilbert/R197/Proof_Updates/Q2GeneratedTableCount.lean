import Q2UniformReachCount
import Q2RetainedActual
namespace GilbertQ2GeneratedTableCount
open GilbertQ2UniformReachCount GilbertQ2LocalConditions GilbertQ2JointReplay GilbertQ2Repair GilbertQ2TraceOpBridge
open Q2TraceBuild Q2ChosenTrace Q2Disjoint Q2Offsets Q2ActualCount Q2UniformCount Q2ReachTable Q2RetainedActual Q2UnboundedNorm
set_option autoImplicit false
set_option maxHeartbeats 10000000

def profileOf (q:P) : Profile := fun i=> if i=0 then q.da else if i=1 then q.db else if i=2 then q.dc else if i=3 then -q.ra else if i=4 then -q.rb else -q.rc

def decodeProfile (p:Profile) : P := ⟨p 0,p 1,p 2,-p 3,-p 4,-p 5⟩

theorem decode_profile (q:P) : decodeProfile (profileOf q)=q := by cases q;simp [decodeProfile,profileOf]

theorem profile_injective {q r:P} (h:profileOf q=profileOf r) : q=r := by
  have hh:=congrArg decodeProfile h
  rwa [decode_profile,decode_profile] at hh

theorem profile_dominance (q r:P) : dominates (profileOf q) (profileOf r)→FullDom r q := by
  intro h
  have h0:=h 0;have h1:=h 1;have h2:=h 2;have h3:=h 3;have h4:=h 4;have h5:=h 5
  simp [profileOf] at h0 h1 h2 h3 h4 h5
  unfold FullDom;omega

theorem profile_actual (K:Int) (ops:Nat→Q2TraceBuild.Op) (T:Nat) (q:P)
    (h:GilbertQ2JointProfileBridge.actualP K idPerm ops (Q2ActualCount.initial K) T=q) :
    ∀ i,profileOf q i=Q2ActualCount.clip K (numerical ops (Q2ActualCount.initial K) T) (nodeOf i) := by
  intro i
  have hh:i=0∨i=1∨i=2∨i=3∨i=4∨i=5:=by omega
  rw [←h]
  rcases hh with h|h|h|h|h|h <;> subst i <;>
    simp [profileOf,GilbertQ2JointProfileBridge.actualP,idPerm,Q2ActualCount.clip,nodeOf] <;> rfl

def boundSum (W:Nat→Int) : Nat→Int
  | 0=>0
  | k+1=>boundSum W k+W k

theorem bound_sum_nonneg (W:Nat→Int) (T:Nat) (hw:∀ k<T,0≤W k) : 0≤boundSum W T := by
  induction T with
  | zero=>exact Int.le_refl _
  | succ T ih=>have h:=ih (fun k hk=>hw k (by omega));have ht:=hw T (by omega);simp only [boundSum];omega

theorem bound_sum_mono (W:Nat→Int) (T:Nat) (hw:∀ k<T,0≤W k) : ∀ k≤T,boundSum W k≤boundSum W T := by
  induction T with
  | zero=>
    intro k hk
    have h:k=0:=by omega
    rw [h]
    exact Int.le_refl _
  | succ T ih=>
    intro k hk
    by_cases he:k=T+1
    · subst k;exact Int.le_refl _
    · have h:=ih (fun j hj=>hw j (by omega)) k (by omega)
      have ht:=hw T (by omega)
      simp only [boundSum];omega

theorem spent_bound (W:Nat→Int) (ops:Nat→Q2TraceBuild.Op) (T:Nat)
    (hw:∀ k<T,Q2UnboundedNorm.amount (ops k)≤W k) : ∀ k≤T,spent ops k≤boundSum W k := by
  intro k hk
  induction k with
  | zero=>exact Int.le_refl _
  | succ k ih=>
    have hh:=ih (by omega)
    have h:=hw k (by omega)
    simp only [spent,boundSum];omega

theorem local_below_total (W:Nat→Int) (T k:Nat) (hw:∀ j<T,0≤W j) (hk:k<T) : W k≤boundSum W T := by
  have h:=bound_sum_nonneg W k (fun j hj=>hw j (by omega))
  have hh:=bound_sum_mono W T hw (k+1) (by omega)
  simp only [boundSum] at hh
  omega

/- The polynomial bound now applies to the actual generated table,
   not a separately supplied family of selected trajectories. Each
   maximal row admits a retained witness by the dominance lemma. -/
theorem generated_maximal_table_count (K:Int) (M:Motion) (T C L Ccap:Nat)
    (choices:Nat→List Q2TraceBuild.Op) (s:Schedule) (caps:Nat→List Int) (W:Nat→Int)
    (l:Nat) (qs:List P)
    (hK:0<K) (hchoices:∀ t<T,(choices t).length≤C)
    (hlabels:∀ t≤T,(s.labels t).length≤L) (hcaps:∀ t<T,(caps t).length≤Ccap)
    (hl:l∈s.labels T)
    (hW:∀ k<T,0≤W k) (hTotal:boundSum W T<K)
    (hOps:∀ k<T,∀ prev next,∀ o∈s.choices k prev next,
      o∈choices k ∧ (∀ i,M k i=motion o i) ∧
      0≤Q2UnboundedNorm.amount o ∧ Q2UnboundedNorm.amount o≤W k ∧ sameK K o ∧
      (∀ c w,o=.upper c w→0<w∧w∈caps k))
    (hND:qs.Nodup) (hMax:∀ q∈qs,maximal (reachable K s idPerm T l) q) :
    qs.length≤countBound (2*(7+T*(C*24)+(T+1)*((T+1)*3))) (T*(L*(6*Ccap))) := by
  classical
  cases qs with
  | nil=>simp
  | cons q qs=>
    let all:=q::qs
    let profiles:=all.map profileOf
    have hq:q∈all:=by simp [all]
    -- choose an actual row for each profile; off-table inputs use q
    let chooseP:Profile→P:=fun p=>if decodeProfile p∈all then decodeProfile p else q
    have hchoose:∀ p,chooseP p∈all:=by
      intro p;unfold chooseP;split <;> assumption
    have existsH:∀ p,Nonempty (History K s T l (chooseP p)):=fun p=>history_exists K s T l _ (retained_history K s idPerm T l _ (hMax _ (hchoose p)))
    let H:∀ p,History K s T l (chooseP p):=fun p=>Classical.choice (existsH p)
    have spec:∀ p,∀ k<T,
      (H p).ops k∈choices k ∧ (∀ i,M k i=motion ((H p).ops k) i) ∧
      0≤Q2UnboundedNorm.amount ((H p).ops k) ∧ Q2UnboundedNorm.amount ((H p).ops k)≤W k ∧ sameK K ((H p).ops k) ∧
      (∀ c w,(H p).ops k=.upper c w→0<w∧w∈caps k) := by
      intro p k hk
      exact hOps k hk _ _ _ ((H p).chosen k hk).2
    have hw:∀ p,∀ k<T,0≤Q2UnboundedNorm.amount ((H p).ops k)∧Q2UnboundedNorm.amount ((H p).ops k)<K:=by
      intro p k hk
      have h:=spec p k hk
      have hh:=local_below_total W T k hW hk
      exact ⟨h.2.2.1,by omega⟩
    have hSpent:∀ p,∀ k≤T,spent (H p).ops k≤K:=by
      intro p k hk
      have hh:=spent_bound W (H p).ops T (fun j hj=>(spec p j hj).2.2.2.1) k hk
      have hmono:=bound_sum_mono W T hW k hk
      omega
    have hReset:∀ p,∀ k<T,sameK K ((H p).ops k):=fun p k hk=>(spec p k hk).2.2.2.2.1
    have hActual:∀ p,
      (∀ perm:GilbertQ2PermutationBridge.Perm,∀ k≤T,maximal (reachable K s perm k ((H p).lab k)) (GilbertQ2JointProfileBridge.actualP K perm (H p).ops (Q2ActualCount.initial K) k)) ∧
      (∀ k≤T,Norm (numerical (H p).ops (Q2ActualCount.initial K) k)) ∧
      GilbertQ2JointProfileBridge.actualP K idPerm (H p).ops (Q2ActualCount.initial K) T=chooseP p :=by
      intro p
      exact actual_prefix_maximal K s T l _ (H p) hK (hw p) (hSpent p) (hReset p)
    have hProf:∀ p∈profiles,∀ i,p i=Q2ActualCount.clip K (numerical (H p).ops (Q2ActualCount.initial K) T) (nodeOf i):=by
      intro p hp i
      obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hp
      have he:chooseP (profileOf r)=r:=by simp [chooseP,decode_profile,hr]
      have hh:=(hActual (profileOf r)).2.2
      exact profile_actual K _ T r (hh.trans he) i
    have hn':profiles.Nodup:=by
      have aux:∀ xs:List P,xs.Nodup→(xs.map profileOf).Nodup:=by
        intro xs hx
        induction xs with
        | nil=>simp
        | cons a t ih=>
          have hh:=List.nodup_cons.mp hx
          apply List.nodup_cons.mpr
          refine ⟨?_,ih hh.2⟩
          intro h
          obtain ⟨b,hb,he⟩:=List.mem_map.mp h
          have hba:=profile_injective he
          subst b
          exact hh.1 hb
      exact aux all hND
    have ha':∀ a,a∈profiles→∀ b,b∈profiles→dominates a b→a=b:=by
      intro a ha b hb hd
      obtain ⟨a',ha',rfl⟩:=List.mem_map.mp ha
      obtain ⟨b',hb',rfl⟩:=List.mem_map.mp hb
      have h:= (hMax b' hb').2 a' (hMax a' ha').1 (profile_dominance a' b' hd)
      rw [h]
    have hc:=uniform_reachable_count K M T C L Ccap choices s caps profiles (fun p=>(H p).ops) (fun p=>(H p).lab)
      hK hchoices hlabels hcaps
      (fun p k hk=>(spec p k hk).1) (fun p k hk=>(spec p k hk).2.1)
      (fun p=>(hActual p).2.1)
      (fun p k hk c w he=>((spec p k hk).2.2.2.2.2 c w he).1)
      (fun p k hk c w he=>by have hh:=(hw p k hk).1;rw [he] at hh;exact hh)
      (fun p k hk=>by rw [←amount_same];exact hw p k hk)
      (fun p k hk=>(reset_same _ _).mp (hReset p k hk))
      (fun p k hk=>by
        by_cases he:k=T
        · rw [he,(H p).endLabel]
          exact hl
        · exact ((H p).chosen k (by omega)).1)
      (fun p k hk=>((H p).chosen k hk).2)
      (fun p k hk c w he=>((spec p k hk).2.2.2.2.2 c w he).2)
      (fun p=>(hActual p).1) hProf hn' ha'
    simpa [profiles,all] using hc

#print axioms generated_maximal_table_count
end GilbertQ2GeneratedTableCount
