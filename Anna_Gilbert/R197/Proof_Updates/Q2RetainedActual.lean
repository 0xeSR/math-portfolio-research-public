import Q2ReachTable
import Q2UnboundedNorm
import Q2LocalConditions
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2RetainedActual
open Q2ReachTable Q2UnboundedNorm GilbertQ2JointReplay GilbertQ2PermutationBridge GilbertQ2TraceOpBridge GilbertQ2JointProfileBridge Q2TraceBuild Q2ChosenTrace

def idPerm : Perm := ⟨0,1,2,by decide,by decide,by decide⟩

def pD (q : P) (i : Fin 3) : Int := if i=0 then q.da else if i=1 then q.db else q.dc
def pR (q : P) (i : Fin 3) : Int := if i=0 then q.ra else if i=1 then q.rb else q.rc
def permP (p : Perm) (q : P) : P :=
  ⟨pD q p.a,pD q p.b,pD q p.c,pR q p.a,pR q p.b,pR q p.c⟩

theorem permOp_id (o : Q2TraceBuild.Op) : permOp idPerm o=o := by
  cases o with
  | idle => rfl
  | upper i w => rcases Q2Profiles.fin3_cases i with rfl|rfl|rfl <;> rfl
  | lower i w => rcases Q2Profiles.fin3_cases i with rfl|rfl|rfl <;> rfl
  | keep i w => rcases Q2Profiles.fin3_cases i with rfl|rfl|rfl <;> rfl
  | remove i q K io => rcases Q2Profiles.fin3_cases i with rfl|rfl|rfl <;> rfl

theorem perm_legal (p : Perm) (q : P) (o : Q2TraceBuild.Op) :
    legal (permP p q) (convert (permOp p o)) ↔ legal q (convert o) := by
  rcases p with ⟨a,b,c,hab,hac,hbc⟩
  rcases Q2Profiles.fin3_cases a with rfl|rfl|rfl <;> rcases Q2Profiles.fin3_cases b with rfl|rfl|rfl <;>
    rcases Q2Profiles.fin3_cases c with rfl|rfl|rfl <;> try contradiction
  all_goals cases o with
  | idle=>rfl
  | upper i w=>rcases Q2Profiles.fin3_cases i with rfl|rfl|rfl <;> rfl
  | lower i w=>rcases Q2Profiles.fin3_cases i with rfl|rfl|rfl <;> rfl
  | keep i w=>rcases Q2Profiles.fin3_cases i with rfl|rfl|rfl <;> rfl
  | remove i q k io=>rcases Q2Profiles.fin3_cases i with rfl|rfl|rfl <;> rfl

theorem perm_advance (K : Int) (p : Perm) (q : P) (o : Q2TraceBuild.Op) :
    permP p (advance K q (convert o))=advance K (permP p q) (convert (permOp p o)) := by
  rcases p with ⟨a,b,c,hab,hac,hbc⟩
  rcases Q2Profiles.fin3_cases a with rfl|rfl|rfl <;> rcases Q2Profiles.fin3_cases b with rfl|rfl|rfl <;>
    rcases Q2Profiles.fin3_cases c with rfl|rfl|rfl <;> try contradiction
  all_goals cases o with
  | idle=>rfl
  | upper i w=>rcases Q2Profiles.fin3_cases i with rfl|rfl|rfl <;> rfl
  | lower i w=>rcases Q2Profiles.fin3_cases i with rfl|rfl|rfl <;> rfl
  | keep i w=>rcases Q2Profiles.fin3_cases i with rfl|rfl|rfl <;> rfl
  | remove i q k io=>rcases Q2Profiles.fin3_cases i with rfl|rfl|rfl <;> rfl

theorem perm_dom (p : Perm) (q r : P) :
    FullDom (permP p q) (permP p r) ↔ FullDom q r := by
  rcases p with ⟨a,b,c,hab,hac,hbc⟩
  rcases Q2Profiles.fin3_cases a with rfl|rfl|rfl <;> rcases Q2Profiles.fin3_cases b with rfl|rfl|rfl <;>
    rcases Q2Profiles.fin3_cases c with rfl|rfl|rfl <;> try contradiction
  all_goals simp [permP,pD,pR,FullDom] <;> omega

theorem perm_init (K : Int) (p : Perm) : permP p (initP K)=initP K := by
  rcases p with ⟨a,b,c,hab,hac,hbc⟩
  rcases Q2Profiles.fin3_cases a with rfl|rfl|rfl <;> rcases Q2Profiles.fin3_cases b with rfl|rfl|rfl <;>
    rcases Q2Profiles.fin3_cases c with rfl|rfl|rfl <;> rfl

theorem reach_perm (K : Int) (s : Schedule) (p : Perm) (t l : Nat) (q : P) :
    q∈reachable K s p t l↔∃ r∈reachable K s idPerm t l,permP p r=q := by
  induction t generalizing l q with
  | zero =>
    by_cases h:s.initLabel l=true
    · simp [reachable,h,perm_init,eq_comm]
    · simp [reachable,h]
  | succ t ih =>
    constructor
    · intro h
      obtain ⟨l',hl,a,ha,r,hr,hleg,hEq⟩:=reach_prev K s p t l q h
      obtain ⟨r',hr',he⟩:=(ih _ _).mp hr
      subst r
      have hleg':= (perm_legal p r' a).mp hleg
      have hm:=reach_next K s idPerm t l' l a r' hl ha hr' (by rwa [permOp_id])
      rw [permOp_id] at hm
      exact ⟨_,hm,(perm_advance K p r' a).trans hEq⟩
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨l',hl,a,ha,r',hr',hleg,hEq⟩:=reach_prev K s idPerm t l r hr
      rw [permOp_id] at hleg hEq
      have hm:permP p r'∈reachable K s p t l' := (ih _ _).mpr ⟨r',hr',rfl⟩
      rw [←hEq,perm_advance]
      exact reach_next K s p t l' l a _ hl ha hm ((perm_legal p r' a).mpr hleg)

theorem perm_maximal (K : Int) (s : Schedule) (p : Perm) (t l : Nat) (q : P)
    (h : maximal (reachable K s idPerm t l) q) :
    maximal (reachable K s p t l) (permP p q) := by
  constructor
  · exact (reach_perm K s p t l _).mpr ⟨q,h.1,rfl⟩
  · intro r hr hd
    obtain ⟨r',hr',he⟩:=(reach_perm K s p t l r).mp hr
    rw [←he] at hd ⊢
    rw [h.2 r' hr' ((perm_dom p q r').mp hd)]

theorem actualP_perm (K : Int) (p : Perm) (ops : Nat→Q2TraceBuild.Op) (init : State) (t : Nat) :
    actualP K p ops init t=permP p (actualP K idPerm ops init t) := by
  rcases p with ⟨a,b,c,hab,hac,hbc⟩
  rcases Q2Profiles.fin3_cases a with rfl|rfl|rfl <;> rcases Q2Profiles.fin3_cases b with rfl|rfl|rfl <;>
    rcases Q2Profiles.fin3_cases c with rfl|rfl|rfl <;> rfl

structure History (K : Int) (s : Schedule) (T l : Nat) (q : P) where
  ops : Nat→Q2TraceBuild.Op
  lab : Nat→Nat
  vals : Nat→P
  endLabel : lab T=l
  endValue : vals T=q
  startValue : vals 0=initP K
  best : ∀ k≤T,maximal (reachable K s idPerm k (lab k)) (vals k)
  chosen : ∀ k<T,lab k∈s.labels k ∧ ops k∈s.choices k (lab k) (lab (k+1))
  legal : ∀ k<T,GilbertQ2JointReplay.legal (vals k) (convert (ops k))
  step : ∀ k<T,vals (k+1)=advance K (vals k) (convert (ops k))

theorem history_exists (K : Int) (s : Schedule) (T l : Nat) (q : P)
    (h : Retained K s idPerm T l q) : Nonempty (History K s T l q) := by
  induction h with
  | @start l q hm =>
    have he : q=initP K := by
      have hh := hm.1
      by_cases hi:s.initLabel l=true <;> simp [reachable,hi] at hh
      exact hh
    refine ⟨⟨fun _=>.idle,fun _=>l,fun _=>q,rfl,rfl,he,?_,?_,?_,?_⟩⟩
    · intro k hk
      have h0:k=0:=by omega
      subst k; exact hm
    · intro k hk; omega
    · intro k hk; omega
    · intro k hk; omega
  | @next t l l' q a hPrior hL hA hLegal hMax ih =>
    obtain ⟨H⟩:=ih
    let ops : Nat→Q2TraceBuild.Op := fun k=>if k=t then a else H.ops k
    let lab : Nat→Nat := fun k=>if k=t+1 then l' else H.lab k
    let vals : Nat→P := fun k=>if k=t+1 then advance K q (convert (permOp idPerm a)) else H.vals k
    have hv (k : Nat) (hk : k≤t) : vals k=H.vals k := by simp [vals,show k≠t+1 by omega]
    have hl (k : Nat) (hk : k≤t) : lab k=H.lab k := by simp [lab,show k≠t+1 by omega]
    have ho (k : Nat) (hk : k<t) : ops k=H.ops k := by simp [ops,show k≠t by omega]
    refine ⟨⟨ops,lab,vals,by simp [lab],by simp [vals],?_,?_,?_,?_,?_⟩⟩
    · rw [hv 0 (by omega),H.startValue]
    · intro k hk
      by_cases he:k=t+1
      · subst k; simpa [lab,vals] using hMax
      · rw [hl k (by omega),hv k (by omega)]
        exact H.best k (by omega)
    · intro k hk
      by_cases he:k=t
      · subst k
        rw [hl t (by omega),H.endLabel]
        simpa [ops,lab] using And.intro hL hA
      · rw [ho k (by omega),hl k (by omega),hl (k+1) (by omega)]
        exact H.chosen k (by omega)
    · intro k hk
      by_cases he:k=t
      · subst k
        rw [hv t (by omega),H.endValue]
        simpa [ops,permOp_id] using hLegal
      · rw [hv k (by omega),ho k (by omega)]
        exact H.legal k (by omega)
    · intro k hk
      by_cases he:k=t
      · subst k
        rw [hv t (by omega),H.endValue]
        simp [ops,vals,permOp_id]
      · rw [hv k (by omega),hv (k+1) (by omega),ho k (by omega)]
        exact H.step k (by omega)

theorem amount_same (o : Q2TraceBuild.Op) :
    Q2UnboundedNorm.amount o=GilbertQ2LocalConditions.localAmount o := by cases o <;> rfl

theorem reset_same (K : Int) (o : Q2TraceBuild.Op) : sameK K o↔rightK K o := by cases o <;> rfl

theorem legal_implies_allowed (K : Int) (ops : Nat→Q2TraceBuild.Op) (init : State) (k : Nat)
    (h : GilbertQ2JointReplay.legal (actualP K idPerm ops init k) (convert (ops k))) :
    allowed (numerical ops init k) (ops k) := by
  cases ho:ops k with
  | idle => trivial
  | keep c w => trivial
  | remove c q k io => trivial
  | upper c w =>
    rcases Q2Profiles.fin3_cases c with rfl|rfl|rfl <;>
      simpa [ho,allowed,legal,convert,actualP,idPerm,Q2Disjoint.R] using h
  | lower c w =>
    rcases Q2Profiles.fin3_cases c with rfl|rfl|rfl <;>
      simp [ho,allowed,legal,convert,actualP,idPerm,Q2Disjoint.D] at h ⊢ <;> omega

theorem actual_trajectory (K : Int) (s : Schedule) (T l : Nat) (q : P)
    (H : History K s T l q) (hK : 0<K)
    (hw : ∀ k<T,0≤Q2UnboundedNorm.amount (H.ops k)∧Q2UnboundedNorm.amount (H.ops k)<K)
    (hspent : ∀ k≤T,spent H.ops k≤K)
    (hreset : ∀ k<T,sameK K (H.ops k)) :
    ∀ k≤T,H.vals k=actualP K idPerm H.ops (Q2ActualCount.initial K) k ∧
      Q2Disjoint.Norm (numerical H.ops (Q2ActualCount.initial K) k) ∧
      0≤spent H.ops k ∧ Range K (spent H.ops k) (numerical H.ops (Q2ActualCount.initial K) k) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨?_,norm_init K (by omega),Int.le_refl _,?_⟩
    · rw [H.startValue]
      simp [initP,actualP,numerical,Q2ActualCount.initial]
    · intro i
      simp [spent,numerical,Q2ActualCount.initial,Q2Disjoint.D,Q2Disjoint.R]
  | succ k ih =>
    intro hT
    obtain ⟨he,hn,h0,hr⟩:=ih (by omega)
    have hkt:k<T:=by omega
    have hW:=hw k hkt
    have hstep:=H.step k hkt
    have hlegal:=H.legal k hkt
    rw [he] at hlegal
    have hAllow:=legal_implies_allowed K H.ops (Q2ActualCount.initial K) k hlegal
    have hn' : Q2Disjoint.Norm (numerical H.ops (Q2ActualCount.initial K) (k+1)) :=
      norm_step _ _ K _ hn hr (hspent k (by omega)) hW.1 (by omega) (hreset k hkt) hAllow
    have hweights:= GilbertQ2LocalConditions.amount_converted K idPerm (H.ops k) hK (by simpa [amount_same] using hW)
    have hprof:=GilbertQ2ActualPrefix.actual_profile_segment K idPerm H.ops (Q2ActualCount.initial K) k 1
      (fun j hj1 hj2=> (reset_same _ _).mp (hreset j (by omega)))
      (fun j hj1 hj2=>by
        have hej:j=k∨j=k+1:=by omega
        rcases hej with h|h
        · rw [h]; exact hn
        · rw [h]; exact hn')
      ⟨hweights.1,hweights.2,True.intro⟩
    change actualP K idPerm H.ops (Q2ActualCount.initial K) (k+1)=
      advance K (actualP K idPerm H.ops (Q2ActualCount.initial K) k) (convert (permOp idPerm (H.ops k))) at hprof
    rw [permOp_id] at hprof
    refine ⟨?_,hn',?_,?_⟩
    · rw [hstep,he,←hprof]
    · simp only [spent]; omega
    · exact range_step _ _ K _ hn hr h0 (by omega) hW.1 (hreset k hkt)

theorem actual_prefix_maximal (K : Int) (s : Schedule) (T l : Nat) (q : P)
    (H : History K s T l q) (hK : 0<K)
    (hw : ∀ k<T,0≤Q2UnboundedNorm.amount (H.ops k)∧Q2UnboundedNorm.amount (H.ops k)<K)
    (hspent : ∀ k≤T,spent H.ops k≤K)
    (hreset : ∀ k<T,sameK K (H.ops k)) :
    (∀ p:Perm,∀ k≤T,maximal (reachable K s p k (H.lab k))
      (actualP K p H.ops (Q2ActualCount.initial K) k)) ∧
    (∀ k≤T,Q2Disjoint.Norm (numerical H.ops (Q2ActualCount.initial K) k)) ∧
    actualP K idPerm H.ops (Q2ActualCount.initial K) T=q := by
  have ht:=actual_trajectory K s T l q H hK hw hspent hreset
  refine ⟨?_,fun k hk=>(ht k hk).2.1,?_⟩
  · intro p k hk
    rw [actualP_perm,←(ht k hk).1]
    exact perm_maximal K s p k (H.lab k) (H.vals k) (H.best k hk)
  · rw [←(ht T (Nat.le_refl _)).1,H.endValue]

#print axioms legal_implies_allowed
#print axioms actual_trajectory
#print axioms actual_prefix_maximal
#print axioms history_exists
#print axioms perm_legal
#print axioms perm_advance
#print axioms perm_dom
#print axioms reach_perm
#print axioms perm_maximal
#print axioms actualP_perm
end Q2RetainedActual
