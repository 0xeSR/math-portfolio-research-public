import Q2ActualCenterClosure
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2ReachTable
open GilbertQ2ActualCenterClosure GilbertQ2JointReplay GilbertQ2ActualExtrema GilbertQ2PermutationBridge GilbertQ2JointProfileBridge GilbertQ2TraceOpBridge Q2TraceBuild Q2ChosenTrace

structure Schedule where
  labels : Nat→List Nat
  initLabel : Nat→Bool
  choices : Nat→Nat→Nat→List Q2TraceBuild.Op

def initP (K : Int) : P := ⟨K,K,K,0,0,0⟩

instance (p : P) (o : GilbertQ2JointReplay.Op) : Decidable (legal p o) := by
  cases o <;> unfold legal <;> infer_instance

def reachable (K : Int) (s : Schedule) (p : Perm) : Nat→Nat→List P
| 0,l => if s.initLabel l then [initP K] else []
| t+1,l =>
  (s.labels t).flatMap fun prev =>
    (s.choices t prev l).flatMap fun a =>
      ((reachable K s p t prev).filter fun r=>decide (legal r (convert (permOp p a)))).map
        fun r=>advance K r (convert (permOp p a))

theorem reach_next (K : Int) (s : Schedule) (p : Perm) (t l l' : Nat)
    (a : Q2TraceBuild.Op) (q : P) (hL : l∈s.labels t)
    (hA : a∈s.choices t l l') (hQ : q∈reachable K s p t l)
    (hLegal : legal q (convert (permOp p a))) :
    advance K q (convert (permOp p a))∈reachable K s p (t+1) l' := by
  unfold reachable
  exact List.mem_flatMap.mpr ⟨l,hL,List.mem_flatMap.mpr ⟨a,hA,List.mem_map.mpr
    ⟨q,List.mem_filter.mpr ⟨hQ,by simp [hLegal]⟩,rfl⟩⟩⟩

theorem reach_prev (K : Int) (s : Schedule) (p : Perm) (t l' : Nat) (q : P)
    (hQ : q∈reachable K s p (t+1) l') :
    ∃ l∈s.labels t,∃ a∈s.choices t l l',∃ r∈reachable K s p t l,
      legal r (convert (permOp p a)) ∧ advance K r (convert (permOp p a))=q := by
  unfold reachable at hQ
  obtain ⟨l,hl,h1⟩:=List.mem_flatMap.mp hQ
  obtain ⟨a,ha,h2⟩:=List.mem_flatMap.mp h1
  obtain ⟨r,hr,h3⟩:=List.mem_map.mp h2
  obtain ⟨hr',h4⟩:=List.mem_filter.mp hr
  exact ⟨l,hl,a,ha,r,hr',of_decide_eq_true h4,h3⟩

theorem replay_reachable (K : Int) (s : Schedule) (p : Perm) (ops : Nat→Q2TraceBuild.Op)
    (lab : Nat→Nat) (t len : Nat) (q : P)
    (hQ : q∈reachable K s p t (lab t))
    (hL : ∀ k,t≤k→k<t+len→lab k∈s.labels k)
    (hA : ∀ k,t≤k→k<t+len→ops k∈s.choices k (lab k) (lab (k+1)))
    (hLegal : legalRun K q (permSegment p ops t len)) :
    run K q (permSegment p ops t len)∈reachable K s p (t+len) (lab (t+len)) := by
  induction len generalizing t q with
  | zero => simpa [permSegment,run] using hQ
  | succ len ih =>
    change legal q (convert (permOp p (ops t))) ∧
      legalRun K (advance K q (convert (permOp p (ops t)))) (permSegment p ops (t+1) len) at hLegal
    have hNext := reach_next K s p t (lab t) (lab (t+1)) (ops t) q
      (hL t (by omega) (by omega)) (hA t (by omega) (by omega)) hQ hLegal.1
    rw [show t+(len+1)=t+1+len by omega]
    exact ih (t+1) _ hNext (fun k h1 h2=>hL k (by omega) (by omega))
      (fun k h1 h2=>hA k (by omega) (by omega)) hLegal.2

def maximal (qs : List P) (q : P) : Prop :=
  q∈qs ∧ ∀ r∈qs,FullDom q r→q=r

theorem dom_refl (p : P) : FullDom p p := by unfold FullDom; omega
theorem dom_trans (p q r : P) (h1 : FullDom p q) (h2 : FullDom q r) : FullDom p r := by
  unfold FullDom at *; omega
theorem dom_antisymm (p q : P) (h1 : FullDom p q) (h2 : FullDom q p) : p=q := by
  cases p; cases q; unfold FullDom at *; dsimp at *; congr 1 <;> omega

theorem maximal_exists (qs : List P) (q : P) (hq : q∈qs) :
    ∃ r,maximal qs r ∧ FullDom q r := by
  classical
  induction qs generalizing q with
  | nil => simp at hq
  | cons a qs ih =>
    by_cases h : ∃ q'∈qs,FullDom q q'
    · obtain ⟨q',hq',hd⟩:=h
      obtain ⟨r,hr,hd'⟩:=ih q' hq'
      by_cases hA : FullDom r a
      · refine ⟨a,⟨by simp,?_⟩,dom_trans _ _ _ (dom_trans _ _ _ hd hd') hA⟩
        intro x hx hax
        rcases List.mem_cons.mp hx with rfl|hx
        · rfl
        · have hh:=hr.2 x hx (dom_trans _ _ _ hA hax)
          subst x
          exact dom_antisymm _ _ hax hA
      · refine ⟨r,⟨List.mem_cons_of_mem _ hr.1,?_⟩,dom_trans _ _ _ hd hd'⟩
        intro x hx hdx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact False.elim (hA hdx)
        · exact hr.2 x hx hdx
    · have he:q=a := by
        rcases List.mem_cons.mp hq with hh|hh
        · exact hh
        · exact False.elim (h ⟨q,hh,dom_refl _⟩)
      subst q
      refine ⟨a,⟨by simp,?_⟩,dom_refl _⟩
      intro x hx hdx
      rcases List.mem_cons.mp hx with rfl|hx
      · rfl
      · exact False.elim (h ⟨x,hx,hdx⟩)

theorem legal_monotone (p q : P) (o : GilbertQ2JointReplay.Op)
    (hd : FullDom p q) (h : legal p o) : legal q o := by
  cases o <;> unfold FullDom at hd <;> simp [legal] at * <;> omega

theorem advance_monotone (K : Int) (p q : P) (o : GilbertQ2JointReplay.Op)
    (hd : FullDom p q) : FullDom (advance K p o) (advance K q o) := by
  cases o <;> unfold FullDom at * <;> simp [advance] <;> omega

inductive Retained (K : Int) (s : Schedule) (p : Perm) : Nat→Nat→P→Prop
| start {l q} : maximal (reachable K s p 0 l) q→Retained K s p 0 l q
| next {t l l' q a} : Retained K s p t l q→l∈s.labels t→a∈s.choices t l l'→
  legal q (convert (permOp p a))→
  maximal (reachable K s p (t+1) l') (advance K q (convert (permOp p a)))→
  Retained K s p (t+1) l' (advance K q (convert (permOp p a)))

theorem retained_history (K : Int) (s : Schedule) (p : Perm) (t l : Nat) (q : P)
    (hQ : maximal (reachable K s p t l) q) : Retained K s p t l q := by
  induction t generalizing l q with
  | zero => exact .start hQ
  | succ t ih =>
    obtain ⟨prev,hPrev,a,hA,r,hr,hLegal,hEq⟩:=reach_prev K s p t l q hQ.1
    obtain ⟨r',hr',hd⟩:=maximal_exists _ _ hr
    have hLegal':=legal_monotone r r' (convert (permOp p a)) hd hLegal
    have hNext:=reach_next K s p t prev l a r' hPrev hA hr'.1 hLegal'
    have hDom:=advance_monotone K r r' (convert (permOp p a)) hd
    rw [hEq] at hDom
    have hSame:=hQ.2 _ hNext hDom
    rw [hSame] at hQ ⊢
    exact .next (ih _ _ hr') hPrev hA hLegal' hQ

def perms : List Perm :=
  [⟨0,1,2,by decide,by decide,by decide⟩,⟨0,2,1,by decide,by decide,by decide⟩,
   ⟨1,0,2,by decide,by decide,by decide⟩,⟨1,2,0,by decide,by decide,by decide⟩,
   ⟨2,0,1,by decide,by decide,by decide⟩,⟨2,1,0,by decide,by decide,by decide⟩]

theorem perms_all (p : Perm) : p∈perms := by
  rcases p with ⟨a,b,c,hab,hac,hbc⟩
  rcases Q2Profiles.fin3_cases a with rfl|rfl|rfl <;>
    rcases Q2Profiles.fin3_cases b with rfl|rfl|rfl <;>
    rcases Q2Profiles.fin3_cases c with rfl|rfl|rfl <;> try contradiction
  all_goals simp [perms]

structure Record where
  t : Nat
  label : Nat
  perm : Perm
  cap : Int

def records (s : Schedule) (caps : Nat→List Int) (T : Nat) : List Record :=
  (List.range T).flatMap fun t=>
    (s.labels (t+1)).flatMap fun l=>
      perms.flatMap fun p=>(caps t).map fun w=>⟨t+1,l,p,w⟩

def labelList (s : Schedule) (caps : Nat→List Int) (T : Nat) : List Nat :=
  List.range (records s caps T).length

def layer (K : Int) (s : Schedule) (caps : Nat→List Int) (T i : Nat) : List P :=
  match (records s caps T)[i]? with
  | none => []
  | some r => reachable K s r.perm r.t r.label

def weight (s : Schedule) (caps : Nat→List Int) (T i : Nat) : Int :=
  match (records s caps T)[i]? with
  | none => 0
  | some r => r.cap

theorem record_lookup (K : Int) (s : Schedule) (caps : Nat→List Int) (T t l : Nat)
    (p : Perm) (w : Int) (ht : t<T) (hl : l∈s.labels (t+1)) (hw : w∈caps t) :
    ∃ i,i∈labelList s caps T ∧ weight s caps T i=w ∧ layer K s caps T i=reachable K s p (t+1) l := by
  have hm : Record.mk (t+1) l p w∈records s caps T := by
    unfold records
    exact List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ht,List.mem_flatMap.mpr
      ⟨l,hl,List.mem_flatMap.mpr ⟨p,perms_all p,List.mem_map.mpr ⟨w,hw,rfl⟩⟩⟩⟩
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hm
  refine ⟨i,List.mem_range.mpr hi,?_,?_⟩
  · unfold weight
    rw [List.getElem?_eq_getElem hi,he]
  · unfold layer
    rw [List.getElem?_eq_getElem hi,he]

theorem records_bound (s : Schedule) (caps : Nat→List Int) (T L C : Nat)
    (hl : ∀ t≤T,(s.labels t).length≤L) (hc : ∀ t<T,(caps t).length≤C) :
    (labelList s caps T).length≤T*(L*(6*C)) := by
  have h := Q2Offsets.flatMap_bound (List.range T)
    (fun t=>(s.labels (t+1)).flatMap fun l=>perms.flatMap fun p=>(caps t).map fun w=>Record.mk (t+1) l p w) (L*(6*C)) (by
      intro t ht
      apply Nat.le_trans (Q2Offsets.flatMap_bound _ _ (6*C) _)
      · exact Nat.mul_le_mul_right _ (hl (t+1) (by have hh:=List.mem_range.mp ht;omega))
      · intro l _
        apply Nat.le_trans (Q2Offsets.flatMap_bound _ _ C (fun _ _=>by simpa using hc t (List.mem_range.mp ht)))
        change perms.length*C≤6*C
        exact Nat.le_refl _)
  simpa [records,labelList] using h

theorem layerOK_from_actual_table (K : Int) (s : Schedule) (caps : Nat→List Int) (T : Nat)
    (ops : Nat→Q2TraceBuild.Op) (init : State) (lab : Nat→Nat)
    (hl : ∀ k≤T,lab k∈s.labels k)
    (ha : ∀ k<T,ops k∈s.choices k (lab k) (lab (k+1)))
    (hc : ∀ k<T,∀ c w,ops k=.upper c w→w∈caps k)
    (hbest : ∀ p:Perm,∀ k≤T,maximal (reachable K s p k (lab k)) (actualP K p ops init k)) :
    LayerOK K ops init T (labelList s caps T) (layer K s caps T) (weight s caps T) := by
  intro t u p w htu hu hop
  have ht:t<T:=by omega
  obtain ⟨i,hi,hw,hr⟩:=record_lookup K s caps T t (lab (t+1)) p w ht (hl (t+1) (by omega)) (hc t ht p.c w hop)
  refine ⟨i,hi,hw,?_,?_⟩
  · rw [hr]
    exact (hbest p (t+1) (by omega)).1
  · intro q hq hlegal hstrict
    rw [hr] at hq
    have hreach:=replay_reachable K s p ops lab (t+1) (u-(t+1)) q hq
      (fun k h1 h2=>hl k (by omega)) (fun k h1 h2=>ha k (by omega)) hlegal
    rw [show t+1+(u-(t+1))=u by omega] at hreach
    have he:actualP K p ops init u=run K q (permSegment p ops (t+1) (u-(t+1))) :=
      (hbest p u (by omega)).2 _ hreach hstrict.1
    rw [←he] at hstrict
    unfold StrictDom at hstrict
    omega

#print axioms perms_all
#print axioms record_lookup
#print axioms records_bound
#print axioms layerOK_from_actual_table
#print axioms reach_next
#print axioms reach_prev
#print axioms replay_reachable
#print axioms maximal_exists
#print axioms advance_monotone
#print axioms legal_monotone
#print axioms retained_history
end Q2ReachTable
