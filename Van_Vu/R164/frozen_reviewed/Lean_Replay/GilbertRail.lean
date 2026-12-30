import Std
namespace GilbertRail
open Lean.Grind
inductive V (n:Nat) where
 | s | t
 | p (rail:Bool)(i:Fin (n+1))
 | m (rail:Bool)(i:Fin (n+1))
 | q (rail:Bool)(i:Fin (n+1))
 deriving DecidableEq,Repr
inductive E (n:Nat) where
 | terminal
 | lead (r:Bool)
 | tail (r:Bool)
 | short (r:Bool)(i:Fin (n+1))
 | det1 (r:Bool)(i:Fin (n+1))
 | det2 (r:Bool)(i:Fin (n+1))
 | rungP (i:Fin (n+1))
 | rungQ (i:Fin (n+1))
 | link (r:Bool)(i:Fin n)
 deriving DecidableEq,Repr
def fstStage (n:Nat):Fin (n+1):=⟨0,by omega⟩
def lstStage (n:Nat):Fin (n+1):=⟨n,by omega⟩
def stage0 {n:Nat}(i:Fin n):Fin (n+1):=⟨i,by omega⟩
def stage1 {n:Nat}(i:Fin n):Fin (n+1):=⟨i.val+1,by omega⟩
def endpoints {n:Nat}:E n→V n×V n
 | .terminal=>(.s,.t)
 | .lead r=>(.s,.p r (fstStage n))
 | .tail r=>(.q r (lstStage n),.t)
 | .short r i=>(.p r i,.q r i)
 | .det1 r i=>(.p r i,.m r i)
 | .det2 r i=>(.m r i,.q r i)
 | .rungP i=>(.p false i,.p true i)
 | .rungQ i=>(.q false i,.q true i)
 | .link r i=>(.q r (stage0 i),.p r (stage1 i))
def charge {n:Nat}:E n→Option (Fin (n+1))
 | .short _ i=>some i
 | .rungP i=>some i
 | .rungQ i=>some i
 | _=>none
def selectedRail {n:Nat}:E n→Bool
 | .short r _=>r
 | _=>false
theorem endpoints_ne {n:Nat}(e:E n):(endpoints e).1≠(endpoints e).2:=by cases e <;> simp [endpoints]
theorem edge_simple {n:Nat}(e f:E n):
   (endpoints e=endpoints f∨endpoints e=((endpoints f).2,(endpoints f).1))→e=f:=by
  cases e <;> cases f <;> simp [endpoints,stage0,stage1,Fin.ext_iff] <;> omega
inductive Walk (n:Nat):V n→V n→Type where
 | nil (v:V n):Walk n v v
 | edge (e:E n):Walk n (endpoints e).1 (endpoints e).2
 | rev (e:E n):Walk n (endpoints e).2 (endpoints e).1
 | cat {u v w:V n}(p:Walk n u v)(q:Walk n v w):Walk n u w
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
def total : Nat→(Nat→K)→K
 | 0,_=>0
 | n+1,x=>total n x+x n
def item (x:Nat→K)(a:Nat→Bool)(r:Bool)(i:Nat):K:=if a i=r then x i else 0
def pref (x:Nat→K)(a:Nat→Bool)(r:Bool)(i:Nat):K:=total i (item x a r)
def Lambda (T:K):K:=T+3
def Wterm (n:Nat)(T:K):K:=2*Lambda T+6*(n:K)+2+2*T
def wt {n:Nat}(x:Nat→K)(T:K):E n→K
 | .terminal=>Wterm n T
 | .lead _=>Lambda T
 | .tail _=>Lambda T
 | .short _ _=>2
 | .det1 _ i=>x i+1
 | .det2 _ i=>x i+1
 | .rungP _=>2*T+6
 | .rungQ _=>2*T
 | .link _ _=>4
structure Repair (n:Nat)(x:Nat→K)(T:K) where
 dist : V n→V n→K
 support : List (E n)
 budget : support.length≤n+1
 nonneg : ∀v w,0≤dist v w
 self : ∀v,dist v v=0
 symm : ∀v w,dist v w=dist w v
 triangle : ∀v w z,dist v z≤dist v w+dist w z
 edge_pos : ∀e:E n,0<dist (endpoints e).1 (endpoints e).2
 unchanged : ∀e:E n,e∉support→dist (endpoints e).1 (endpoints e).2=wt x T e
def IncreaseOnly {n:Nat}{x:Nat→K}{T:K}(R:Repair n x T):Prop:=
  ∀e:E n,wt x T e≤R.dist (endpoints e).1 (endpoints e).2
theorem nodup_ofFn {A:Type}{m:Nat}(f:Fin m→A)(h:∀i j,f i=f j→i=j):
    (List.ofFn f).Nodup:=by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  rw [List.getElem_ofFn,List.getElem_ofFn]
  intro he
  have hh:=h _ _ he
  have hv:=congrArg Fin.val hh
  change i=j at hv
  omega
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pref_succ (x:Nat→K)(a:Nat→Bool)(r:Bool)(i:Nat):
    pref x a r (i+1)=pref x a r i+item x a r i:=rfl
theorem pref_split (x:Nat→K)(a:Nat→Bool)(k:Nat):
    pref x a false k+pref x a true k=total k x:=by
  induction k with
  | zero=>simp [pref,total];grind
  | succ k ih =>
    rw [pref_succ,pref_succ,total]
    unfold item
    cases a k <;> simp <;> grind
theorem item_nonneg (x:Nat→K)(a:Nat→Bool)(r:Bool)(i:Nat)(hx:0≤x i):
    0≤item x a r i:=by unfold item;split <;> grind
theorem pref_nonneg (x:Nat→K)(a:Nat→Bool)(r:Bool)(k:Nat)(hx:∀i<k,0≤x i):0≤pref x a r k:=by
  induction k with
  | zero=>simp [pref,total]
  | succ k ih =>
    rw [pref_succ]
    have h1:=ih (fun i hi=>hx i (by omega))
    have h2:=item_nonneg x a r k (hx k (by omega))
    grind
theorem pref_mono (x:Nat→K)(a:Nat→Bool)(r:Bool)(i j:Nat)(h:i≤j)(hx:∀k<j,0≤x k):
    pref x a r i≤pref x a r j:=by
  induction h with
  | refl=>grind
  | @step j h ih =>
    rw [pref_succ]
    have h1:=ih (fun k hk=>hx k (by omega))
    have h2:=item_nonneg x a r j (hx j (by omega))
    grind
theorem cast_nonneg (i:Nat):0≤(i:K):=by
  induction i with
  | zero => rw [Semiring.natCast_zero];grind
  | succ i ih=>rw [Semiring.natCast_succ];grind
namespace Repair
variable {n:Nat}{x:Nat→K}{T:K}(R:Repair n x T)
theorem hit_stage (i:Fin (n+1)):
  ∃e∈R.support,charge e=some i:=by
  by_cases h:∃e∈R.support,charge e=some i
  · exact h
  · exfalso
    have h1:E.short false i∉R.support:=fun he=>h ⟨_,he,rfl⟩
    have h2:E.short true i∉R.support:=fun he=>h ⟨_,he,rfl⟩
    have h3:E.rungP i∉R.support:=fun he=>h ⟨_,he,rfl⟩
    have h4:E.rungQ i∉R.support:=fun he=>h ⟨_,he,rfl⟩
    have e1:=R.unchanged _ h1
    have e2:=R.unchanged _ h2
    have e3:=R.unchanged _ h3
    have e4:=R.unchanged _ h4
    simp [endpoints,wt] at e1 e2 e3 e4
    have t1:=R.triangle (V.p false i) (V.q false i) (V.p true i)
    have t2:=R.triangle (V.q false i) (V.q true i) (V.p true i)
    rw [R.symm (V.q true i) (V.p true i)] at t2
    grind
noncomputable def chosen (i:Fin (n+1)):E n:=Classical.choose (R.hit_stage i)
theorem chosen_mem (i:Fin (n+1)):R.chosen i∈R.support:=(Classical.choose_spec (R.hit_stage i)).1
theorem chosen_charge (i:Fin (n+1)):charge (R.chosen i)=some i:=(Classical.choose_spec (R.hit_stage i)).2
theorem chosen_injective (i j:Fin (n+1))(h:R.chosen i=R.chosen j):i=j:=by
  have hi:=R.chosen_charge i
  have hj:=R.chosen_charge j
  rw [h,hj] at hi
  exact (Option.some.inj hi).symm
theorem support_exact (e:E n):e∈R.support↔∃i:Fin (n+1),R.chosen i=e:=by
  constructor
  · intro he
    by_cases h:∃i:Fin (n+1),R.chosen i=e
    · exact h
    · exfalso
      have hn:(List.ofFn R.chosen).Nodup:=nodup_ofFn R.chosen R.chosen_injective
      have hs:(e::List.ofFn R.chosen).Nodup:=by
        rw [List.nodup_cons];exact ⟨fun he=>h (List.mem_ofFn.mp he),hn⟩
      have hl:∀a∈e::List.ofFn R.chosen,a∈R.support:=by
        intro a ha
        rw [List.mem_cons] at ha
        rcases ha with rfl|ha
        · exact he
        · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha
          exact R.chosen_mem i
      have hlen:=hs.length_le_of_subset hl
      simp only [List.length_cons,List.length_ofFn] at hlen
      have hb:=R.budget
      omega
  · rintro ⟨i,rfl⟩
    exact R.chosen_mem i
theorem none_unchanged (e:E n)(h:charge e=none):
    R.dist (endpoints e).1 (endpoints e).2=wt x T e:=by
  apply R.unchanged
  intro he
  obtain ⟨i,hi⟩:=R.support_exact e |>.mp he
  have hh:=R.chosen_charge i
  rw [hi,h] at hh
  contradiction
noncomputable def assignment (k:Nat):Bool:=if h:k<n+1 then selectedRail (R.chosen ⟨k,h⟩) else false
theorem short_unchanged (r:Bool)(i:Fin (n+1))(h:R.assignment i≠r):
    R.dist (V.p r i) (V.q r i)=2:=by
  have he:E.short r i∉R.support:=by
    intro hs
    obtain ⟨j,hj⟩:=(R.support_exact _).mp hs
    have hc:=R.chosen_charge j
    rw [hj] at hc
    have heq:i=j:=Option.some.inj hc
    subst j
    apply h
    unfold assignment
    rw [dif_pos i.isLt,hj]
    rfl
  exact R.unchanged _ he
theorem stage_route (r:Bool)(i:Fin (n+1)):
    R.dist (V.p r i) (V.q r i)≤2+2*item x R.assignment r i:=by
  by_cases h:R.assignment i=r
  · have h1:R.dist (V.p r i) (V.m r i)=x i+1:=R.none_unchanged (.det1 r i) rfl
    have h2:R.dist (V.m r i) (V.q r i)=x i+1:=R.none_unchanged (.det2 r i) rfl
    have ht:=R.triangle (V.p r i) (V.m r i) (V.q r i)
    unfold item
    rw [if_pos h];grind
  · rw [R.short_unchanged r i h]
    unfold item
    rw [if_neg h];grind
theorem prefix_route (r:Bool)(i:Nat)(hi:i<n+1):
  R.dist V.s (V.q r ⟨i,hi⟩)≤Lambda T+6*(i:K)+2+2*pref x R.assignment r (i+1):=by
  induction i with
  | zero =>
    have hl:R.dist V.s (V.p r ⟨0,hi⟩)=Lambda T:=R.none_unchanged (.lead r) rfl
    have hst:=R.stage_route r ⟨0,hi⟩
    have htri:=R.triangle V.s (V.p r ⟨0,hi⟩) (V.q r ⟨0,hi⟩)
    rw [Semiring.natCast_zero]
    have h0:pref x R.assignment r 1=item x R.assignment r 0:=by rw [pref_succ];simp [pref,total];grind
    rw [h0];grind
  | succ i ih =>
    have hip:i<n+1:=by omega
    have hip':i<n:=by omega
    have hp:=ih hip
    have hl:R.dist (V.q r ⟨i,hip⟩) (V.p r ⟨i+1,hi⟩)=4:=R.none_unchanged (.link r ⟨i,hip'⟩) rfl
    have ht:=R.triangle V.s (V.q r ⟨i,hip⟩) (V.p r ⟨i+1,hi⟩)
    have hu:=R.triangle V.s (V.p r ⟨i+1,hi⟩) (V.q r ⟨i+1,hi⟩)
    have hst:=R.stage_route r ⟨i+1,hi⟩
    rw [Semiring.natCast_succ,pref_succ];grind
theorem rail_budget_lower (r:Bool):T≤pref x R.assignment r (n+1):=by
  have hi:n<n+1:=by omega
  have hp:=R.prefix_route r n hi
  have ht:R.dist (V.q r ⟨n,hi⟩) V.t=Lambda T:=R.none_unchanged (.tail r) rfl
  have hw:R.dist V.s V.t=Wterm n T:=R.none_unchanged .terminal rfl
  have htri:=R.triangle V.s (V.q r ⟨n,hi⟩) V.t
  unfold Wterm at hw
  grind
include R in
theorem necessity (htotal:total (n+1) x=2*T):
    ∃a:Nat→Bool,pref x a false (n+1)=T∧pref x a true (n+1)=T:=by
  have h1:=R.rail_budget_lower false
  have h2:=R.rail_budget_lower true
  have hs:=pref_split x R.assignment (n+1)
  exact ⟨R.assignment,by grind,by grind⟩
end Repair
section Geometry
noncomputable def absK (a:K):K:=by classical exact if 0≤a then a else -a
noncomputable def maxK (a b:K):K:=by classical exact if a≤b then b else a
abbrev P3 (K:Type):=K×K×K
noncomputable def D3 (p q:P3 K):K:=maxK (absK (p.1-q.1)) (maxK (absK (p.2.1-q.2.1)) (absK (p.2.2-q.2.2)))
theorem absK_le (a t:K):absK a≤t↔a≤t∧-a≤t:=by unfold absK;split <;> grind
theorem maxK_le (a b t:K):maxK a b≤t↔a≤t∧b≤t:=by unfold maxK;split <;> grind
theorem D3_le (p q:P3 K)(t:K):
    D3 p q≤t ↔ p.1-q.1≤t∧q.1-p.1≤t∧p.2.1-q.2.1≤t∧q.2.1-p.2.1≤t∧p.2.2-q.2.2≤t∧q.2.2-p.2.2≤t:=by
  unfold D3
  simp only [maxK_le,absK_le]
  grind
theorem D3_nonneg (p q:P3 K):0≤D3 p q:=by
  have hh:=(D3_le p q (D3 p q)).mp (by grind)
  grind
theorem D3_self (p:P3 K):D3 p p=0:=by
  have h1: D3 p p≤0:=(D3_le _ _ _).mpr (by grind)
  have h2:=D3_nonneg p p;grind
theorem D3_symm (p q:P3 K):D3 p q=D3 q p:=by
  have h1:=(D3_le p q (D3 p q)).mp (by grind)
  have h2:=(D3_le q p (D3 q p)).mp (by grind)
  have h3: D3 q p≤D3 p q:=(D3_le _ _ _).mpr (by grind)
  have h4: D3 p q≤D3 q p:=(D3_le _ _ _).mpr (by grind)
  grind
theorem D3_triangle (p q r:P3 K):D3 p r≤D3 p q+D3 q r:=by
  have h1:=(D3_le p q (D3 p q)).mp (by grind)
  have h2:=(D3_le q r (D3 q r)).mp (by grind)
  exact (D3_le _ _ _).mpr (by grind)
theorem D3_eq (p q:P3 K)(t:K)
    (hb:p.1-q.1≤t∧q.1-p.1≤t∧p.2.1-q.2.1≤t∧q.2.1-p.2.1≤t∧p.2.2-q.2.2≤t∧q.2.2-p.2.2≤t)
    (he:p.1-q.1=t∨q.1-p.1=t∨p.2.1-q.2.1=t∨q.2.1-p.2.1=t∨p.2.2-q.2.2=t∨q.2.2-p.2.2=t):
    D3 p q=t:=by
  have h1: D3 p q≤t:=(D3_le _ _ _).mpr hb
  have h2:=(D3_le p q (D3 p q)).mp (by grind)
  grind
end Geometry
section Witness
variable (x:Nat→K)(a:Nat→Bool)(T:K)
def p1 (r:Bool)(i:Nat):K:=Lambda T+6*(i:K)+2*pref x a r i
def q1 (r:Bool)(i:Nat):K:=p1 x a T r i+2+2*item x a r i
def sign (r:Bool):K:=if r then -1 else 1
def p2 (T:K)(r:Bool):K:=sign r*Lambda T
def q2 (a:Nat→Bool)(T:K)(r:Bool)(i:Nat):K:=sign r*(if a i=r then T-1 else T+1)
def coordinate {n:Nat}:V n→P3 K
 | .s=>(0,0,0)
 | .t=>(Wterm n T,0,0)
 | .p r i=>(p1 x a T r i,p2 T r,0)
 | .q r i=>(q1 x a T r i,q2 a T r i,0)
 | .m r i=>((p1 x a T r i+q1 x a T r i)/2,(p2 T r+q2 a T r i)/2,x i+1)
def wtNew {n:Nat}:E n→K
 | .short r i=>2+2*item x a r i
 | e=>wt x T e
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem q1_alt (r:Bool)(i:Nat):
    q1 x a T r i=Lambda T+6*(i:K)+2+2*pref x a r (i+1):=by
  unfold q1 p1
  rw [pref_succ];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem p1_zero (r:Bool):p1 x a T r 0=Lambda T:=by
  unfold p1 pref total
  rw [Semiring.natCast_zero];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem q1_last {n:Nat}(r:Bool)(hp:pref x a r (n+1)=T):
    q1 x a T r n=Wterm n T-Lambda T:=by
  rw [q1_alt,hp]
  unfold Wterm;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem p1_next (r:Bool)(i:Nat):p1 x a T r (i+1)=q1 x a T r i+4:=by
  unfold q1 p1
  rw [Semiring.natCast_succ,pref_succ];grind
theorem pref_bounds {n:Nat}(hx:∀k<n+1,1≤x k)
    (hf:pref x a false (n+1)=T)(hr:pref x a true (n+1)=T)(r:Bool)(i:Nat)(hi:i≤n+1):
    0≤pref x a r i∧pref x a r i≤T:=by
  have hn:∀k<n+1,0≤x k:=fun k hk=>by have:=hx k hk;grind
  have h1:=pref_nonneg x a r i (fun k hk=>hn k (by omega))
  have h2:=pref_mono x a r i (n+1) hi hn
  cases r <;> grind
theorem edge_weight_positive {n:Nat}(hx:∀k<n+1,1≤x k)(hT:1≤T)(e:E n):0<wtNew x a T e:=by
  have hn:=cast_nonneg (K:=K) n
  cases e <;> simp [wtNew,wt,Lambda,Wterm] <;> try grind
  rename_i r i
  have hi:=hx i i.isLt
  unfold item
  split <;> grind
theorem new_ge_old {n:Nat}(hx:∀k<n+1,1≤x k)(e:E n):wt x T e≤wtNew x a T e:=by
  cases e <;> simp [wtNew,wt] <;> try grind
  rename_i r i
  have hi:=hx i i.isLt
  unfold item
  split <;> grind
theorem coordinate_edges {n:Nat}(hx:∀k<n+1,1≤x k)(hT:1≤T)
    (hf:pref x a false (n+1)=T)(hr:pref x a true (n+1)=T)(e:E n):
    D3 (coordinate x a T (endpoints e).1) (coordinate x a T (endpoints e).2)=wtNew x a T e:=by
  apply D3_eq
  · cases e with
    | terminal =>
      have hn:=cast_nonneg (K:=K) n
      simp [coordinate,endpoints,wtNew,wt, Wterm,Lambda] <;> grind
    | lead r =>
      rw [show (endpoints (E.lead r:E n)).1=V.s by rfl,show (endpoints (E.lead r:E n)).2=V.p r (fstStage n) by rfl]
      simp [coordinate,wtNew,wt,fstStage,p1_zero,p2,sign,Lambda]
      cases r <;> simp <;> grind
    | tail r =>
      have hpr:pref x a r (n+1)=T:=by cases r <;> assumption
      have hlast:=q1_last x a T r hpr
      have hn:=cast_nonneg (K:=K) n
      simp [coordinate,endpoints,wtNew,wt,lstStage,hlast,q2,sign,Wterm,Lambda]
      cases r <;> simp <;> split <;> grind
    | short r i =>
      have hi:=hx i i.isLt
      simp [coordinate,endpoints,wtNew,q1,p2,q2,sign,Lambda,item]
      cases r <;> simp <;> split <;> grind
    | det1 r i =>
      have hi:=hx i i.isLt
      simp [coordinate,endpoints,wtNew,wt,q1,p2,q2,sign,Lambda,item]
      cases r <;> simp <;> split <;> grind
    | det2 r i =>
      have hi:=hx i i.isLt
      simp [coordinate,endpoints,wtNew,wt,q1,p2,q2,sign,Lambda,item]
      cases r <;> simp <;> split <;> grind
    | rungP i =>
      have hp:=pref_bounds x a T hx hf hr false i (by omega)
      have hq:=pref_bounds x a T hx hf hr true i (by omega)
      simp [coordinate,endpoints,wtNew,wt,p1,p2,sign,Lambda]
      grind
    | rungQ i =>
      have hp:=pref_bounds x a T hx hf hr false (i.val+1) (by omega)
      have hq:=pref_bounds x a T hx hf hr true (i.val+1) (by omega)
      simp [coordinate,endpoints,wtNew,wt,q1_alt,q2,sign,Lambda]
      cases a i <;> simp <;> grind
    | link r i =>
      simp [coordinate,endpoints,wtNew,wt,stage0,stage1,p1_next,p2,q2,sign,Lambda]
      cases r <;> simp <;> split <;> grind
  · cases e with
    | terminal =>
      simp [coordinate,endpoints,wtNew,wt] <;> grind
    | lead r =>
      simp [coordinate,endpoints,wtNew,wt,fstStage,p1_zero] <;> grind
    | tail r =>
      have hpr:pref x a r (n+1)=T:=by cases r <;> assumption
      have hlast:=q1_last x a T r hpr
      simp [coordinate,endpoints,wtNew,wt,lstStage,hlast] <;> grind
    | short r i =>simp [coordinate,endpoints,wtNew,q1] <;> grind
    | det1 r i =>simp [coordinate,endpoints,wtNew,wt] <;> grind
    | det2 r i =>simp [coordinate,endpoints,wtNew,wt] <;> grind
    | rungP i =>simp [coordinate,endpoints,wtNew,wt,p2,sign,Lambda] <;> grind
    | rungQ i =>simp [coordinate,endpoints,wtNew,wt,q2,sign] <;> cases a i <;> simp <;> grind
    | link r i =>simp [coordinate,endpoints,wtNew,wt,stage0,stage1,p1_next] <;> grind
def supportOf (n:Nat)(a:Nat→Bool):List (E n):=List.ofFn (fun i:Fin (n+1)=>E.short (a i) i)
noncomputable def buildRepair {n:Nat}(hx:∀k<n+1,1≤x k)(hT:1≤T)
    (hf:pref x a false (n+1)=T)(hr:pref x a true (n+1)=T):Repair n x T :=
 { dist := fun v w=>D3 (coordinate x a T v) (coordinate x a T w)
   support := supportOf n a
   budget := by simp [supportOf]
   nonneg := fun v w=>D3_nonneg _ _
   self := fun v=>D3_self _
   symm := fun v w=>D3_symm _ _
   triangle := fun v w z=>D3_triangle _ _ _
   edge_pos := by intro e;rw [coordinate_edges x a T hx hT hf hr e];exact edge_weight_positive x a T hx hT e
   unchanged := by
     intro e he
     rw [coordinate_edges x a T hx hT hf hr e]
     cases e <;> simp [wtNew,wt]
     rename_i r i
     have hh:a i≠r:=by
       intro h
       apply he
       unfold supportOf
       exact List.mem_ofFn.mpr ⟨i,by rw [h]⟩
     unfold item;rw [if_neg hh];grind }
theorem build_increase {n:Nat}(hx:∀k<n+1,1≤x k)(hT:1≤T)
    (hf:pref x a false (n+1)=T)(hr:pref x a true (n+1)=T):
    IncreaseOnly (buildRepair x a T hx hT hf hr):=by
  intro e
  change wt x T e≤D3 (coordinate x a T (endpoints e).1) (coordinate x a T (endpoints e).2)
  rw [coordinate_edges x a T hx hT hf hr]
  exact new_ge_old x a T hx e
end Witness
theorem pseudometric_equivalence {n:Nat}(x:Nat→K)(T:K)(hx:∀k<n+1,1≤x k)(hT:1≤T)(htotal:total (n+1) x=2*T):
    (Nonempty (Repair n x T)↔∃a:Nat→Bool,pref x a false (n+1)=T∧pref x a true (n+1)=T) ∧
    ((∃R:Repair n x T,IncreaseOnly R)↔∃a:Nat→Bool,pref x a false (n+1)=T∧pref x a true (n+1)=T):=by
  constructor
  · constructor
    · rintro ⟨R⟩;exact R.necessity htotal
    · rintro ⟨a,hf,hr⟩;exact ⟨buildRepair x a T hx hT hf hr⟩
  · constructor
    · rintro ⟨R,_⟩;exact R.necessity htotal
    · rintro ⟨a,hf,hr⟩;exact ⟨buildRepair x a T hx hT hf hr,build_increase x a T hx hT hf hr⟩

def walkCost {n:Nat}(w:E n→K):{u v:V n}→Walk n u v→K
 | _,_,.nil _=>0
 | _,_,.edge e=>w e
 | _,_,.rev e=>w e
 | _,_,.cat p q=>walkCost w p+walkCost w q
structure WalkRepair (n:Nat)(x:Nat→K)(T:K) where
 w : E n→K
 support : List (E n)
 budget : support.length≤n+1
 positive : ∀e,0<w e
 unchanged : ∀e,e∉support→w e=wt x T e
 consistent : ∀e,∀p:Walk n (endpoints e).1 (endpoints e).2,w e≤walkCost w p
def WalkIncrease {n:Nat}{x:Nat→K}{T:K}(R:WalkRepair n x T):Prop:=∀e,wt x T e≤R.w e
theorem walk_triangle {n:Nat}{x:Nat→K}{T:K}(R:Repair n x T){u v:V n}(p:Walk n u v):
    R.dist u v≤walkCost (fun e=>R.dist (endpoints e).1 (endpoints e).2) p:=by
  induction p with
  | nil u => simp only [walkCost];rw [R.self];grind
  | edge e => simp only [walkCost];grind
  | rev e => simp only [walkCost];rw [R.symm];grind
  | @cat u v w p q hp hq =>
    simp only [walkCost];have h:=R.triangle u v w;grind
def toWalkRepair {n:Nat}{x:Nat→K}{T:K}(R:Repair n x T):WalkRepair n x T:=
  ⟨fun e=>R.dist (endpoints e).1 (endpoints e).2,R.support,R.budget,R.edge_pos,R.unchanged,
    fun _ p=>walk_triangle R p⟩
theorem toWalkIncrease {n:Nat}{x:Nat→K}{T:K}(R:Repair n x T)(h:IncreaseOnly R):WalkIncrease (toWalkRepair R):=h
namespace WalkRepair
variable {n:Nat}{x:Nat→K}{T:K}(R:WalkRepair n x T)
theorem hit_stage (i:Fin (n+1)):∃e∈R.support,charge e=some i:=by
  by_cases h:∃e∈R.support,charge e=some i
  · exact h
  · exfalso
    have h1:E.short false i∉R.support:=fun he=>h ⟨_,he,rfl⟩
    have h2:E.short true i∉R.support:=fun he=>h ⟨_,he,rfl⟩
    have h3:E.rungP i∉R.support:=fun he=>h ⟨_,he,rfl⟩
    have h4:E.rungQ i∉R.support:=fun he=>h ⟨_,he,rfl⟩
    have e1:=R.unchanged _ h1
    have e2:=R.unchanged _ h2
    have e3:=R.unchanged _ h3
    have e4:=R.unchanged _ h4
    let p:Walk n (V.p false i) (V.p true i):=
      Walk.cat (Walk.edge (E.short false i)) (Walk.cat (Walk.edge (E.rungQ i)) (Walk.rev (E.short true i)))
    have hineq:=R.consistent (E.rungP i) p
    dsimp [p,walkCost] at hineq
    simp [wt] at e1 e2 e3 e4
    grind
noncomputable def chosen (i:Fin (n+1)):E n:=Classical.choose (R.hit_stage i)
theorem chosen_mem (i:Fin (n+1)):R.chosen i∈R.support:=(Classical.choose_spec (R.hit_stage i)).1
theorem chosen_charge (i:Fin (n+1)):charge (R.chosen i)=some i:=(Classical.choose_spec (R.hit_stage i)).2
theorem chosen_injective (i j:Fin (n+1))(h:R.chosen i=R.chosen j):i=j:=by
  have hi:=R.chosen_charge i
  have hj:=R.chosen_charge j
  rw [h,hj] at hi
  exact (Option.some.inj hi).symm
theorem support_exact (e:E n):e∈R.support↔∃i:Fin (n+1),R.chosen i=e:=by
  constructor
  · intro he
    by_cases h:∃i:Fin (n+1),R.chosen i=e
    · exact h
    · exfalso
      have hn:(List.ofFn R.chosen).Nodup:=nodup_ofFn R.chosen R.chosen_injective
      have hs:(e::List.ofFn R.chosen).Nodup:=by
        rw [List.nodup_cons];exact ⟨fun he=>h (List.mem_ofFn.mp he),hn⟩
      have hl:∀a∈e::List.ofFn R.chosen,a∈R.support:=by
        intro a ha
        rw [List.mem_cons] at ha
        rcases ha with rfl|ha
        · exact he
        · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha
          exact R.chosen_mem i
      have hlen:=hs.length_le_of_subset hl
      simp only [List.length_cons,List.length_ofFn] at hlen
      have hb:=R.budget
      omega
  · rintro ⟨i,rfl⟩
    exact R.chosen_mem i
theorem none_unchanged (e:E n)(h:charge e=none):R.w e=wt x T e:=by
  apply R.unchanged
  intro he
  obtain ⟨i,hi⟩:=R.support_exact e |>.mp he
  have hh:=R.chosen_charge i
  rw [hi,h] at hh
  contradiction
noncomputable def assignment (k:Nat):Bool:=if h:k<n+1 then selectedRail (R.chosen ⟨k,h⟩) else false
theorem short_unchanged (r:Bool)(i:Fin (n+1))(h:R.assignment i≠r):R.w (.short r i)=2:=by
  have he:E.short r i∉R.support:=by
    intro hs
    obtain ⟨j,hj⟩:=(R.support_exact _).mp hs
    have hc:=R.chosen_charge j
    rw [hj] at hc
    have heq:i=j:=Option.some.inj hc
    subst j
    apply h
    unfold assignment
    rw [dif_pos i.isLt,hj]
    rfl
  exact R.unchanged _ he
noncomputable def stageWalk (r:Bool)(i:Fin (n+1)):Walk n (V.p r i) (V.q r i):=
    if R.assignment i=r then Walk.cat (Walk.edge (E.det1 r i)) (Walk.edge (E.det2 r i)) else Walk.edge (E.short r i)
theorem stageCost (r:Bool)(i:Fin (n+1)):
    walkCost R.w (R.stageWalk r i)=2+2*item x R.assignment r i:=by
  unfold item
  by_cases h:R.assignment i=r
  · have hw:R.stageWalk r i=(Walk.cat (Walk.edge (E.det1 r i)) (Walk.edge (E.det2 r i)):Walk n (V.p r i) (V.q r i)):=by
      unfold stageWalk;exact if_pos h
    have hc:=congrArg (fun p:Walk n (V.p r i) (V.q r i)=>walkCost R.w p) hw
    change walkCost R.w (R.stageWalk r i)=R.w (.det1 r i)+R.w (.det2 r i) at hc
    rw [hc,if_pos h,R.none_unchanged (.det1 r i) rfl,R.none_unchanged (.det2 r i) rfl]
    simp [wt];grind
  · have hw:R.stageWalk r i=(Walk.edge (E.short r i):Walk n (V.p r i) (V.q r i)):=by
      unfold stageWalk;exact if_neg h
    have hc:=congrArg (fun p:Walk n (V.p r i) (V.q r i)=>walkCost R.w p) hw
    change walkCost R.w (R.stageWalk r i)=R.w (.short r i) at hc
    rw [hc,if_neg h,R.short_unchanged r i h];grind
noncomputable def prefixWalk (r:Bool)(i:Nat)(hi:i<n+1):Walk n V.s (V.q r ⟨i,hi⟩):=
 match i with
 | 0=>Walk.cat (Walk.edge (E.lead r)) (R.stageWalk r ⟨0,by omega⟩)
 | k+1=>Walk.cat (prefixWalk r k (by omega))
           (Walk.cat (Walk.edge (E.link r ⟨k,by omega⟩)) (R.stageWalk r ⟨k+1,by omega⟩))
theorem prefixCost (r:Bool)(i:Nat)(hi:i<n+1):
    walkCost R.w (R.prefixWalk r i hi)=Lambda T+6*(i:K)+2+2*pref x R.assignment r (i+1):=by
  induction i with
  | zero =>
    rw [prefixWalk]
    simp only [walkCost]
    change R.w (.lead r)+walkCost R.w (R.stageWalk r ⟨0,hi⟩)=_
    rw [stageCost,R.none_unchanged (.lead r) rfl,Semiring.natCast_zero]
    have h0:pref x R.assignment r 1=item x R.assignment r 0:=by rw [pref_succ];simp [pref,total];grind
    rw [h0];simp [wt];grind
  | succ i ih =>
    rw [prefixWalk]
    simp only [walkCost]
    change walkCost R.w (R.prefixWalk r i (by omega))+(R.w (.link r ⟨i,by omega⟩)+walkCost R.w (R.stageWalk r ⟨i+1,hi⟩))=_
    rw [ih (by omega),stageCost,R.none_unchanged (.link r ⟨i,by omega⟩) rfl,Semiring.natCast_succ,pref_succ x R.assignment r (i+1)]
    simp [wt];grind
noncomputable def railWalk (r:Bool):Walk n V.s V.t :=
   Walk.cat (R.prefixWalk r n (by omega)) (Walk.edge (E.tail r))
theorem railCost (r:Bool):
    walkCost R.w (R.railWalk r)=2*Lambda T+6*(n:K)+2+2*pref x R.assignment r (n+1):=by
  unfold railWalk
  simp only [walkCost]
  rw [prefixCost,R.none_unchanged (.tail r) rfl]
  simp [wt];grind
theorem rail_budget_lower (r:Bool):T≤pref x R.assignment r (n+1):=by
  have hh:R.w (.terminal)≤walkCost R.w (R.railWalk r):=R.consistent .terminal (R.railWalk r)
  rw [railCost,R.none_unchanged .terminal rfl] at hh
  unfold wt Wterm at hh;grind
include R in
theorem necessity (htotal:total (n+1) x=2*T):
    ∃a:Nat→Bool,pref x a false (n+1)=T∧pref x a true (n+1)=T:=by
  have h1:=R.rail_budget_lower false
  have h2:=R.rail_budget_lower true
  have hs:=pref_split x R.assignment (n+1)
  exact ⟨R.assignment,by grind,by grind⟩
end WalkRepair
theorem walk_equivalence {n:Nat}(x:Nat→K)(T:K)(hx:∀k<n+1,1≤x k)(hT:1≤T)(htotal:total (n+1) x=2*T):
    (Nonempty (WalkRepair n x T)↔∃a:Nat→Bool,pref x a false (n+1)=T∧pref x a true (n+1)=T) ∧
    ((∃R:WalkRepair n x T,WalkIncrease R)↔∃a:Nat→Bool,pref x a false (n+1)=T∧pref x a true (n+1)=T):=by
  constructor
  · constructor
    · rintro ⟨R⟩;exact R.necessity htotal
    · rintro ⟨a,hf,hr⟩;exact ⟨toWalkRepair (buildRepair x a T hx hT hf hr)⟩
  · constructor
    · rintro ⟨R,_⟩;exact R.necessity htotal
    · rintro ⟨a,hf,hr⟩;exact ⟨toWalkRepair (buildRepair x a T hx hT hf hr),toWalkIncrease _ (build_increase x a T hx hT hf hr)⟩
end Field
end GilbertRail

#print axioms GilbertRail.edge_simple
#print axioms GilbertRail.WalkRepair.necessity
#print axioms GilbertRail.coordinate_edges
#print axioms GilbertRail.walk_equivalence

