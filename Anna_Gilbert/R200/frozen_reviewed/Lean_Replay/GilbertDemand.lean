import GilbertSix
namespace GilbertDemand
open Lean.Grind
structure DAG (N M P:Nat) where
  src : Fin M→Fin N
  dst : Fin M→Fin N
  forward:∀a,(src a).val<(dst a).val
  simple:∀a b,src a=src b→dst a=dst b→a=b
  s:Fin P→Fin N
  t:Fin P→Fin N
  demand_forward:∀i,(s i).val<(t i).val
inductive V (N M P:Nat) where
 | base (v:Fin N)
 | priv (i:Fin P)(j:Fin (M+1))
 deriving DecidableEq
inductive E (M P:Nat) where
 | arc (a:Fin M)
 | heavy (i:Fin P)(j:Fin (M+1))
 | light (i:Fin P)(j:Fin (M+1))
 deriving DecidableEq
variable {N M P:Nat} (G:DAG N M P)
def ends:E M P→V N M P×V N M P
 | .arc a=>(.base (G.src a),.base (G.dst a))
 | .heavy i j=>(.base (G.s i),.priv i j)
 | .light i j=>(.base (G.t i),.priv i j)
def rank:V N M P→Nat
 | .base v=>v.val
 | .priv _ _=>N
def proj:V N M P→Fin N
 | .base v=>v
 | .priv i _=>G.t i
def extra:E M P→Nat
 | .heavy _ _=>1
 | _=>0
def gap (a b:Nat):Nat:=(a-b)+(b-a)
def weight (e:E M P):Nat:=gap (rank (ends G e).1) (rank (ends G e).2)+extra e
theorem ends_forward (e:E M P):rank (ends G e).1<rank (ends G e).2:=by
 cases e with
 | arc a=>exact G.forward a
 | heavy i j=>exact (G.s i).isLt
 | light i j=>exact (G.t i).isLt
theorem ends_ne (e:E M P):(ends G e).1≠(ends G e).2:=by
 intro h;have hh:=ends_forward G e;rw [h] at hh;omega
theorem ends_simple (e f:E M P)(h:ends G e=ends G f∨ends G e=((ends G f).2,(ends G f).1)):e=f:=by
 have he:=ends_forward G e
 have hf:=ends_forward G f
 rcases h with h|h
 · cases e <;> cases f <;> simp [ends] at h ⊢ <;> try grind [DAG.simple,DAG.demand_forward]
 · rw [h] at he;simp at he;omega
theorem weight_pos (e:E M P):0<weight G e:=by unfold weight gap;have h:=ends_forward G e;omega
theorem weight_arc (a:Fin M):weight G (.arc a)=(G.dst a).val-(G.src a).val:=by
 simp [weight,gap,ends,rank,extra];have h:=G.forward a;omega
theorem weight_heavy (i:Fin P)(j:Fin (M+1)):weight G (.heavy i j)=N-(G.s i).val+1:=by
 simp [weight,gap,ends,rank,extra]
theorem weight_light (i:Fin P)(j:Fin (M+1)):weight G (.light i j)=N-(G.t i).val:=by
 simp [weight,gap,ends,rank,extra]
inductive Reach (F:List (Fin M)):Fin N→Fin N→Prop where
 | nil (v):Reach F v v
 | step (a:Fin M)(ha:a∉F):Reach F (G.src a) (G.dst a)
 | cat {u v w}(p:Reach F u v)(q:Reach F v w):Reach F u w
def multicut (F:List (Fin M)):Prop:=∀i:Fin P,¬Reach G F (G.s i) (G.t i)
theorem reach_rank {F:List (Fin M)} {u v:Fin N}(p:Reach G F u v):u.val≤v.val:=by
 induction p with
 | nil=>omega
 | step a h=>have hh:=G.forward a;omega
 | cat p q hp hq=>omega
theorem reach_mono {F F':List (Fin M)} (sub:∀a∈F,a∈F') {u v:Fin N}(p:Reach G F' u v):Reach G F u v:=by
 induction p with
 | nil v=>exact .nil v
 | step a h=>exact .step a (fun ha=>h (sub a ha))
 | cat p q hp hq=>exact .cat hp hq
theorem all_arcs_cut:multicut G (List.ofFn fun a:Fin M=>a):=by
 intro i p
 have h:∀u v,Reach G (List.ofFn fun a:Fin M=>a) u v→u=v:=by
   intro u v p
   induction p with
   | nil=>rfl
   | step a ha=>exact False.elim (ha (List.mem_ofFn.mpr ⟨a,rfl⟩))
   | cat p q hp hq=>exact hp.trans hq
 have hh:=h _ _ p
 have hst:=G.demand_forward i
 rw [hh] at hst;omega
def tight (F:List (Fin M))(u v:V N M P):Prop:=
 rank u≤rank v∧Reach G F (proj G u) (proj G v)∧(rank u=rank v→u=v)
theorem tight_refl (F:List (Fin M))(u:V N M P):tight G F u u:=⟨Nat.le_refl _,.nil _,fun _=>rfl⟩
theorem tight_trans (F:List (Fin M))(u v w:V N M P)(h:tight G F u v)(h':tight G F v w):tight G F u w:=by
 refine ⟨Nat.le_trans h.1 h'.1,.cat h.2.1 h'.2.1,?_⟩
 intro he
 exact (h.2.2 (by have:=h.1;have:=h'.1;omega)).trans (h'.2.2 (by have:=h.1;have:=h'.1;omega))
noncomputable def penalty (F:List (Fin M))(u v:V N M P):Nat:=by classical exact if tight G F u v∨tight G F v u then 0 else 1
noncomputable def D (F:List (Fin M))(u v:V N M P):Nat:=gap (rank u) (rank v)+penalty G F u v
theorem penalty_le (F:List (Fin M))(u v:V N M P):penalty G F u v≤1:=by
 unfold penalty;split <;> omega
theorem penalty_zero (F:List (Fin M))(u v:V N M P):penalty G F u v=0↔tight G F u v∨tight G F v u:=by
 unfold penalty;split <;> simp_all
theorem D_zero (F:List (Fin M))(u:V N M P):D G F u u=0:=by
 simp [D,gap,penalty,tight_refl]
theorem D_pos (F:List (Fin M))(u v:V N M P)(h:u≠v):0<D G F u v:=by
 unfold D gap
 by_cases he:rank u=rank v
 · rw [he]
   have hn:¬(tight G F u v∨tight G F v u):=fun hh=>hh.elim (fun ht=>h (ht.2.2 he)) (fun ht=>h (ht.2.2 he.symm).symm)
   simp [penalty,hn]
 · omega
theorem D_symm (F:List (Fin M))(u v:V N M P):D G F u v=D G F v u:=by
 unfold D gap penalty
 by_cases h:tight G F u v∨tight G F v u
 · have hh:=h.symm;simp [h,hh];omega
 · have hh:¬(tight G F v u∨tight G F u v):=fun he=>h he.symm;simp [h,hh];omega
theorem tight_of_le (F:List (Fin M))(u v:V N M P)(h:rank u≤rank v)(ht:tight G F u v∨tight G F v u):tight G F u v:=by
 rcases ht with ht|ht
 · exact ht
 · have heq:rank u=rank v:=by have h':=ht.1;omega
   have hEq:=ht.2.2 heq.symm
   rw [hEq];exact tight_refl G F _
theorem D_tri (F:List (Fin M))(u v w:V N M P):D G F u w≤D G F u v+D G F v w:=by
 have hle:=penalty_le G F u w
 unfold D
 by_cases h:gap (rank u) (rank w)<gap (rank u) (rank v)+gap (rank v) (rank w)
 · omega
 · have he:gap (rank u) (rank w)=gap (rank u) (rank v)+gap (rank v) (rank w):=by unfold gap at *;omega
   rw [he]
   by_cases hp:penalty G F u v=0
   · by_cases hp':penalty G F v w=0
     · have ht: tight G F u v∨tight G F v u:=(penalty_zero G F u v).mp hp
       have ht':tight G F v w∨tight G F w v:=(penalty_zero G F v w).mp hp'
       have hout:tight G F u w∨tight G F w u:=by
         by_cases huv:rank u≤rank v
         · by_cases hvw:rank v≤rank w
           · have h1:=tight_of_le G F u v huv ht
             have h2:=tight_of_le G F v w hvw ht'
             exact Or.inl (tight_trans G F _ _ _ h1 h2)
           · have heq:rank u=rank v:=by unfold gap at he;omega
             have hEq:u=v:=ht.elim (fun t=>t.2.2 heq) (fun t=>(t.2.2 heq.symm).symm)
             rw [hEq];exact ht'
         · by_cases hvw:rank w≤rank v
           · have h1:tight G F v u:=ht.elim (fun t=>by have:=t.1;omega) id
             have h2:=tight_of_le G F w v hvw ht'.symm
             exact Or.inr (tight_trans G F _ _ _ h2 h1)
           · have heq:rank v=rank w:=by unfold gap at he;omega
             have hEq:v=w:=ht'.elim (fun t=>t.2.2 heq) (fun t=>(t.2.2 heq.symm).symm)
             rw [←hEq];exact ht
       rw [(penalty_zero G F u w).mpr hout,hp,hp'];omega
     · omega
   · omega
theorem D_ge_gap (F:List (Fin M))(u v:V N M P):gap (rank u) (rank v)≤D G F u v:=by unfold D;omega
theorem D_arc (F:List (Fin M))(a:Fin M)(h:a∉F):D G F (ends G (.arc a)).1 (ends G (.arc a)).2=weight G (.arc a):=by
 have hh:tight G F (.base (G.src a)) (.base (G.dst a)):=⟨Nat.le_of_lt (G.forward a),.step a h,fun he=>False.elim (by have h:=G.forward a;change (G.src a).val=(G.dst a).val at he;omega)⟩
 unfold D weight
 change gap (rank (.base (G.src a):V N M P)) (rank (.base (G.dst a):V N M P))+penalty G F (.base (G.src a)) (.base (G.dst a))=_
 rw [(penalty_zero G F _ _).mpr (Or.inl hh)]
 rfl
theorem D_light (F:List (Fin M))(i:Fin P)(j:Fin (M+1)):D G F (ends G (.light i j)).1 (ends G (.light i j)).2=weight G (.light i j):=by
 have ht:tight G F (.base (G.t i)) (.priv i j):=⟨Nat.le_of_lt (G.t i).isLt,.nil _,fun he=>False.elim (by have h:=(G.t i).isLt;change (G.t i).val=N at he;omega)⟩
 unfold D weight
 change gap (rank (.base (G.t i):V N M P)) (rank (.priv i j:V N M P))+penalty G F (.base (G.t i)) (.priv i j)=_
 rw [(penalty_zero G F _ _).mpr (Or.inl ht)]
 rfl
theorem D_heavy (F:List (Fin M))(h:multicut G F)(i:Fin P)(j:Fin (M+1)):D G F (ends G (.heavy i j)).1 (ends G (.heavy i j)).2=weight G (.heavy i j):=by
 have hn:¬(tight G F (.base (G.s i)) (.priv i j)∨tight G F (.priv i j) (.base (G.s i))):=by
   intro ht
   rcases ht with ht|ht
   · exact h i ht.2.1
   · have hbad:=ht.1
     change N≤(G.s i).val at hbad
     have h:=(G.s i).isLt;omega
 unfold D weight
 have hp:penalty G F (.base (G.s i)) (.priv i j)=1:=by unfold penalty;rw [if_neg hn]
 change gap (rank (.base (G.s i):V N M P)) (rank (.priv i j:V N M P))+penalty G F (.base (G.s i)) (.priv i j)=_
 rw [hp];rfl
inductive Walk:V N M P→V N M P→List (E M P)→Prop where
 | nil (u):Walk u u []
 | edge {u v}(e:E M P)(h:ends G e=(u,v)∨ends G e=(v,u)):Walk u v [e]
 | cat {u v w L R}(p:Walk u v L)(q:Walk v w R):Walk u w (L++R)
def costNat (L:List (E M P)):Nat:=(L.map (weight G)).foldr (·+·) 0
theorem costNat_append (L R:List (E M P)):costNat G (L++R)=costNat G L+costNat G R:=by
 induction L with
 | nil=>simp [costNat]
 | cons e L ih=>simp [costNat] at ih ⊢;omega
theorem walk_bound {u v:V N M P}{L:List (E M P)}(p:Walk G u v L):rank u≤rank v+costNat G L∧rank v≤rank u+costNat G L:=by
 induction p with
 | nil v=>simp [costNat]
 | edge e he=>
   have h:=weight_pos G e
   simp [costNat,weight,gap]
   rcases he with he|he <;> rw [he] <;> simp <;> omega
 | cat p q hp hq=>rw [costNat_append];omega
theorem walk_tight_projection {u v:V N M P}{L:List (E M P)}(p:Walk G u v L)
 (h:rank v=rank u+costNat G L):Reach G [] (proj G u) (proj G v):=by
 induction p with
 | nil v=>exact .nil _
 | @edge u v e he=>
   have hf:=ends_forward G e
   have hw:=weight_pos G e
   simp [costNat] at h
   rcases he with he|he
   · have h':(ends G e).1=u∧(ends G e).2=v:=by rw[he];simp
     rw[←h'.1,←h'.2] at h ⊢
     cases e with
     | arc a=>exact .step a (by simp)
     | light i j=>exact .nil _
     | heavy i j=>
       rw [weight_heavy] at h
       change N=(G.s i).val+(N-(G.s i).val+1) at h
       have hh:=(G.s i).isLt
       omega
   · rw [he] at hf;simp at hf;omega
 | @cat u v w L R p q hp hq=>
   rw[costNat_append] at h
   have h1:=walk_bound G p
   have h2:=walk_bound G q
   exact .cat (hp (by omega)) (hq (by omega))
theorem walk_tight_no_heavy {u v:V N M P}{L:List (E M P)}(p:Walk G u v L)
 (h:rank v=rank u+costNat G L):∀f∈L,extra f=0:=by
 induction p with
 | nil v=>simp
 | @edge u v e he=>
   have hf:=ends_forward G e
   have hw:=weight_pos G e
   simp [costNat] at h
   rcases he with he|he
   · have h':(ends G e).1=u∧(ends G e).2=v:=by rw[he];simp
     rw[←h'.1,←h'.2] at h
     have hw':weight G e=gap (rank (ends G e).1) (rank (ends G e).2)+extra e:=rfl
     unfold gap at hw'
     intro f hf'
     have heq:f=e:=by simpa using hf'
     subst f
     omega
   · rw [he] at hf;simp at hf;omega
 | @cat u v w L R p q hp hq=>
   rw[costNat_append] at h
   have h1:=walk_bound G p
   have h2:=walk_bound G q
   intro f hf'
   rcases List.mem_append.mp hf' with hh|hh
   · exact hp (by omega) f hh
   · exact hq (by omega) f hh
theorem broken_deficit (e:E M P)(L:List (E M P))(p:Walk G (ends G e).1 (ends G e).2 L)
 (h:costNat G L<weight G e):
 weight G e=costNat G L+1∧extra e=1∧Reach G [] (proj G (ends G e).1) (proj G (ends G e).2)∧∀f∈L,extra f=0:=by
 have hf:=ends_forward G e
 have hb:=walk_bound G p
 have hw:weight G e=gap (rank (ends G e).1) (rank (ends G e).2)+extra e:=rfl
 have hx:extra e≤1:=by cases e <;> simp [extra]
 unfold gap at hw
 have he:rank (ends G e).2=rank (ends G e).1+costNat G L:=by omega
 refine ⟨by omega,by omega,walk_tight_projection G p he,walk_tight_no_heavy G p he⟩
theorem walk_of_reach {F:List (Fin M)}{u v:Fin N}(p:Reach G F u v):∃L:List (E M P),Walk G (.base u) (.base v) L∧costNat G L=v.val-u.val∧(∀f∈L,∃a:Fin M,f=E.arc a∧a∉F):=by
 induction p with
 | nil u=>exact ⟨[],.nil _,by simp[costNat],by simp⟩
 | step a ha=>refine ⟨[.arc a],.edge _ (Or.inl rfl),?_,?_⟩
              · simp[costNat,weight_arc]
              · intro f hf
                have he:f=E.arc a:=by simpa using hf
                exact ⟨a,he,ha⟩
 | @cat u v w p q hp hq=>
   obtain ⟨L,hL,hLc,hLa⟩:=hp
   obtain ⟨R,hR,hRc,hRa⟩:=hq
   have h1:=reach_rank G p
   have h2:=reach_rank G q
   refine ⟨L++R,.cat hL hR,?_,?_⟩
   · rw [costNat_append,hLc,hRc];omega
   · intro f hf
     rcases List.mem_append.mp hf with h|h
     · exact hLa f h
     · exact hRa f h
theorem broken_of_path (i:Fin P)(j:Fin (M+1))(h:Reach G [] (G.s i) (G.t i)):
 ∃L:List (E M P),Walk G (ends G (.heavy i j)).1 (ends G (.heavy i j)).2 L∧weight G (.heavy i j)=costNat G L+1∧(∀f∈L,extra f=0):=by
 obtain ⟨L,hL,hc,ha⟩:=walk_of_reach G h
 have hw:Walk G (.base (G.t i)) (.priv i j) [.light i j]:=.edge _ (Or.inl rfl)
 have hLt:=(G.t i).isLt
 have hi:=G.demand_forward i
 have hwalk:Walk G (ends G (.heavy i j)).1 (ends G (.heavy i j)).2 (L++[.light i j]):=by
   change Walk G (.base (G.s i)) (.priv i j) _
   exact .cat hL hw
 refine ⟨L++[.light i j],hwalk,?_,?_⟩
 · rw [costNat_append,hc,weight_heavy]
   simp [costNat,weight_light]
   omega
 · intro f hf
   rcases List.mem_append.mp hf with h|h
   · obtain ⟨a,rfl,_⟩:=ha f h
     rfl
   · have hh:f=E.light i j:=by simpa using h
     subst f;rfl
theorem broken_iff_path (i:Fin P)(j:Fin (M+1)):
 (∃L:List (E M P),Walk G (ends G (.heavy i j)).1 (ends G (.heavy i j)).2 L∧costNat G L<weight G (.heavy i j))↔Reach G [] (G.s i) (G.t i):=by
 constructor
 · rintro ⟨L,p,h⟩
   exact (broken_deficit G _ L p h).2.2.1
 · intro h
   obtain ⟨L,p,hL,_⟩:=broken_of_path G i j h
   exact ⟨L,p,by omega⟩
theorem all_deficits_one (e:E M P)(L:List (E M P))(p:Walk G (ends G e).1 (ends G e).2 L):
 costNat G L<weight G e→weight G e-costNat G L=1:=by
 intro h
 have he:=(broken_deficit G e L p h).1
 omega
def basePart (S:List (E M P)):List (Fin M):=S.filterMap (fun e=>match e with | .arc a=>some a | _=>none)
theorem basePart_mem (S:List (E M P))(a:Fin M):a∈basePart S↔E.arc a∈S:=by
  induction S with
  | nil=>simp[basePart]
  | cons e S ih=>cases e <;> simp[basePart] at * <;> grind
theorem basePart_len (S:List (E M P)):(basePart S).length≤S.length:=by
 induction S with
 | nil=>simp[basePart]
 | cons e S ih=>cases e <;> simp [basePart] at * <;> omega
noncomputable def findPaid (S:List (E M P))(i:Fin P)(j:Fin (M+1)):E M P:=if E.heavy i j∈S then .heavy i j else .light i j
theorem findPaid_injective (S:List (E M P))(i:Fin P)(j k:Fin (M+1))(h:findPaid S i j=findPaid S i k):j=k:=by
 unfold findPaid at h
 split at h <;> split at h <;> simp_all
theorem untouched (S:List (E M P))(hs:S.length≤M)(i:Fin P):∃j:Fin (M+1),E.heavy i j∉S∧E.light i j∉S:=by
 classical
 by_cases h:∃j:Fin (M+1),E.heavy i j∉S∧E.light i j∉S
 · exact h
 · exfalso
   have ha:∀j:Fin (M+1),findPaid S i j∈S:=by
     intro j
     unfold findPaid
     by_cases hh:E.heavy i j∈S
     · simp[hh]
     · have ht:E.light i j∈S:=by
         by_cases hl:E.light i j∈S
         · exact hl
         · exact False.elim (h ⟨j,hh,hl⟩)
       simp[hh,ht]
   have hn:(List.ofFn (findPaid S i)).Nodup:=GilbertRail.nodup_ofFn (findPaid S i) (findPaid_injective S i)
   have hlen:=hn.length_le_of_subset (fun a hac=>by obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hac;exact ha j)
   simp at hlen;omega
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K:=Semiring.natCast
structure Repair (k:Nat) where
 d:V N M P→V N M P→K
 support:List (E M P)
 budget:support.length≤k
 zero:∀v,d v v=0
 pos:∀u v,u≠v→0<d u v
 symm:∀u v,d u v=d v u
 triangle:∀u v w,d u w≤d u v+d v w
 unchanged:∀e,e∉support→d (ends G e).1 (ends G e).2=(weight G e:K)
def IncreaseOnly {k:Nat}(R:Repair (K:=K) G k):Prop:=∀e,(weight G e:K)≤R.d (ends G e).1 (ends G e).2
namespace Repair
variable {G}{k:Nat}(R:Repair (K:=K) G k)
theorem reach_bound {u v:Fin N}(p:Reach G (basePart R.support) u v):R.d (.base u) (.base v)≤(v.val-u.val:Nat):=by
 induction p with
 | nil v=>rw [R.zero,Nat.sub_self,Semiring.natCast_zero];grind
 | step a ha=>
   have hh:=R.unchanged (.arc a) (fun he=>ha ((basePart_mem R.support a).mpr he))
   rw [weight_arc] at hh
   change R.d (.base (G.src a)) (.base (G.dst a)) = (↑((G.dst a).val-(G.src a).val):K) at hh
   grind
 | @cat u v w p q hp hq=>
   have h1:=reach_rank G p
   have h2:=reach_rank G q
   have he:w.val-u.val=(v.val-u.val)+(w.val-v.val):=by omega
   rw [he,GilbertSix.cast_add_nat]
   have h:=R.triangle (.base u) (.base v) (.base w)
   grind
theorem project_small (hs:R.support.length≤M):multicut G (basePart R.support):=by
 intro i p
 obtain ⟨j,hh,hl⟩:=untouched R.support hs i
 have hH:=R.unchanged (.heavy i j) hh
 have hL:=R.unchanged (.light i j) hl
 rw [weight_heavy] at hH
 rw [weight_light] at hL
 change R.d (.base (G.s i)) (.priv i j)=↑(N-(G.s i).val+1) at hH
 change R.d (.base (G.t i)) (.priv i j)=↑(N-(G.t i).val) at hL
 have hb:=R.reach_bound p
 have ht:=R.triangle (.base (G.s i)) (.base (G.t i)) (.priv i j)
 have hi:=G.demand_forward i
 have hj:=(G.t i).isLt
 have he:N-(G.s i).val+1=((G.t i).val-(G.s i).val)+(N-(G.t i).val)+1:=by omega
 rw [he,GilbertSix.cast_add_nat,GilbertSix.cast_add_nat,Semiring.natCast_one] at hH
 grind
theorem projection:∃F:List (Fin M),multicut G F∧F.length≤R.support.length:=by
 by_cases hs:R.support.length≤M
 · exact ⟨basePart R.support,R.project_small hs,basePart_len R.support⟩
 · exact ⟨List.ofFn fun a:Fin M=>a,all_arcs_cut G,by simp;omega⟩
end Repair
noncomputable def buildRepair (F:List (Fin M))(k:Nat)(hcut:multicut G F)(hlen:F.length≤k):Repair (K:=K) G k where
 d u v:=(D G F u v:K)
 support:=F.map E.arc
 budget:=by simpa using hlen
 zero v:=by rw [D_zero,Semiring.natCast_zero]
 pos u v h:=GilbertSix.cast_pos_nat _ (D_pos G F u v h)
 symm u v:=by rw [D_symm]
 triangle u v w:=by
   have h:=GilbertSix.cast_mono_nat (K:=K) _ _ (D_tri G F u v w)
   rwa [GilbertSix.cast_add_nat] at h
 unchanged e he:=by
   cases e with
   | arc a=>rw [D_arc G F a (fun ha=>he (List.mem_map.mpr ⟨a,ha,rfl⟩))]
   | heavy i j=>rw [D_heavy G F hcut]
   | light i j=>rw [D_light]
theorem build_inc (F:List (Fin M))(k:Nat)(hcut:multicut G F)(hlen:F.length≤k):IncreaseOnly G (buildRepair (K:=K) G F k hcut hlen):=by
 intro e
 change (weight G e:K)≤(D G F (ends G e).1 (ends G e).2:K)
 apply GilbertSix.cast_mono_nat
 cases e with
 | arc a=>exact D_ge_gap G F _ _
 | light i j=>rw [D_light];exact Nat.le_refl _
 | heavy i j=>rw [D_heavy G F hcut];exact Nat.le_refl _
theorem reduction (k:Nat):(∃F:List (Fin M),multicut G F∧F.length≤k)↔Nonempty (Repair (K:=K) G k):=by
 constructor
 · rintro ⟨F,hF,hlen⟩;exact ⟨buildRepair G F k hF hlen⟩
 · rintro ⟨R⟩
   obtain ⟨F,hF,hlen⟩:=R.projection
   exact ⟨F,hF,Nat.le_trans hlen R.budget⟩
theorem reduction_IOMR (k:Nat):(∃F:List (Fin M),multicut G F∧F.length≤k)↔∃R:Repair (K:=K) G k,IncreaseOnly G R:=by
 constructor
 · rintro ⟨F,hF,hlen⟩;exact ⟨buildRepair G F k hF hlen,build_inc G F k hF hlen⟩
 · rintro ⟨R,_⟩;exact (reduction G k).mpr ⟨R⟩
end Field
#print axioms GilbertDemand.reduction
#print axioms GilbertDemand.reduction_IOMR
#print axioms GilbertDemand.Repair.projection
#print axioms GilbertDemand.broken_iff_path
#print axioms GilbertDemand.all_deficits_one
#print axioms GilbertDemand.ends_simple
end GilbertDemand

