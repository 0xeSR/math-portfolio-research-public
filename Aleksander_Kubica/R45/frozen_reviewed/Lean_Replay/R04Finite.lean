
import ProjectionCSS
namespace R04Finite
open SyncPauli R04CSS
set_option maxHeartbeats 1000000
theorem nodup_map_of_injective {α β:Type}(f:α→β)(l:List α)(h:l.Nodup)
 (hi:∀a b,a∈l→b∈l→f a=f b→a=b):(l.map f).Nodup:=by
 induction l with
 | nil=>simp
 | cons a l ih=>
   obtain ⟨ha,hl⟩:=List.nodup_cons.mp h
   rw[List.map_cons,List.nodup_cons]
   constructor
   · intro hm
     obtain ⟨b,hb,he⟩:=List.mem_map.mp hm
     have hab:=hi b a (List.mem_cons.mpr (Or.inr hb)) (by simp) he
     rw[hab] at hb
     exact ha hb
   · exact ih hl (fun x y hx hy he=>hi x y (List.mem_cons.mpr (Or.inr hx)) (List.mem_cons.mpr (Or.inr hy)) he)
theorem nodup_flatMap_of_disjoint {α β:Type}(l:List α)(f:α→List β)(h:l.Nodup)
 (hrow:∀a,a∈l→(f a).Nodup)
 (hdisj:∀a b,a∈l→b∈l→a≠b→∀x,x∈f a→x∉f b):
 (l.flatMap f).Nodup:=by
 induction l with
 | nil=>simp
 | cons a l ih=>
   obtain ⟨ha,hl⟩:=List.nodup_cons.mp h
   rw[List.flatMap_cons,List.nodup_append]
   refine ⟨hrow a (by simp),ih hl (fun b hb=>hrow b (List.mem_cons.mpr (Or.inr hb))) (fun b c hb hc hbc x hx=>hdisj b c (List.mem_cons.mpr (Or.inr hb)) (List.mem_cons.mpr (Or.inr hc)) hbc x hx),?_⟩
   intro x hx y hy hxy
   subst y
   obtain ⟨b,hb,hxb⟩:=List.mem_flatMap.mp hy
   have hab:a≠b:=by intro he;rw[←he] at hb;exact ha hb
   exact hdisj a b (by simp) (List.mem_cons.mpr (Or.inr hb)) hab x hx hxb
def cross {α β:Type}(l:List α)(m:List β):List (α×β):=l.flatMap fun a=>m.map fun b=>(a,b)
theorem cross_mem {α β:Type}(l:List α)(m:List β)(p:α×β):p∈cross l m ↔ p.1∈l∧p.2∈m:=by
 obtain ⟨a,b⟩:=p
 simp only [cross,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
 constructor
 · rintro ⟨a',ha',b',hb',he1,he2⟩
   subst a';subst b';exact ⟨ha',hb'⟩
 · rintro ⟨ha,hb⟩
   exact ⟨a,ha,b,hb,rfl,rfl⟩
theorem cross_nodup {α β:Type}(l:List α)(m:List β)(hl:l.Nodup)(hm:m.Nodup):(cross l m).Nodup:=by
 unfold cross
 apply nodup_flatMap_of_disjoint l _ hl
 · intro a _
   apply nodup_map_of_injective _ _ hm
   intro b c _ _ h;exact (Prod.mk.inj h).2
 · intro a b _ _ hab p hp hp'
   obtain ⟨c,_,hc⟩:=List.mem_map.mp hp
   obtain ⟨d,_,hd⟩:=List.mem_map.mp hp'
   have he:(a,c)=(b,d):=hc.trans hd.symm
   exact hab (Prod.mk.inj he).1
theorem cross_length {α β:Type}(l:List α)(m:List β):(cross l m).length=l.length*m.length:=by
 induction l with
 | nil=>simp[cross]
 | cons a l ih =>
   unfold cross at ih ⊢
   rw[List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul]
   omega
theorem enum_length_eq {α:Type}(l m:List α)(hl:l.Nodup)(hm:m.Nodup)(h:∀a,a∈l↔a∈m):l.length=m.length:=by
 have h1:=List.Nodup.length_le_of_subset hl (fun _ ha=>(h _).mp ha)
 have h2:=List.Nodup.length_le_of_subset hm (fun _ ha=>(h _).mpr ha)
 omega
theorem enum_bijection_length {α β:Type}(l:List α)(m:List β)(hl:l.Nodup)(hm:m.Nodup)
 (f:α→β)(hInject:∀a b,a∈l→b∈l→f a=f b→a=b)
 (hSurj:∀b,b∈m↔∃a,a∈l∧f a=b):l.length=m.length:=by
 have hN:=nodup_map_of_injective f l hl hInject
 have h:=enum_length_eq (l.map f) m hN hm (fun b=>List.mem_map.trans (hSurj b).symm)
 rw[List.length_map] at h
 exact h
def consVec {n:Nat}(b:Bool)(v:Vec n):Vec (n+1):=Fin.cases b v
theorem consVec_head {n:Nat}(b:Bool)(v:Vec n):consVec b v 0=b:=rfl
theorem consVec_tail {n:Nat}(b:Bool)(v:Vec n)(i:Fin n):consVec b v i.succ=v i:=rfl
theorem consVec_injective {n:Nat}(b c:Bool)(u v:Vec n)(h:consVec b u=consVec c v):b=c∧u=v:=by
 constructor
 · exact congrArg (fun z=>z 0) h
 · funext i;exact congrArg (fun z=>z i.succ) h
theorem consVec_reconstruct {n:Nat}(v:Vec (n+1)):consVec (v 0) (fun i=>v i.succ)=v:=by
 funext i
 refine Fin.cases ?_ ?_ i
 · rfl
 · intro j;rfl
def allVec : (n:Nat)→List (Vec n)
 | 0=>[fun i=>Fin.elim0 i]
 | n+1=>(allVec n).map (consVec false)++(allVec n).map (consVec true)
theorem allVec_mem {n:Nat}(u:Vec n):u∈allVec n:=by
 induction n with
 | zero =>
   have he:u=(fun i=>Fin.elim0 i):=by funext i;exact Fin.elim0 i
   rw[he];simp[allVec]
 | succ n ih =>
   rw[allVec,List.mem_append]
   cases h:u 0
   · left;apply List.mem_map.mpr
     refine ⟨fun i=>u i.succ,ih _,?_⟩
     rw[←h];exact consVec_reconstruct u
   · right;apply List.mem_map.mpr
     refine ⟨fun i=>u i.succ,ih _,?_⟩
     rw[←h];exact consVec_reconstruct u
theorem allVec_nodup (n:Nat):(allVec n).Nodup:=by
 induction n with
 | zero=>simp[allVec]
 | succ n ih=>
   rw[allVec,List.nodup_append]
   refine ⟨?_,?_,?_⟩
   · apply nodup_map_of_injective _ _ ih
     intro u v _ _ he;exact (consVec_injective false false u v he).2
   · apply nodup_map_of_injective _ _ ih
     intro u v _ _ he;exact (consVec_injective true true u v he).2
   · intro u hu v hv he
     obtain ⟨x,_,hx⟩:=List.mem_map.mp hu
     obtain ⟨y,_,hy⟩:=List.mem_map.mp hv
     have h':consVec false x=consVec true y:=hx.trans (he.trans hy.symm)
     exact Bool.noConfusion ((consVec_injective false true x y h').1)
theorem allVec_length (n:Nat):(allVec n).length=2^n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[allVec,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ];omega
def allLabel (n:Nat):List (Label n):=cross (allVec n) (allVec n)
theorem allLabel_mem {n:Nat}(u:Label n):u∈allLabel n:=(cross_mem _ _ _).mpr ⟨allVec_mem u.1,allVec_mem u.2⟩
theorem allLabel_nodup (n:Nat):(allLabel n).Nodup:=cross_nodup _ _ (allVec_nodup n) (allVec_nodup n)
theorem allLabel_length (n:Nat):(allLabel n).length=2^(2*n):=by
 unfold allLabel
 rw[cross_length,allVec_length,←Nat.pow_add]
 have he:n+n=2*n:=by omega
 rw[he]
noncomputable def elems {n:Nat}(P:Label n→Prop):List (Label n):=
 open Classical in (allLabel n).filter (fun u=>decide (P u))
noncomputable def card {n:Nat}(P:Label n→Prop):Nat:=(elems P).length
theorem mem_elems {n:Nat}(P:Label n→Prop)(u:Label n):u∈elems P↔P u:=by
 classical
 unfold elems
 simp only [List.mem_filter,decide_eq_true_eq]
 exact ⟨fun h=>h.2,fun h=>⟨allLabel_mem u,h⟩⟩
theorem elems_nodup {n:Nat}(P:Label n→Prop):(elems P).Nodup:=by
 classical
 unfold elems
 exact List.Pairwise.filter _ (allLabel_nodup n)
theorem card_eq {n:Nat}(P Q:Label n→Prop)(h:∀x,P x↔Q x):card P=card Q:=by
 unfold card
 apply enum_length_eq _ _ (elems_nodup P) (elems_nodup Q)
 intro x;rw[mem_elems,mem_elems,h]
theorem card_mono {n:Nat}(P Q:Label n→Prop)(h:∀x,P x→Q x):card P≤card Q:=by
 exact List.Nodup.length_le_of_subset (elems_nodup P) (fun x hx=>(mem_elems Q x).mpr (h x ((mem_elems P x).mp hx)))
theorem card_positive {n:Nat}(P:Label n→Prop)(u:Label n)(hu:P u):0<card P:=by
 have h:([u]:List (Label n)).length≤(elems P).length:=List.Nodup.length_le_of_subset (by simp)
   (fun x hx=>by
     have he:x=u:=by simpa using hx
     subst x
     exact (mem_elems P u).mpr hu)
 unfold card
 simp only [List.length_cons,List.length_nil,Nat.zero_add] at h
 omega
theorem card_singleton {n:Nat}(u:Label n):card (fun x=>x=u)=1:=by
 unfold card
 have h:=enum_length_eq (elems (fun x=>x=u)) [u] (elems_nodup _) (by simp) (fun x=>by rw[mem_elems];simp)
 exact h
theorem card_bijection {n m:Nat}(P:Label n→Prop)(Q:Label m→Prop)(f:Label n→Label m)
 (hInject:∀a b,P a→P b→f a=f b→a=b)
 (hSurj:∀b,Q b↔∃a,P a∧f a=b):card P=card Q:=by
 unfold card
 apply enum_bijection_length _ _ (elems_nodup P) (elems_nodup Q) f
 · intro a b ha hb he;exact hInject a b ((mem_elems P a).mp ha) ((mem_elems P b).mp hb) he
 · intro b;rw[mem_elems,hSurj];constructor <;> rintro ⟨a,ha,he⟩
   · exact ⟨a,(mem_elems P a).mpr ha,he⟩
   · exact ⟨a,(mem_elems P a).mp ha,he⟩
theorem product_to_label_card {n m k:Nat}(P:Label n→Prop)(Q:Label m→Prop)(R:Label k→Prop)
 (f:Label n×Label m→Label k)
 (hInject:∀a b,P a.1→Q a.2→P b.1→Q b.2→f a=f b→a=b)
 (hSurj:∀c,R c↔∃a b,P a∧Q b∧f (a,b)=c):card P*card Q=card R:=by
 unfold card
 rw[←cross_length]
 apply enum_bijection_length _ _ (cross_nodup _ _ (elems_nodup P) (elems_nodup Q)) (elems_nodup R) f
 · intro a b ha hb he
   exact hInject a b ((mem_elems P _).mp ((cross_mem _ _ a).mp ha).1) ((mem_elems Q _).mp ((cross_mem _ _ a).mp ha).2)
     ((mem_elems P _).mp ((cross_mem _ _ b).mp hb).1) ((mem_elems Q _).mp ((cross_mem _ _ b).mp hb).2) he
 · intro c;rw[mem_elems,hSurj]
   constructor
   · rintro ⟨a,b,ha,hb,he⟩
     exact ⟨(a,b),(cross_mem _ _ _).mpr ⟨(mem_elems P _).mpr ha,(mem_elems Q _).mpr hb⟩,he⟩
   · rintro ⟨⟨a,b⟩,hm,he⟩
     obtain ⟨ha,hb⟩:=(cross_mem _ _ _).mp hm
     exact ⟨a,b,(mem_elems P _).mp ha,(mem_elems Q _).mp hb,he⟩
#print axioms product_to_label_card
end R04Finite

