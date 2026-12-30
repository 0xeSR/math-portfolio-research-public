import GilbertRail
namespace GilbertRailPlanar
open GilbertRail Lean.Grind
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
def PX (i:Nat):K:=4*(i:K)+1
def QX (i:Nat):K:=PX (K:=K) i+2
def TX (n:Nat):K:=QX (K:=K) n+1
def RY (r:Bool):K:=if r then 4 else 2
def MY (r:Bool):K:=if r then 5 else 1
def pos {n:Nat}:V n→K×K
 | .s=>(0,0)
 | .t=>(TX n,0)
 | .p r i=>(PX i,RY r)
 | .m r i=>(PX i+1,MY r)
 | .q r i=>(QX i,RY r)
def mix (a b t:K):K:=(1-t)*a+t*b
def segment (p q:K×K)(t:K):K×K:=(mix p.1 q.1 t,mix p.2 q.2 t)
def upperLower (r:Bool)(y:K):Prop:=if r then 4<y∧y<5 else 1<y∧y<2
def region {n:Nat}(e:E n)(p:K×K):Prop:=
 match e with
 | .terminal=>0<p.1∧p.1<TX n∧p.2=0
 | .lead r=>0<p.1∧p.1<1∧p.2=RY r*p.1
 | .tail r=>QX n<p.1∧p.1<TX n∧p.2=RY r*(TX n-p.1)
 | .short r i=>PX i<p.1∧p.1<QX i∧p.2=RY r
 | .det1 r i=>PX i<p.1∧p.1<PX i+1∧upperLower r p.2
 | .det2 r i=>PX i+1<p.1∧p.1<QX i∧upperLower r p.2
 | .rungP i=>p.1=PX i∧2<p.2∧p.2<4
 | .rungQ i=>p.1=QX i∧2<p.2∧p.2<4
 | .link r i=>QX i<p.1∧p.1<PX i+4∧p.2=RY r
def edgeStage {n:Nat}:E n→Option Nat
 | .short _ i=>some i
 | .det1 _ i=>some i
 | .det2 _ i=>some i
 | .rungP i=>some i
 | .rungQ i=>some i
 | .link _ i=>some i
 | _=>none
theorem cast_mono (i j:Nat)(h:i≤j):(i:K)≤(j:K):=by
  induction h with
  | refl=>grind
  | step h ih=>rw [Semiring.natCast_succ];grind
theorem cast_one_step (i j:Nat)(h:i<j):(i:K)+1≤(j:K):=by
  have he:=cast_mono (K:=K) (i+1) j (by omega)
  rw [Semiring.natCast_succ] at he
  exact he
theorem PX_nonneg (i:Nat):(1:K)≤PX i:=by
  have h:=cast_nonneg (K:=K) i;unfold PX;grind
theorem TX_ge_four (n:Nat):(4:K)≤TX n:=by
  have h:=PX_nonneg (K:=K) n;unfold TX QX;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem PX_next (i:Nat):PX (K:=K) (i+1)=PX i+4:=by
  unfold PX;rw [Semiring.natCast_succ];grind
theorem PX_mono (i j:Nat)(h:i≤j):PX (K:=K) i≤PX j:=by
  have he:=cast_mono (K:=K) i j h;unfold PX;grind
theorem PX_step (i j:Nat)(h:i<j):PX (K:=K) i+4≤PX j:=by
  have he:=cast_one_step (K:=K) i j h;unfold PX;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mix_eq (a t:K):mix a a t=a:=by unfold mix;grind
theorem mix_between (a b t:K)(h:a<b)(ht0:0<t)(ht1:t<1):a<mix a b t∧mix a b t<b:=by
  have h1:=OrderedRing.mul_lt_mul_of_pos_left h ht0
  have hp:0<1-t:=by grind
  have h2:=OrderedRing.mul_lt_mul_of_pos_left h hp
  unfold mix;constructor <;> grind
theorem mix_reverse (a b t:K)(h:b<a)(ht0:0<t)(ht1:t<1):b<mix a b t∧mix a b t<a:=by
  have h1:=OrderedRing.mul_lt_mul_of_pos_left h ht0
  have hp:0<1-t:=by grind
  have h2:=OrderedRing.mul_lt_mul_of_pos_left h hp
  unfold mix;constructor <;> grind
theorem interior_region {n:Nat}(e:E n)(t:K)(ht0:0<t)(ht1:t<1):
   region e (segment (pos (endpoints e).1) (pos (endpoints e).2) t):=by
  cases e with
  | terminal =>
    have h:=mix_between (0:K) (TX n) t (by have:=TX_ge_four (K:=K) n;grind) ht0 ht1
    simp [region,segment,pos,endpoints,mix_eq]
    exact h
  | lead r =>
    have h:=mix_between (0:K) 1 t (by grind) ht0 ht1
    have hpx:PX (K:=K) 0=1:=by unfold PX;rw [Semiring.natCast_zero];grind
    simp [region,segment,pos,endpoints,fstStage,hpx]
    constructor
    · exact h.1
    constructor
    · exact h.2
    · unfold mix;grind
  | tail r =>
    have h:=mix_between (QX n:K) (TX n) t (by unfold TX;grind) ht0 ht1
    simp [region,segment,pos,endpoints,lstStage]
    exact ⟨h.1,h.2,by unfold mix TX;grind⟩
  | short r i =>
    have h:=mix_between (PX i:K) (QX i) t (by unfold QX;grind) ht0 ht1
    simp [region,segment,pos,endpoints,mix_eq]
    exact h
  | det1 r i =>
    have h:=mix_between (PX i:K) (PX i+1) t (by grind) ht0 ht1
    simp [region,segment,pos,endpoints]
    refine ⟨h.1,h.2,?_⟩
    cases r
    · exact mix_reverse 2 1 t (by grind) ht0 ht1
    · exact mix_between 4 5 t (by grind) ht0 ht1
  | det2 r i =>
    have h:=mix_between (PX i+1:K) (QX i) t (by unfold QX;grind) ht0 ht1
    simp [region,segment,pos,endpoints]
    refine ⟨h.1,h.2,?_⟩
    cases r
    · exact mix_between 1 2 t (by grind) ht0 ht1
    · exact mix_reverse 5 4 t (by grind) ht0 ht1
  | rungP i =>
    have h:=mix_between (2:K) 4 t (by grind) ht0 ht1
    simp [region,segment,pos,endpoints,mix_eq,RY]
    exact h
  | rungQ i =>
    have h:=mix_between (2:K) 4 t (by grind) ht0 ht1
    simp [region,segment,pos,endpoints,mix_eq,RY]
    exact h
  | link r i =>
    have h:=mix_between (QX i:K) (PX i+4) t (by unfold QX;grind) ht0 ht1
    simp [region,segment,pos,endpoints,stage0,stage1,PX_next,mix_eq]
    exact h
theorem stage_region_bounds {n:Nat}(e:E n)(i:Nat)(p:K×K)(he:edgeStage e=some i)(h:region e p):
    i≤n∧PX i≤p.1∧p.1<PX i+4∧0<p.2:=by
  cases e <;> simp [edgeStage] at he <;> subst i <;> simp [region,QX,RY,upperLower] at h <;> (try split at h) <;> grind
theorem stage_region_global {n:Nat}(e:E n)(i:Nat)(p:K×K)(he:edgeStage e=some i)(h:region e p):
    1≤p.1∧p.1≤QX n∧0<p.2:=by
  obtain ⟨hi,hlo,hhi,hy⟩:=stage_region_bounds e i p he h
  have h1:=PX_nonneg (K:=K) i
  have hn:=PX_mono (K:=K) i n hi
  refine ⟨by grind,?_,hy⟩
  cases e <;> simp [edgeStage] at he <;> subst i <;> simp [region,QX] at h ⊢ <;> try grind
  rename_i r i
  have hs:=PX_step (K:=K) i n i.isLt
  grind
theorem same_stage_disjoint {n:Nat}(e f:E n)(i:Nat)(p:K×K)
    (he:edgeStage e=some i)(hf:edgeStage f=some i)(hne:e≠f)(hp:region e p)(hq:region f p):False:=by
  cases e <;> cases f <;> simp [edgeStage] at he hf <;> simp [region,QX,RY,upperLower,Fin.ext_iff] at hp hq hne <;> grind
theorem special_stage_disjoint {n:Nat}(e f:E n)(i:Nat)(p:K×K)
    (he:edgeStage e=none)(hf:edgeStage f=some i)(hp:region e p)(hq:region f p):False:=by
  have h:=stage_region_global f i p hf hq
  cases e <;> simp [edgeStage] at he <;> simp [region] at hp <;> grind
theorem special_disjoint {n:Nat}(e f:E n)(p:K×K)
    (he:edgeStage e=none)(hf:edgeStage f=none)(hne:e≠f)(hp:region e p)(hq:region f p):False:=by
  have hmin:=PX_nonneg (K:=K) n
  cases e <;> cases f <;> simp [edgeStage] at he hf <;>
    simp [region,RY,TX,QX] at hp hq <;> (try split at hp) <;> (try split at hq) <;> grind
theorem region_disjoint {n:Nat}(e f:E n)(p:K×K)(hne:e≠f)(hp:region e p)(hq:region f p):False:=by
  cases he:edgeStage e with
  | none =>
    cases hf:edgeStage f with
    | none=>exact special_disjoint e f p he hf hne hp hq
    | some j=>exact special_stage_disjoint e f j p he hf hp hq
  | some i =>
    cases hf:edgeStage f with
    | none=>exact special_stage_disjoint f e i p hf he hq hp
    | some j=>
      by_cases hij:i=j
      · subst j;exact same_stage_disjoint e f i p he hf hne hp hq
      · obtain ⟨_,hel,heu,_⟩:=stage_region_bounds e i p he hp
        obtain ⟨_,hfl,hfu,_⟩:=stage_region_bounds f j p hf hq
        by_cases hlt:i<j
        · have h:=PX_step (K:=K) i j hlt;grind
        · have h:=PX_step (K:=K) j i (by omega);grind
theorem open_segments_disjoint {n:Nat}(e f:E n)(hne:e≠f)(t u:K)
    (ht0:0<t)(ht1:t<1)(hu0:0<u)(hu1:u<1):
    segment (pos (endpoints e).1) (pos (endpoints e).2) t≠
    segment (pos (endpoints f).1) (pos (endpoints f).2) u:=by
  intro he
  have h1:=interior_region e t ht0 ht1
  have h2:=interior_region f u hu0 hu1
  rw [he] at h1
  exact region_disjoint e f _ hne h1 h2
def vertexStage {n:Nat}:V n→Option Nat
 | .p _ i=>some i
 | .m _ i=>some i
 | .q _ i=>some i
 | _=>none
theorem vertex_bounds {n:Nat}(v:V n)(i:Nat)(h:vertexStage v=some i):
    i≤n∧PX (K:=K) i≤(pos v).1∧(pos (K:=K) v).1≤QX i∧0<(pos (K:=K) v).2:=by
  cases v <;> simp [vertexStage] at h <;> subst i <;> simp [pos,QX,RY,MY] <;> grind
theorem vertex_global {n:Nat}(v:V n)(i:Nat)(h:vertexStage v=some i):
    (1:K)≤(pos v).1∧(pos (K:=K) v).1≤QX n∧0<(pos (K:=K) v).2:=by
  obtain ⟨hi,hlo,hhi,hy⟩:=vertex_bounds (K:=K) v i h
  have hp:=PX_nonneg (K:=K) i
  have hq:=PX_mono (K:=K) i n hi
  unfold QX at hhi ⊢
  exact ⟨by grind,by grind,hy⟩
theorem region_global_x {n:Nat}(e:E n)(p:K×K)(h:region e p):0<p.1∧p.1<TX n:=by
  cases he:edgeStage e with
  | none =>
    have hmin:=PX_nonneg (K:=K) n
    cases e <;> simp [edgeStage] at he <;> simp [region,TX,QX] at h ⊢ <;> grind
  | some i =>
    have ⟨h1,h2,_⟩:=stage_region_global e i p he h
    unfold TX;grind
theorem same_stage_vertex_not_interior {n:Nat}(v:V n)(e:E n)(i:Nat)
    (hv:vertexStage v=some i)(he:edgeStage e=some i)(h:region e (pos (K:=K) v)):False:=by
  cases v <;> cases e <;> simp [vertexStage,edgeStage] at hv he <;>
    simp [region,pos,QX,RY,MY,upperLower] at h <;> grind
theorem vertex_not_in_region {n:Nat}(v:V n)(e:E n)(h:region e (pos (K:=K) v)):False:=by
  cases hv:vertexStage v with
  | none =>
    have hx:=region_global_x e (pos (K:=K) v) h
    cases v <;> simp [vertexStage] at hv <;> simp [pos] at hx <;> grind
  | some i =>
    cases he:edgeStage e with
    | none =>
      have hglob:=vertex_global (K:=K) v i hv
      cases e <;> simp [edgeStage] at he <;> simp [region] at h <;> grind
    | some j =>
      by_cases hij:i=j
      · subst j;exact same_stage_vertex_not_interior v e i hv he h
      · obtain ⟨_,hvl,hvu,_⟩:=vertex_bounds (K:=K) v i hv
        obtain ⟨_,hel,heu,_⟩:=stage_region_bounds e j (pos (K:=K) v) he h
        by_cases hlt:i<j
        · have hs:=PX_step (K:=K) i j hlt;unfold QX at hvu;grind
        · have hs:=PX_step (K:=K) j i (by omega);grind
theorem pos_injective {n:Nat}(v w:V n)(h:pos (K:=K) v=pos w):v=w:=by
  cases hv:vertexStage v with
  | none =>
    cases hw:vertexStage w with
    | none =>
      have hge:=TX_ge_four (K:=K) n
      cases v <;> cases w <;> simp [vertexStage] at hv hw <;> simp [pos] at h ⊢ <;> grind
    | some j =>
      have hglob:=vertex_global (K:=K) w j hw
      rw [←h] at hglob
      cases v <;> simp [vertexStage] at hv <;> simp [pos] at hglob <;> grind
  | some i =>
    cases hw:vertexStage w with
    | none =>
      have hglob:=vertex_global (K:=K) v i hv
      rw [h] at hglob
      cases w <;> simp [vertexStage] at hw <;> simp [pos] at hglob <;> grind
    | some j =>
      by_cases he:i=j
      · subst j
        cases v <;> cases w <;> simp [vertexStage] at hv hw <;> simp [pos,QX,RY,MY,Fin.ext_iff] at h ⊢ <;> grind
      · obtain ⟨_,hvl,hvu,_⟩:=vertex_bounds (K:=K) v i hv
        obtain ⟨_,hwl,hwu,_⟩:=vertex_bounds (K:=K) w j hw
        rw [h] at hvl hvu
        by_cases hlt:i<j
        · have hs:=PX_step (K:=K) i j hlt;unfold QX at hvu;grind
        · have hs:=PX_step (K:=K) j i (by omega);unfold QX at hwu;grind
theorem segment_injective (p q:K×K)(hp:p≠q)(t u:K)(h:segment p q t=segment p q u):t=u:=by
  by_cases he:t=u
  · exact he
  · have h1:=congrArg Prod.fst h
    have h2:=congrArg Prod.snd h
    unfold segment mix at h1 h2
    have eq1:(t-u)*(q.1-p.1)=0:=by grind
    have eq2:(t-u)*(q.2-p.2)=0:=by grind
    have hn:t-u≠0:=by grind
    have heq1:q.1=p.1:=by grind
    have heq2:q.2=p.2:=by grind
    exact False.elim (hp (Prod.ext heq1.symm heq2.symm))
theorem no_vertex_in_open_edge {n:Nat}(v:V n)(e:E n)(t:K)(ht0:0<t)(ht1:t<1):
    pos (K:=K) v≠segment (pos (endpoints e).1) (pos (endpoints e).2) t:=by
  intro he
  have hr:=interior_region e t ht0 ht1
  rw [←he] at hr
  exact vertex_not_in_region v e hr
theorem straight_line_embedding (n:Nat):
    (∀v w:V n,pos (K:=K) v=pos w→v=w)∧
    (∀e:E n,∀t u:K,segment (pos (endpoints e).1) (pos (endpoints e).2) t=
      segment (pos (endpoints e).1) (pos (endpoints e).2) u→t=u)∧
    (∀v:V n,∀e:E n,∀t:K,0<t→t<1→pos v≠segment (pos (endpoints e).1) (pos (endpoints e).2) t)∧
    (∀e f:E n,e≠f→∀t u:K,0<t→t<1→0<u→u<1→
      segment (pos (endpoints e).1) (pos (endpoints e).2) t≠segment (pos (endpoints f).1) (pos (endpoints f).2) u):=by
  refine ⟨pos_injective,?_,no_vertex_in_open_edge,open_segments_disjoint⟩
  intro e t u h
  have hn:pos (K:=K) (endpoints e).1≠pos (endpoints e).2:=fun he=>endpoints_ne e (pos_injective _ _ he)
  exact segment_injective _ _ hn t u h
end GilbertRailPlanar

#print axioms GilbertRailPlanar.open_segments_disjoint
#print axioms GilbertRailPlanar.pos_injective
#print axioms GilbertRailPlanar.straight_line_embedding

