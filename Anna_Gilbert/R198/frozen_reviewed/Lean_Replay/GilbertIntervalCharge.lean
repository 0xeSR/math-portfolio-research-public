import Std
namespace GilbertIntervalCharge
open Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
abbrev Row (K : Type) := Nat × K

def Between (u t v : K) : Prop := (u≤t ∧ t≤v) ∨ (v≤t ∧ t≤u)
def Joins (f : K→Nat) (a : Nat) (u v : K) : Prop :=
  ∀ t, Between u t v → f t≤a

theorem join_symm {f:K→Nat} {a:Nat} {u v:K} (j:Joins f a u v) :
    Joins f a v u := by
  intro t ht
  apply j t
  unfold Between at *
  grind

theorem join_trans {f:K→Nat} {a:Nat} {u v w:K} (j:Joins f a u v) (k:Joins f a v w) :
    Joins f a u w := by
  intro t ht
  have hh : Between u t v ∨ Between v t w := by unfold Between at *; grind
  rcases hh with h|h
  · exact j t h
  · exact k t h

theorem join_mono {f:K→Nat} {a b:Nat} {u v:K} (j:Joins f a u v) (hab:a≤b) :
    Joins f b u v := by
  intro t ht
  exact Nat.le_trans (j t ht) hab

def Start (f:K→Nat) (M:Nat) (r:Row K) : Prop :=
  r.1<M ∧ 0≤r.2 ∧ f r.2≤r.1 ∧
  ∀ u,0≤u→Joins f r.1 r.2 u→r.2≤u

structure Table (f:K→Nat) (M:Nat) (R:List (Row K)) : Prop where
  nodup : R.Nodup
  valid : ∀ r∈R, Start f M r
  covers : ∀ a, a<M → ∀ t,0≤t→f t≤a→∃ u, (a,u)∈R ∧ Joins f a u t

theorem start_mem {f:K→Nat} {M:Nat} {R:List (Row K)} (T:Table f M R)
    (r:Row K) (hr:Start f M r) : r∈R := by
  obtain ⟨u,hu,j⟩ := T.covers r.1 hr.1 r.2 hr.2.1 hr.2.2.1
  have h := T.valid _ hu
  have h1 := h.2.2.2 _ hr.2.1 j
  have h2 := hr.2.2.2 _ h.2.1 (join_symm j)
  have he : u=r.2 := by grind
  rw [he] at hu
  exact hu

theorem map_nodup_inj {α β:Type} (L:List α) (f:α→β) (hL:L.Nodup)
    (hinj:∀a∈L,∀b∈L,f a=f b→a=b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hL.2 (fun x hx y hy=>hinj x (by simp[hx]) y (by simp[hy]))⟩
    intro hm
    obtain ⟨b,hb,he⟩:=List.mem_map.mp hm
    have heq:=hinj b (by simp[hb]) a (by simp) he
    exact hL.1 (by rwa[←heq])

theorem count_by_charge {α β:Type} (H:List α) (F:List β) (hH:H.Nodup)
    (rel:α→β→Prop) (ex:∀p∈H,∃q∈F,rel p q)
    (uniq:∀p∈H,∀p'∈H,∀q,rel p q→rel p' q→p=p') :
    H.length≤F.length := by
  classical
  let phi := fun p : α => if h:p∈H then some (Classical.choose (ex p h)) else none
  have hmem : ∀ p∈H, phi p∈F.map some := by
    intro p hp
    unfold phi
    rw [dif_pos hp]
    exact List.mem_map.mpr ⟨_,(Classical.choose_spec (ex p hp)).1,rfl⟩
  have hinj : ∀p∈H,∀p'∈H,phi p=phi p'→p=p' := by
    intro p hp q hq eq
    unfold phi at eq
    rw [dif_pos hp,dif_pos hq] at eq
    have e := Option.some.inj eq
    have a := (Classical.choose_spec (ex p hp)).2
    have b := (Classical.choose_spec (ex q hq)).2
    rw [e] at a
    exact uniq p hp q hq _ a b
  have hh := map_nodup_inj H phi hH hinj
  have hc := hh.length_le_of_subset (fun o ho=>by
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp ho
    exact hmem p hp)
  simpa using hc

theorem nat_least (P:Nat→Prop) (he:∃n,P n) :
    ∃n,P n ∧ ∀m,P m→n≤m := by
  obtain ⟨n,hn⟩:=he
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h:∃m,m<n ∧ P m
    · obtain ⟨m,hm,hp⟩:=h
      exact ih m hm hp
    · exact ⟨n,hn,fun m hm=>by
        by_cases hn':n≤m
        · exact hn'
        · exact False.elim (h ⟨m,by omega,hm⟩)⟩

def Tri (x y t:K):Prop:=0≤x∧0≤y∧0≤t∧x≤y+t∧y≤x+t∧t≤x+y

def region (h:K→Nat) (r:Row K) (t:K):Prop := 0≤t∧Joins h r.1 r.2 t

theorem region_self {f:K→Nat} {M:Nat} {p:Row K} (s:Start f M p) : region f p p.2 := by
  refine ⟨s.2.1,?_⟩
  intro t ht
  have he:t=p.2:=by unfold Between at ht;grind
  rw [he]
  exact s.2.2.1

theorem region_transfer {f:K→Nat} {M:Nat} {p q:Row K}
    (_hp:Start f M p) (_hq:Start f M q) (hle:p.1≤q.1)
    {w:K} (hw:region f p w) (hv:region f q w) :
    ∀ t, region f p t → region f q t := by
  intro t ht
  exact ⟨ht.1, join_trans hv.2 (join_mono (join_trans (join_symm hw.2) ht.2) hle)⟩

theorem region_equal {f:K→Nat} {M:Nat} {p q:Row K}
    (hp:Start f M p) (hq:Start f M q) (he:p.1=q.1)
    {w:K} (hw:region f p w) (hv:region f q w) : p=q := by
  have a:=region_transfer hp hq (by omega) hw hv _ (region_self hp)
  have b:=region_transfer hq hp (by omega) hv hw _ (region_self hq)
  exact Prod.ext he (by have h1:=hp.2.2.2 _ hq.2.1 b.2; have h2:=hq.2.2.2 _ hp.2.1 a.2; grind)

structure Ticket (f g h:K→Nat) (p r:Row K) where
  x : K
  y : K
  z : K
  dom : y≤x
  tri : Tri x y z
  mem : region h p z
  ok : f x+g y≤p.1
  budget : r.1=p.1-g y
  join : Joins f r.1 r.2 x
  best : ∀ u v t, region h p t→Tri u v t→f x+g y≤f u+g v

theorem ticket_x_region {f g h:K→Nat} {p r:Row K}
    (T:Ticket f g h p r)
    (rule:∀ x y z, Tri x y z→h z≤f x+g y) :
    region h p T.x := by
  refine ⟨T.tri.1,join_trans T.mem.2 ?_⟩
  intro t ht
  have htri : Tri T.x T.y t := by
    have ho := T.tri
    have hd := T.dom
    unfold Tri Between at *
    grind
  exact Nat.le_trans (rule _ _ _ htri) T.ok

theorem ticket_hit {f g h:K→Nat} {p r:Row K}
    (T:Ticket f g h p r)
    (rule:∀ x y z,Tri x y z→h z≤f x+g y)
    (t:K) (ht:T.x≤t) (j:Joins f r.1 T.x t) : region h p t := by
  have hx := ticket_x_region T rule
  refine ⟨by have hh:=T.tri.1;grind, join_trans hx.2 ?_⟩
  intro u hu
  have ht' : Tri u T.y u := by
    have ho:=T.tri
    have hd:=T.dom
    unfold Tri Between at *
    grind
  have hb:=T.budget
  have h1:=T.ok
  have h2:=j u hu
  exact Nat.le_trans (rule _ _ _ ht') (by omega)

theorem ticket_min_child {f g h:K→Nat} {p r:Row K}
    (T:Ticket f g h p r)
    (rule:∀ x y z,Tri x y z→h z≤f x+g y)
    (u:K) (hu:0≤u) (j:Joins f r.1 T.x u) : f T.x≤f u := by
  classical
  let v:=if T.y≤u then u else T.y
  have hx := ticket_x_region T rule
  have hv0:0≤v:=by
    unfold v
    have hy:=T.tri.2.1
    split <;> grind
  have hv1:Tri u T.y v:=by
    unfold v
    have hy:=T.tri.2.1
    unfold Tri
    split <;> grind
  have hv:region h p v:=by
    refine ⟨hv0,join_trans hx.2 ?_⟩
    intro t ht
    have hbetween : Between T.x t u := by
      have hd:=T.dom
      unfold v at ht
      unfold Between at *
      split at ht <;> grind
    have htri : Tri t T.y t := by
      have hd:=T.dom
      have hy:=T.tri.2.1
      unfold v at ht
      unfold Between Tri at *
      split at ht <;> grind
    have hb:=T.budget
    have h1:=T.ok
    have h2:=j t hbetween
    exact Nat.le_trans (rule _ _ _ htri) (by omega)
  have hm:=T.best u T.y v hv hv1
  omega

def Assigned (f g h:K→Nat) (p r:Row K) : Prop := Nonempty (Ticket f g h p r)

theorem ticket_collision {f g h:K→Nat} {M:Nat} {p q r:Row K}
    (hp:Start h M p) (hq:Start h M q)
    (rule:∀ x y z,Tri x y z→h z≤f x+g y)
    (T:Ticket f g h p r) (U:Ticket f g h q r) : p=q := by
  have j:=join_trans (join_symm T.join) U.join
  have hTx:=T.tri.1
  have hUx:=U.tri.1
  have hf1:=ticket_min_child T rule U.x hUx j
  have hf2:=ticket_min_child U rule T.x hTx (join_symm j)
  have hf:f T.x=f U.x:=by omega
  have overlap:∃ w,region h p w∧region h q w:=by
    by_cases h:T.x≤U.x
    · exact ⟨U.x,ticket_hit T rule _ h j,ticket_x_region U rule⟩
    · exact ⟨T.x,ticket_x_region T rule,ticket_hit U rule _ (by grind) (join_symm j)⟩
  obtain ⟨w,hw,hv⟩:=overlap
  have he:p.1=q.1:=by
    have hb:=T.budget
    have hc:=U.budget
    have ho:=T.ok
    have ho':=U.ok
    by_cases h:p.1≤q.1
    · have hz:=region_transfer hp hq h hw hv T.z T.mem
      have hcost:=U.best T.x T.y T.z hz T.tri
      omega
    · have hz:=region_transfer hq hp (by omega) hv hw U.z U.mem
      have hcost:=T.best U.x U.y U.z hz U.tri
      omega
  exact region_equal hp hq he hw hv

theorem make_charge {f g h:K→Nat} {M:Nat} {F:List (Row K)} {p:Row K}
    (TF:Table f M F) (hp:Start h M p)
    (x y z:K) (hd:y≤x) (tri:Tri x y z) (mem:region h p z)
    (ok:f x+g y≤p.1)
    (best:∀ u v t,region h p t→Tri u v t→f x+g y≤f u+g v) :
    ∃ r∈F, Assigned f g h p r := by
  obtain ⟨u,hu,j⟩:=TF.covers (p.1-g y) (by have hh:=hp.1;omega) x tri.1 (by omega)
  exact ⟨(p.1-g y,u),hu,⟨⟨x,y,z,hd,tri,mem,ok,rfl,j,best⟩⟩⟩

theorem tri_swap {x y z:K} (h:Tri x y z) : Tri y x z := by
  unfold Tri at *
  grind

theorem series_count {f g h:K→Nat} {M:Nat} {F G H:List (Row K)}
    (TF:Table f M F) (TG:Table g M G) (TH:Table h M H)
    (rule:∀ x y z,Tri x y z→h z≤f x+g y)
    (realize:∀ z,0≤z→h z<M→∃x y,Tri x y z∧f x+g y≤h z) :
    H.length≤F.length+G.length := by
  let rel : Row K → Sum (Row K) (Row K) → Prop := fun p r =>
    match r with
    | .inl u=>Assigned f g h p u
    | .inr u=>Assigned g f h p u
  have hCount:=count_by_charge H (F.map Sum.inl ++ G.map Sum.inr) TH.nodup rel
  have hEx:∀p∈H,∃r∈F.map Sum.inl ++ G.map Sum.inr,rel p r:=by
    intro p hp
    have s:=TH.valid p hp
    obtain ⟨u,v,t,hu⟩:=realize p.2 s.2.1 (by have hi:=s.1;have hj:=s.2.2.1;omega)
    let P:=fun n:Nat=>∃x y z,region h p z∧Tri x y z∧f x+g y=n
    obtain ⟨c,⟨x,y,z,m,t',ec⟩,least⟩:=nat_least P ⟨_,u,v,p.2,region_self s,t,rfl⟩
    have best:∀a b c,region h p c→Tri a b c→f x+g y≤f a+g b:=by
      intro a b c hm ht
      rw [ec]
      exact least _ ⟨a,b,c,hm,ht,rfl⟩
    have hbest := best u v p.2 (region_self s) t
    have ok : f x+g y≤p.1 := by have hh:=s.2.2.1;omega
    by_cases hd:y≤x
    · obtain ⟨r,hr,ha⟩:=make_charge TF s x y z hd t' m ok best
      exact ⟨.inl r,List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩),ha⟩
    · have ok':g y+f x≤p.1:=by omega
      have best':∀a b c,region h p c→Tri a b c→g y+f x≤g a+f b:=by
        intro a b c hm ht
        have hh:=best b a c hm (tri_swap ht)
        omega
      obtain ⟨r,hr,ha⟩:=make_charge TG s y x z (by grind) (tri_swap t') m ok' best'
      exact ⟨.inr r,List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩),ha⟩
  have hUnique:∀p∈H,∀q∈H,∀r,rel p r→rel q r→p=q:=by
    intro p hp q hq r a b
    cases r with
    | inl r =>
      exact ticket_collision (TH.valid p hp) (TH.valid q hq) rule (Classical.choice a) (Classical.choice b)
    | inr r =>
      have rev:∀x y z,Tri x y z→h z≤g x+f y:=by
        intro x y z ht
        have hh:=rule y x z (tri_swap ht)
        omega
      exact ticket_collision (TH.valid p hp) (TH.valid q hq) rev (Classical.choice a) (Classical.choice b)
  simpa using hCount hEx hUnique

def leftPred (f:K→Nat) (M:Nat) (x:K) (a:Nat):Prop :=
  a=M ∨ ∃u,0≤u∧u<x∧Joins f a x u

noncomputable def leftCost (f:K→Nat) (M:Nat) (x:K):Nat :=
  Classical.choose (nat_least (leftPred f M x) ⟨M,Or.inl rfl⟩)

theorem left_spec (f:K→Nat) (M:Nat) (x:K) (b:Nat) (hb:b<M):
    leftCost f M x≤b ↔ ∃u,0≤u∧u<x∧Joins f b x u := by
  have h:=Classical.choose_spec (nat_least (leftPred f M x) ⟨M,Or.inl rfl⟩)
  change leftPred f M x (leftCost f M x) ∧
    ∀m,leftPred f M x m→leftCost f M x≤m at h
  constructor
  · intro le
    rcases h.1 with he|⟨u,u0,ux,j⟩
    · omega
    · exact ⟨u,u0,ux,join_mono j le⟩
  · intro h'
    exact h.2 b (Or.inr h')

theorem parallel_count {f g h:K→Nat} {M:Nat} {F G H:List (Row K)}
    (TF:Table f M F) (TG:Table g M G) (TH:Table h M H)
    (rule:∀x,h x=min M (f x+g x)) :
    H.length≤F.length+G.length := by
  let rel : Row K → Sum (Row K) (Row K) → Prop := fun p r =>
    match r with
    | .inl u=>p.2=u.2 ∧ p.1=u.1+g u.2
    | .inr u=>p.2=u.2 ∧ p.1=leftCost f M u.2+u.1
  have hCount:=count_by_charge H (F.map Sum.inl ++ G.map Sum.inr) TH.nodup rel
  have hEx:∀p∈H,∃r∈F.map Sum.inl ++ G.map Sum.inr,rel p r:=by
    rintro ⟨c,x⟩ hp
    have hh:=TH.valid (c,x) hp
    obtain ⟨hc,hx,hs,hl⟩:=hh
    change h x≤c at hs
    rw [rule] at hs
    have sum:f x+g x≤c:=by omega
    let i:=leftCost f M x
    by_cases hi:i≤c-g x
    · have im:i<M:=by omega
      obtain ⟨u,u0,ux,ju⟩:=(left_spec f M x i im).mp (Nat.le_refl _)
      have st:Start g M (c-i,x):=by
        refine ⟨by omega,hx,by change g x≤c-i;omega,?_⟩
        intro v v0 jv
        change x≤v
        by_cases hv:x≤v
        · exact hv
        · have vx:v<x:=by grind
          classical
          let w:=if u≤v then v else u
          have w0:0≤w:=by unfold w;split <;> grind
          have wx:w<x:=by unfold w;split <;> grind
          have jh:Joins h c x w:=by
            intro t ht
            have f1:f t≤i:=by
              apply ju
              unfold Between at *
              unfold w at ht
              split at ht <;> grind
            have g1:g t≤c-i:=by
              apply jv
              unfold Between at *
              unfold w at ht
              split at ht <;> grind
            rw [rule]
            omega
          have bad:=hl w w0 jh
          grind
      exact ⟨.inr (c-i,x),List.mem_append_right _ (List.mem_map.mpr ⟨_,start_mem TG _ st,rfl⟩),
        rfl,by change c=i+(c-i);omega⟩
    · have st:Start f M (c-g x,x):=by
        refine ⟨by omega,hx,by change f x≤c-g x;omega,?_⟩
        intro u u0 j
        change x≤u
        by_cases hu:x≤u
        · exact hu
        · have ux:u<x:=by grind
          exact False.elim (hi ((left_spec f M x _ (by omega)).mpr ⟨u,u0,ux,j⟩))
      exact ⟨.inl (c-g x,x),List.mem_append_left _ (List.mem_map.mpr ⟨_,start_mem TF _ st,rfl⟩),
        rfl,by change c=(c-g x)+g x;omega⟩
  have hUnique:∀p∈H,∀q∈H,∀r,rel p r→rel q r→p=q:=by
    intro p hp q hq r a b
    cases r with
    | inl r =>
      change p.2=r.2 ∧ p.1=r.1+g r.2 at a
      change q.2=r.2 ∧ q.1=r.1+g r.2 at b
      exact Prod.ext (a.2.trans b.2.symm) (a.1.trans b.1.symm)
    | inr r =>
      change p.2=r.2 ∧ p.1=leftCost f M r.2+r.1 at a
      change q.2=r.2 ∧ q.1=leftCost f M r.2+r.1 at b
      exact Prod.ext (a.2.trans b.2.symm) (a.1.trans b.1.symm)
  simpa using hCount hEx hUnique

inductive Built (M:Nat) : Nat→(K→Nat)→List (Row K)→Prop where
  | leaf {f F} (tab:Table f M F)
      (one:∀p∈F,∀q∈F,p.1=q.1→p=q) : Built M 1 f F
  | parallel {s t f g h F G H} (l:Built M s f F) (r:Built M t g G)
      (tab:Table h M H) (rule:∀x,h x=min M (f x+g x)) : Built M (s+t) h H
  | series {s t f g h F G H} (l:Built M s f F) (r:Built M t g G)
      (tab:Table h M H) (rule:∀x y z,Tri x y z→h z≤f x+g y)
      (realize:∀z,0≤z→h z<M→∃x y,Tri x y z∧f x+g y≤h z) :
      Built M (s+t) h H

theorem table_bound {M s:Nat} {f:K→Nat} {F:List (Row K)}
    (b:Built M s f F) : Table f M F ∧ F.length≤s*M := by
  induction b with
  | @leaf f F tab one =>
    refine ⟨tab,?_⟩
    have h := count_by_charge F (List.range M) tab.nodup (fun p a=>p.1=a)
      (fun p hp=>⟨p.1,List.mem_range.mpr (tab.valid p hp).1,rfl⟩)
      (fun p hp q hq a hpa hqa=>one p hp q hq (hpa.trans hqa.symm))
    simpa using h
  | parallel l r tab rule il ir =>
    refine ⟨tab,?_⟩
    have h := parallel_count il.1 ir.1 tab rule
    rw [Nat.add_mul]
    omega
  | series l r tab rule realize il ir =>
    refine ⟨tab,?_⟩
    have h := series_count il.1 ir.1 tab rule realize
    rw [Nat.add_mul]
    omega

#print axioms table_bound
#print axioms parallel_count
#print axioms series_count
end GilbertIntervalCharge

