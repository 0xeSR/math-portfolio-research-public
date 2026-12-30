import GilbertWidthCompletion
namespace GilbertTreeCompiler
open GilbertWidthCompletion
variable {V:Type} [DecidableEq V]
inductive Tree (V:Type):V→V→Type where
 |tip (u v:V):Tree V u v
 |par {u v:V}(l r:Tree V u v):Tree V u v
 |ser {u x v:V}(l:Tree V u x)(r:Tree V x v):Tree V u v
def treeV {u v:V}:Tree V u v→V→Prop
 |.tip a b=>Two a b
 |.par l r=>GilbertWidthCompletion.Union (treeV l) (treeV r)
 |.ser l r=>GilbertWidthCompletion.Union (treeV l) (treeV r)
def treeE {u v:V}:Tree V u v→V→V→Prop
 |.tip a b=>Edge a b
 |.par l r=>EUnion (treeE l) (treeE r)
 |.ser l r=>EUnion (treeE l) (treeE r)
def treeN {u v:V}:Tree V u v→Nat
 |.tip _ _=>1
 |.par l r=>treeN l+treeN r
 |.ser l r=>treeN l+treeN r
def treeOK {u v:V}:Tree V u v→Prop
 |.tip a b=>a≠b
 |.par (u:=u) (v:=v) l r=>treeOK l∧treeOK r∧Meet (treeV l) (treeV r) (Two u v)∧DisE (treeE l) (treeE r)
 |.ser (u:=u) (x:=x) (v:=v) l r=>treeOK l∧treeOK r∧Meet (treeV l) (treeV r) (GilbertWidthCompletion.One x)∧u≠v∧DisE (treeE l) (treeE r)
omit [DecidableEq V] in
theorem ok_net {u v:V}(t:Tree V u v)(h:treeOK t):Net (treeV t) (treeE t) u v (treeN t):=by
 induction t with
 |tip a b=>exact Net.tip h
 |par l r ih ir=>exact Net.par (ih h.1) (ir h.2.1) h.2.2.1 h.2.2.2
 |ser l r ih ir=>exact Net.ser (ih h.1) (ir h.2.1) h.2.2.1 h.2.2.2.1 h.2.2.2.2
def hasVertex {u v:V}:Tree V u v→V→Bool
 |.tip a b,x=>decide (x=a∨x=b)
 |.par l r,x=>hasVertex l x||hasVertex r x
 |.ser l r,x=>hasVertex l x||hasVertex r x
theorem hasVertex_iff {u v:V}(t:Tree V u v)(x:V):hasVertex t x=true↔treeV t x:=by
 induction t with
 |tip a b=>simp[hasVertex,treeV,Two]
 |par l r ih ir|ser l r ih ir=>simp[hasVertex,treeV,GilbertWidthCompletion.Union,ih,ir]
def covers (N:List V)(a b:V):Bool:=N.all (fun x=>decide (x=a∨x=b))
theorem covers_iff (N:List V)(a b:V):covers N a b=true↔∀x,x∈N→Two a b x:=by
 unfold covers Two
 simp
structure Expansion (V:Type)(u v:V) where
 a:V
 b:V
 tree:Tree V u v
def expandTree (N:List V)(z:V){u v:V}:Tree V u v→Option (Expansion V u v)
 |.tip a b=>if covers N a b then some ⟨a,b,.par (.tip a b) (.ser (.tip a z) (.tip z b))⟩ else none
 |.par l r=>
   match expandTree N z l with
   |some e=>some ⟨e.a,e.b,.par e.tree r⟩
   |none=>(expandTree N z r).map (fun e=>⟨e.a,e.b,.par l e.tree⟩)
 |.ser l r=>
   match expandTree N z l with
   |some e=>some ⟨e.a,e.b,.ser e.tree r⟩
   |none=>(expandTree N z r).map (fun e=>⟨e.a,e.b,.ser l e.tree⟩)
omit [DecidableEq V] in
theorem sprout_tree (a b z:V)(h:a≠b)(ha:a≠z)(hb:b≠z):
 let t:Tree V a b:=.par (.tip a b) (.ser (.tip a z) (.tip z b))
 treeOK t∧treeV t=AddV (Two a b) z∧treeE t=AddE (Edge a b) a b z∧treeN t=3:=by
 dsimp[treeOK,treeV,treeE,treeN]
 have hm:Meet (Two a z) (Two z b) (GilbertWidthCompletion.One z):=by intro x hx hy;unfold Two GilbertWidthCompletion.One at *;grind
 have hd:DisE (Edge a z) (Edge z b):=by intro x y hx hy;unfold Edge at *;grind
 have hm':Meet (Two a b) (GilbertWidthCompletion.Union (Two a z) (Two z b)) (Two a b):=fun x hx _=>hx
 have hd':DisE (Edge a b) (EUnion (Edge a z) (Edge z b)):=by intro x y hx hy;unfold Edge EUnion at *;grind
 have he:GilbertWidthCompletion.Union (Two a b) (GilbertWidthCompletion.Union (Two a z) (Two z b))=AddV (Two a b) z:=by funext x;apply propext;simp only[GilbertWidthCompletion.Union,Two,GilbertWidthCompletion.One,AddV];grind
 have he':EUnion (Edge a b) (EUnion (Edge a z) (Edge z b))=AddE (Edge a b) a b z:=by rw[edge_swap z b];rfl
 exact ⟨⟨h,⟨ha,Ne.symm hb,hm,h,hd⟩,hm',hd'⟩,he,he',rfl⟩
theorem expand_sound (N:List V)(z:V){u v:V}(t:Tree V u v)(ht:treeOK t)(hz:¬treeV t z)(e:Expansion V u v)
 (he:expandTree N z t=some e):
 treeE t e.a e.b∧(∀x,x∈N→Two e.a e.b x)∧treeOK e.tree∧
 treeV e.tree=AddV (treeV t) z∧treeE e.tree=AddE (treeE t) e.a e.b z∧treeN e.tree=treeN t+2:=by
 induction t with
 |tip a b=>
   rw[expandTree] at he
   split at he
   · rename_i hCover
     have H:=Option.some.inj he
     subst e
     have ha:a≠z:=fun h=>hz (Or.inl h.symm)
     have hb:b≠z:=fun h=>hz (Or.inr h.symm)
     have hS:=sprout_tree a b z ht ha hb
     exact ⟨Or.inl ⟨rfl,rfl⟩,(covers_iff N a b).mp hCover,hS⟩
   · contradiction
 | @par u v l r ih ir=>
   rw[expandTree] at he
   have hzL:¬treeV l z:=fun h=>hz (Or.inl h)
   have hzR:¬treeV r z:=fun h=>hz (Or.inr h)
   cases hl:expandTree N z l with
   |some f=>
     rw[hl] at he
     have H:=Option.some.inj he
     subst e
     obtain ⟨hEdge,hCov,hOK,hV,hE,hn⟩:=ih ht.1 hzL f hl
     have hM:Meet (treeV f.tree) (treeV r) (Two u v):=by rw[hV];exact meet_add_left ht.2.2.1 hzR
     have hD:DisE (treeE f.tree) (treeE r):=by rw[hE];exact fresh_dis (ok_net r ht.2.1) ht.2.2.2 hzR
     refine ⟨Or.inl hEdge,hCov,⟨hOK,ht.2.1,hM,hD⟩,?_,?_,?_⟩
     · change GilbertWidthCompletion.Union (treeV f.tree) (treeV r)=AddV (GilbertWidthCompletion.Union (treeV l) (treeV r)) z;rw[hV,v_union_add_l]
     · change EUnion (treeE f.tree) (treeE r)=AddE (EUnion (treeE l) (treeE r)) f.a f.b z;rw[hE,e_union_add_l]
     · change treeN f.tree+treeN r=treeN l+treeN r+2;omega
   |none=>
     rw[hl] at he
     cases hr:expandTree N z r with
     |none=>simp[hr] at he
     |some f=>
       simp[hr] at he
       subst e
       obtain ⟨hEdge,hCov,hOK,hV,hE,hn⟩:=ir ht.2.1 hzR f hr
       have hM:Meet (treeV l) (treeV f.tree) (Two u v):=by rw[hV];exact meet_add_right ht.2.2.1 hzL
       have hD:DisE (treeE l) (treeE f.tree):=by rw[hE];exact dis_symm (fresh_dis (ok_net l ht.1) (dis_symm ht.2.2.2) hzL)
       refine ⟨Or.inr hEdge,hCov,⟨ht.1,hOK,hM,hD⟩,?_,?_,?_⟩
       · change GilbertWidthCompletion.Union (treeV l) (treeV f.tree)=AddV (GilbertWidthCompletion.Union (treeV l) (treeV r)) z;rw[hV,v_union_add_r]
       · change EUnion (treeE l) (treeE f.tree)=AddE (EUnion (treeE l) (treeE r)) f.a f.b z;rw[hE,e_union_add_r]
       · change treeN l+treeN f.tree=treeN l+treeN r+2;omega
 | @ser u x v l r ih ir=>
   rw[expandTree] at he
   have hzL:¬treeV l z:=fun h=>hz (Or.inl h)
   have hzR:¬treeV r z:=fun h=>hz (Or.inr h)
   cases hl:expandTree N z l with
   |some f=>
     rw[hl] at he
     have H:=Option.some.inj he
     subst e
     obtain ⟨hEdge,hCov,hOK,hV,hE,hn⟩:=ih ht.1 hzL f hl
     have hM:Meet (treeV f.tree) (treeV r) (GilbertWidthCompletion.One x):=by rw[hV];exact meet_add_left ht.2.2.1 hzR
     have hD:DisE (treeE f.tree) (treeE r):=by rw[hE];exact fresh_dis (ok_net r ht.2.1) ht.2.2.2.2 hzR
     refine ⟨Or.inl hEdge,hCov,⟨hOK,ht.2.1,hM,ht.2.2.2.1,hD⟩,?_,?_,?_⟩
     · change GilbertWidthCompletion.Union (treeV f.tree) (treeV r)=AddV (GilbertWidthCompletion.Union (treeV l) (treeV r)) z;rw[hV,v_union_add_l]
     · change EUnion (treeE f.tree) (treeE r)=AddE (EUnion (treeE l) (treeE r)) f.a f.b z;rw[hE,e_union_add_l]
     · change treeN f.tree+treeN r=treeN l+treeN r+2;omega
   |none=>
     rw[hl] at he
     cases hr:expandTree N z r with
     |none=>simp[hr] at he
     |some f=>
       simp[hr] at he
       subst e
       obtain ⟨hEdge,hCov,hOK,hV,hE,hn⟩:=ir ht.2.1 hzR f hr
       have hM:Meet (treeV l) (treeV f.tree) (GilbertWidthCompletion.One x):=by rw[hV];exact meet_add_right ht.2.2.1 hzL
       have hD:DisE (treeE l) (treeE f.tree):=by rw[hE];exact dis_symm (fresh_dis (ok_net l ht.1) (dis_symm ht.2.2.2.2) hzL)
       refine ⟨Or.inr hEdge,hCov,⟨ht.1,hOK,hM,ht.2.2.2.1,hD⟩,?_,?_,?_⟩
       · change GilbertWidthCompletion.Union (treeV l) (treeV f.tree)=AddV (GilbertWidthCompletion.Union (treeV l) (treeV r)) z;rw[hV,v_union_add_r]
       · change EUnion (treeE l) (treeE f.tree)=AddE (EUnion (treeE l) (treeE r)) f.a f.b z;rw[hE,e_union_add_r]
       · change treeN l+treeN f.tree=treeN l+treeN r+2;omega
theorem expand_complete (N:List V)(z:V){u v:V}(t:Tree V u v)
 (h:∃a b,treeE t a b∧∀x,x∈N→Two a b x):
 ∃e,expandTree N z t=some e:=by
 induction t with
 |tip a b=>
   obtain ⟨x,y,hE,hCov⟩:=h
   rcases hE with ⟨hx,hy⟩|⟨hx,hy⟩
   · subst x;subst y;exact ⟨_,by rw[expandTree,if_pos ((covers_iff N a b).mpr hCov)]⟩
   · subst x;subst y
     have hh:∀x,x∈N→Two a b x:=by intro x hx;have H:=hCov x hx;exact H.elim Or.inr Or.inl
     exact ⟨_,by rw[expandTree,if_pos ((covers_iff N a b).mpr hh)]⟩
 |par l r ih ir|ser l r ih ir=>
   obtain ⟨a,b,hE,hCov⟩:=h
   cases hl:expandTree N z l with
   |some e=>exact ⟨_,by rw[expandTree,hl]⟩
   |none=>
     rcases hE with hE|hE
     · obtain ⟨e,he⟩:=ih ⟨a,b,hE,hCov⟩
       rw[hl] at he
       contradiction
     · obtain ⟨e,he⟩:=ir ⟨a,b,hE,hCov⟩
       exact ⟨_,by rw[expandTree,hl,he];rfl⟩
end GilbertTreeCompiler
#print axioms GilbertTreeCompiler.expand_sound
#print axioms GilbertTreeCompiler.expand_complete
