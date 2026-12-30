import GilbertWidthCompletion
namespace GilbertBagElimination
open GilbertWidthCompletion
variable {V:Type} [DecidableEq V]
def BagSet (K:List V):V→Prop:=fun x=>x∈K
def BagEdges (K:List V):V→V→Prop:=fun x y=>x∈K∧y∈K∧x≠y
def NoEdge : V→V→Prop:=fun _ _=>False
def EmptyV : V→Prop:=fun _=>False
def Small (S:V→Prop)(A:V→V→Prop):Prop:=(∀x y,S x→S y→x=y)∧∀x y,¬A x y
def Possible (S:V→Prop)(A:V→V→Prop):Prop:=Small S A∨∃k,Elim S A k
omit [DecidableEq V] in
theorem weaken {S:V→Prop}{A B:V→V→Prop}{k:Nat}(h:Elim S A k)(hw:SubE B A):Elim S B k:=by
 cases h with
 |base ne sub=>exact .base ne (fun x y h=>sub x y (hw x y h))
 |step p f N s l fill e=>exact .step p f N s l fill (fun x y h=>e x y (hw x y h))
omit [DecidableEq V] in
theorem small_add (S:V→Prop)(A B:V→V→Prop)(z:V)(h:Small S A)(fresh:¬S z)
 (hE:∀x y,B x y→A x y∨∃a,S a∧Edge a z x y):
 Possible (AddV S z) B:=by
 by_cases hS:∃u,S u
 · obtain ⟨u,hu⟩:=hS
   have hne:u≠z:=fun he=>fresh (he▸hu)
   have hEq:AddV S z=Two u z:=by
     funext x;apply propext
     constructor
     · intro hx;rcases hx with hx|hx
       · exact Or.inl (h.1 x u hx hu)
       · exact Or.inr hx
     · intro hx;rcases hx with hx|hx
       · exact Or.inl (hx.symm▸hu)
       · exact Or.inr hx
   rw[hEq]
   refine Or.inr ⟨2,.base hne ?_⟩
   intro x y hxy
   rcases hE x y hxy with hA|⟨a,ha,haz⟩
   · exact False.elim (h.2 x y hA)
   · have he:a=u:=h.1 a u ha hu
     rwa[he] at haz
 · refine Or.inl ⟨?_,?_⟩
   · intro x y hx hy
     have hx':x=z:=by rcases hx with hx|hx;exact False.elim (hS ⟨x,hx⟩);exact hx
     have hy':y=z:=by rcases hy with hy|hy;exact False.elim (hS ⟨y,hy⟩);exact hy
     exact hx'.trans hy'.symm
   · intro x y hxy
     rcases hE x y hxy with hA|⟨a,ha,_⟩
     · exact h.2 x y hA
     · exact hS ⟨a,ha⟩
theorem attach (S:V→Prop)(A:V→V→Prop)(K:List V)(hn:K.Nodup)(hSize:K.length≤3)
 (hP:Possible S A)(hParent:∀x y,x∈K→S x→y∈K→S y→x≠y→A x y):
 Possible (Union (BagSet K) S) (EUnion (BagEdges K) A):=by
 have H:∀l:Nat,∀K:List V,K.length=l→K.Nodup→K.length≤3→
    (∀x y,x∈K→S x→y∈K→S y→x≠y→A x y)→Possible (Union (BagSet K) S) (EUnion (BagEdges K) A):=by
   intro l
   induction l using Nat.strongRecOn with
   |ind l ih=>
     intro K hl hn hSize hParent
     by_cases sub:∀x,x∈K→S x
     · have he:Union (BagSet K) S=S:=by
         funext x;apply propext
         exact ⟨fun h=>h.elim (sub x) id,Or.inr⟩
       have he':EUnion (BagEdges K) A=A:=by
         funext x y;apply propext
         exact ⟨fun h=>h.elim (fun h=>hParent x y h.1 (sub x h.1) h.2.1 (sub y h.2.1) h.2.2) id,Or.inr⟩
       rwa[he,he']
     · have hz:∃z,z∈K∧¬S z:=by
         apply Classical.byContradiction;intro h
         apply sub
         intro x hx
         apply Classical.byContradiction;intro hs
         exact h ⟨x,hx,hs⟩
       obtain ⟨z,hz,hFresh⟩:=hz
       let N:=K.erase z
       have hNL:N.length=K.length-1:=List.length_erase_of_mem hz
       have hNS:N.length≤2:=by omega
       have hNSub:∀x,x∈N→x∈K:=fun _ h=>List.mem_of_mem_erase h
       have hNN:N.Nodup:=List.Nodup.erase _ hn
       have hLen:0<K.length:=List.length_pos_of_mem hz
       have old:=ih N.length (by omega) N rfl hNN (by omega) (fun x y hx hS hy hT hne=>hParent x y (hNSub x hx) hS (hNSub y hy) hT hne)
       let U:=Union (BagSet N) S
       let B:=EUnion (BagEdges N) A
       have hF:¬U z:=by intro h;rcases h with h|h;exact hn.not_mem_erase h;exact hFresh h
       have hv:Union (BagSet K) S=AddV U z:=by
         funext x;apply propext
         constructor
         · intro h
           rcases h with h|h
           · by_cases he:x=z
             · exact Or.inr he
             · exact Or.inl (Or.inl ((List.mem_erase_of_ne he).mpr h))
           · exact Or.inl (Or.inr h)
         · intro h
           rcases h with h|h
           · rcases h with h|h
             · exact Or.inl (hNSub x h)
             · exact Or.inr h
           · exact Or.inl (h.symm▸hz)
       have hEdges:∀x y,EUnion (BagEdges K) A x y→B x y∨∃a∈N,Edge a z x y:=by
         intro x y h
         rcases h with h|h
         · by_cases hx:x=z
           · have hy:y≠z:=fun he=>h.2.2 (hx.trans he.symm)
             exact Or.inr ⟨y,(List.mem_erase_of_ne hy).mpr h.2.1,Or.inr ⟨hx,rfl⟩⟩
           · by_cases hy:y=z
             · exact Or.inr ⟨x,(List.mem_erase_of_ne hx).mpr h.1,Or.inl ⟨rfl,hy⟩⟩
             · exact Or.inl (Or.inl ⟨(List.mem_erase_of_ne hx).mpr h.1,(List.mem_erase_of_ne hy).mpr h.2.1,h.2.2⟩)
         · exact Or.inl (Or.inr h)
       rw[hv]
       rcases old with hs|⟨k,hk⟩
       · exact small_add U B _ z hs hF (fun x y h=>by rcases hEdges x y h with he|⟨a,ha,he⟩;exact Or.inl he;exact Or.inr ⟨a,Or.inl ha,he⟩)
       · exact Or.inr ⟨k+1,.step hk hF N (fun x hx=>Or.inl hx) hNS (fun a ha b hb hne=>Or.inl ⟨ha,hb,hne⟩) hEdges⟩
 exact H K.length K rfl hn hSize hParent
def Vertices (L:List (List V)):V→Prop:=fun x=>∃K∈L,x∈K
def Edges (L:List (List V)):V→V→Prop:=fun x y=>∃K∈L,BagEdges K x y
inductive Ordered : List (List V)→Prop where
 |empty:Ordered []
 |next {L}(prior:Ordered L)(K:List V)(hn:K.Nodup)(hSize:K.length≤3)
   (parent:(∀x,x∈K→¬Vertices L x)∨∃P∈L,∀x,x∈K→Vertices L x→x∈P):
   Ordered (K::L)
theorem eliminate {L:List (List V)}(h:Ordered L):Possible (Vertices L) (Edges L):=by
 induction h with
 |empty=>exact Or.inl ⟨by intro x y hx hy;obtain ⟨K,hK,_⟩:=hx;contradiction,by intro x y he;obtain ⟨K,hK,_⟩:=he;contradiction⟩
 | @next L prior K hn hSize parent ih=>
   have hv:Vertices (K::L)=Union (BagSet K) (Vertices L):=by
     funext x;apply propext
     constructor
     · intro h;obtain ⟨P,hP,hx⟩:=h
       rcases List.mem_cons.mp hP with rfl|hP
       · exact Or.inl hx
       · exact Or.inr ⟨P,hP,hx⟩
     · intro h;rcases h with h|⟨P,hP,hx⟩
       · exact ⟨K,by simp,h⟩
       · exact ⟨P,List.mem_cons_of_mem _ hP,hx⟩
   have he:Edges (K::L)=EUnion (BagEdges K) (Edges L):=by
     funext x y;apply propext
     constructor
     · intro h;obtain ⟨P,hP,hx⟩:=h
       rcases List.mem_cons.mp hP with rfl|hP
       · exact Or.inl hx
       · exact Or.inr ⟨P,hP,hx⟩
     · intro h;rcases h with h|⟨P,hP,hx⟩
       · exact ⟨K,by simp,h⟩
       · exact ⟨P,List.mem_cons_of_mem _ hP,hx⟩
   rw[hv,he]
   apply attach _ _ K hn hSize ih
   intro x y hx hS hy hT hne
   rcases parent with h|⟨P,hP,hsub⟩
   · exact False.elim (h x hx hS)
   · exact ⟨P,hP,hsub x hx hS,hsub y hy hT,hne⟩
theorem graph_eliminate {L:List (List V)}(h:Ordered L)(D:V→V→Prop)(hD:SubE D (Edges L)):
 (∀x y,¬D x y)∨∃k,Elim (Vertices L) D k:=by
 rcases eliminate h with hs|⟨k,hk⟩
 · exact Or.inl (fun x y hd=>hs.2 x y (hD x y hd))
 · exact Or.inr ⟨k,weaken hk hD⟩

omit [DecidableEq V] in
theorem elim_vertex_listing {S:V→Prop}{A:V→V→Prop}{k:Nat}(h:Elim S A k):
 ∃L:List V,L.Nodup∧L.length=k∧∀x,S x↔x∈L:=by
 induction h with
 | @base u v A ne=>
   refine ⟨[u,v],by simp[ne],rfl,?_⟩
   intro x;change (x=u∨x=v)↔x∈[u,v];simp
 | @step S A B k z prior fresh N sub small fill edges ih=>
   obtain ⟨L,hN,hL,hEq⟩:=ih
   have hNZ:z∉L:=fun h=>fresh ((hEq z).mpr h)
   refine ⟨z::L,List.nodup_cons.mpr ⟨hNZ,hN⟩,by simp[hL],?_⟩
   intro x
   change (S x∨x=z)↔x∈z::L
   rw[hEq,List.mem_cons]
   grind
end GilbertBagElimination
#print axioms GilbertBagElimination.eliminate
#print axioms GilbertBagElimination.graph_eliminate
#print axioms GilbertBagElimination.elim_vertex_listing
