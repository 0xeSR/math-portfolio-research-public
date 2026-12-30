import GilbertTreeCompiler
import GilbertBagElimination
namespace GilbertBagCompiler
open GilbertWidthCompletion GilbertTreeCompiler GilbertBagElimination
variable {V:Type} [DecidableEq V]
inductive State (V:Type) where
 |empty
 |single (x:V)
 |full {u v:V}(t:Tree V u v)
def stateV : State V→V→Prop
 |.empty=>fun _=>False
 |.single x=>GilbertWidthCompletion.One x
 |.full t=>treeV t
def stateE : State V→V→V→Prop
 |.empty|.single _=>fun _ _=>False
 |.full t=>treeE t
def stateOK : State V→Prop
 |.empty|.single _=>True
 |.full t=>treeOK t
def containsV : State V→V→Bool
 |.empty,_=>false
 |.single x,y=>decide (y=x)
 |.full t,x=>hasVertex t x
theorem contains_iff (s:State V)(x:V):containsV s x=true↔stateV s x:=by
 cases s with
 |empty=>simp[containsV,stateV]
 |single y=>simp[containsV,stateV,GilbertWidthCompletion.One]
 |full t=>exact hasVertex_iff t x
def Clique (K:List V)(s:State V):Prop:=
 ∀a b,a∈K→stateV s a→b∈K→stateV s b→a≠b→stateE s a b
def introduce (K:List V)(s:State V)(z:V):Option (State V):=
 if containsV s z then some s else
 match s with
 |.empty=>some (.single z)
 |.single u=>some (.full (.tip u z))
 |.full t=>(expandTree (K.filter (containsV s)) z t).map (fun e=>State.full e.tree)
theorem introduce_correct (K:List V)(hN:K.Nodup)(hSize:K.length≤3)(z:V)(hz:z∈K)
 (s:State V)(hs:stateOK s)(hC:Clique K s):
 ∃r,introduce K s z=some r∧stateOK r∧stateV r=AddV (stateV s) z∧SubE (stateE s) (stateE r)∧Clique K r:=by
 by_cases hOld:containsV s z=true
 · have hv:stateV s z:=(contains_iff s z).mp hOld
   refine ⟨s,by simp[introduce,hOld],hs,?_,fun _ _ h=>h,hC⟩
   funext x;apply propext
   constructor
   · exact Or.inl
   · intro h;rcases h with h|he
     · exact h
     · exact he.symm▸hv
 · have hFresh:¬stateV s z:=fun h=>hOld ((contains_iff s z).mpr h)
   cases s with
   |empty=>
     refine ⟨.single z,by simp[introduce,hOld],trivial,?_,fun _ _ h=>False.elim h,?_⟩
     · funext x;apply propext
       simp[stateV,AddV,GilbertWidthCompletion.Union,GilbertWidthCompletion.One]
     · intro a b ha hva hb hvb hne
       exact False.elim (hne (hva.trans hvb.symm))
   |single u=>
     have hne:u≠z:=fun h=>hFresh h.symm
     refine ⟨.full (.tip u z),by simp[introduce,hOld],hne,rfl,fun _ _ h=>False.elim h,?_⟩
     intro a b ha hva hb hvb hn
     rcases hva with ha|ha <;> rcases hvb with hb|hb
     · exact False.elim (hn (ha.trans hb.symm))
     · exact Or.inl ⟨ha,hb⟩
     · exact Or.inr ⟨ha,hb⟩
     · exact False.elim (hn (ha.trans hb.symm))
   | @full u v t=>
     let N:=K.filter (containsV (.full t))
     have hn:∀a,a∈N→treeV t a:=by
       intro a ha
       have H:=List.mem_filter.mp ha
       exact (contains_iff (.full t) a).mp H.2
     have hsub:∀x,x∈N→x∈K:=fun a ha=>(List.mem_filter.mp ha).1
     have hNN:N.Nodup:=List.Nodup.sublist List.filter_sublist hN
     have hNsub:∀x,x∈N→x∈K.erase z:=by
       intro a ha
       apply (List.mem_erase_of_ne (show a≠z from fun h=>hFresh (h▸hn a ha))).mpr
       exact hsub a ha
     have hLen:=List.Nodup.length_le_of_subset hNN hNsub
     have hLe:N.length≤2:=by rw[List.length_erase_of_mem hz] at hLen;omega
     have hFill:∀a∈N,∀b∈N,a≠b→treeE t a b:=fun a ha b hb hne=>hC a b (hsub a ha) (hn a ha) (hsub b hb) (hn b hb) hne
     obtain ⟨e,he⟩:=expand_complete N z t (find_pair (ok_net t hs) N hn hLe hFill)
     obtain ⟨hEdge,hCover,hOK,hV,hE,hCount⟩:=expand_sound N z t hs hFresh e he
     refine ⟨.full e.tree,?_,hOK,hV,?_,?_⟩
     · unfold introduce
       rw[if_neg hOld]
       change (expandTree N z t).map _=some (State.full e.tree)
       rw[he]
       rfl
     · intro a b hab
       change treeE e.tree a b
       rw[hE]
       exact Or.inl hab
     · intro a b ha haV hb hbV hne
       change treeV e.tree a at haV
       change treeV e.tree b at hbV
       change treeE e.tree a b
       rw[hV] at haV hbV
       rw[hE]
       rcases haV with haV|haV <;> rcases hbV with hbV|hbV
       · exact Or.inl (hC a b ha haV hb hbV hne)
       · have hN:a∈N:=List.mem_filter.mpr ⟨ha,(contains_iff (.full t) a).mpr haV⟩
         rcases hCover a hN with h|h
         · exact Or.inr (Or.inl (Or.inl ⟨h,hbV⟩))
         · exact Or.inr (Or.inr (Or.inl ⟨h,hbV⟩))
       · have hN:b∈N:=List.mem_filter.mpr ⟨hb,(contains_iff (.full t) b).mpr hbV⟩
         rcases hCover b hN with h|h
         · exact Or.inr (Or.inl (Or.inr ⟨haV,h⟩))
         · exact Or.inr (Or.inr (Or.inr ⟨haV,h⟩))
       · exact False.elim (hne (haV.trans hbV.symm))
def process (K:List V):List V→State V→Option (State V)
 |[],s=>some s
 |z::W,s=>do
   let r←introduce K s z
   process K W r
theorem process_correct (K:List V)(hN:K.Nodup)(hSize:K.length≤3)(W:List V)(hSub:∀z,z∈W→z∈K)
 (s:State V)(hs:stateOK s)(hC:Clique K s):
 ∃r,process K W s=some r∧stateOK r∧stateV r=GilbertWidthCompletion.Union (BagSet W) (stateV s)∧SubE (stateE s) (stateE r)∧Clique K r:=by
 induction W generalizing s with
 |nil=>
   refine ⟨s,rfl,hs,?_,fun _ _ h=>h,hC⟩
   funext x;apply propext;simp[GilbertWidthCompletion.Union,BagSet]
 |cons z W ih=>
   obtain ⟨r,hr,hR,hV,hE,hC'⟩:=introduce_correct K hN hSize z (hSub z (by simp)) s hs hC
   obtain ⟨t,ht,hT,hV',hE',hC''⟩:=ih (fun x hx=>hSub x (by simp[hx])) r hR hC'
   refine ⟨t,by simp[process,hr,ht],hT,?_,fun a b h=>hE' a b (hE a b h),hC''⟩
   rw[hV',hV]
   funext x;apply propext
   simp only[GilbertWidthCompletion.Union,BagSet,AddV,GilbertWidthCompletion.One,List.mem_cons]
   grind
def compileBags : List (List V)→Option (State V)
 |[]=>some .empty
 |K::L=>do
   let s←compileBags L
   process K K s
theorem compile_bags_correct {L:List (List V)}(h:Ordered L):
 ∃s,compileBags L=some s∧stateOK s∧stateV s=Vertices L∧SubE (Edges L) (stateE s):=by
 induction h with
 |empty=>
   refine ⟨.empty,rfl,trivial,?_,?_⟩
   · funext x;apply propext;simp[stateV,Vertices]
   · intro a b he;obtain ⟨K,hK,_⟩:=he;contradiction
 | @next L prior K hn hSize parent ih=>
   obtain ⟨s,hs,hOK,hV,hE⟩:=ih
   have hC:Clique K s:=by
     intro a b ha haV hb hbV hne
     rw[hV] at haV hbV
     rcases parent with h|⟨P,hP,hsub⟩
     · exact False.elim (h a ha haV)
     · exact hE a b ⟨P,hP,hsub a ha haV,hsub b hb hbV,hne⟩
   obtain ⟨r,hr,hR,hRV,hRE,hRC⟩:=process_correct K hn hSize K (fun _ h=>h) s hOK hC
   refine ⟨r,by simp[compileBags,hs,hr],hR,?_,?_⟩
   · rw[hRV,hV]
     funext x;apply propext
     constructor
     · intro h;rcases h with h|⟨P,hP,hx⟩
       · exact ⟨K,by simp,h⟩
       · exact ⟨P,List.mem_cons_of_mem _ hP,hx⟩
     · intro h;obtain ⟨P,hP,hx⟩:=h
       rcases List.mem_cons.mp hP with rfl|hP
       · exact Or.inl hx
       · exact Or.inr ⟨P,hP,hx⟩
   · intro a b he
     obtain ⟨P,hP,ha,hb,hne⟩:=he
     rcases List.mem_cons.mp hP with rfl|hP
     · exact hRC a b ha (by rw[hRV];exact Or.inl ha) hb (by rw[hRV];exact Or.inl hb) hne
     · exact hRE a b (hE a b ⟨P,hP,ha,hb,hne⟩)
end GilbertBagCompiler
#print axioms GilbertBagCompiler.compile_bags_correct
