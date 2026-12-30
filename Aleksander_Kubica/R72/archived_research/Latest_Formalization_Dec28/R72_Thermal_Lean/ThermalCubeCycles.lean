import ThermalCoefficient
import ThermalCycle
namespace ThermalCubeCycles
open ThermalCircuit ThermalCoefficient ThermalCycle
set_option autoImplicit false
theorem map_nodup_inj {X Y:Type}(f:X→Y)(hf:Function.Injective f)(xs:List X)(hn:xs.Nodup):
 (xs.map f).Nodup:=List.Pairwise.map f (fun _a _b h he=>h (hf he)) hn
theorem flat_nodup {X Y:Type}(xs:List X)(f:X→List Y)(hn:xs.Nodup)
 (hf:∀x,x∈xs→(f x).Nodup)
 (hd:∀x y,x∈xs→y∈xs→x≠y→∀z,z∈f x→z∉f y):
 (xs.flatMap f).Nodup:=by
 induction xs with
 |nil=>simp
 |cons x r ih=>
   rw[List.flatMap_cons,List.nodup_append]
   have h:=List.nodup_cons.mp hn
   refine ⟨hf x List.mem_cons_self,ih h.2 (fun y hy=>hf y (List.mem_cons_of_mem x hy))
       (fun a b ha hb he=>hd a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb) he),?_⟩
   intro a ha b hb he
   subst b
   obtain ⟨y,hy,hyb⟩:=List.mem_flatMap.mp hb
   exact (hd x y List.mem_cons_self (List.mem_cons_of_mem x hy) (fun hxy=>h.1 (hxy ▸ hy)) a ha) hyb
theorem words_nodup (n k:Nat):(words n k).Nodup:=by
 induction k with
 |zero=>simp[words]
 |succ k ih=>
   unfold words
   apply flat_nodup _ _ (List.nodup_finRange n)
   · intro x _
     exact map_nodup_inj (fun w=>x::w) (fun _ _ h=>(List.cons.inj h).2) _ ih
   · intro x y _ _ h z hz hzy
     obtain ⟨w,_,he⟩:=List.mem_map.mp hz
     obtain ⟨r,_,hf⟩:=List.mem_map.mp hzy
     have hh: x::w=y::r:=he.trans hf.symm
     exact h (List.cons.inj hh).1
theorem perms_nodup (n:Nat):(perms n).Nodup:=by unfold perms;exact List.Nodup.sublist List.filter_sublist (words_nodup n n)
def bcons {n:Nat}(b:Bool)(x:Fin n→Bool):Fin (n+1)→Bool:=Fin.cases b x
def cube : (n:Nat)→List (Fin n→Bool)
 |0=>[fun i=>Fin.elim0 i]
 |n+1=>(cube n).map (bcons false)++(cube n).map (bcons true)
theorem cube_mem (n:Nat)(x:Fin n→Bool):x∈cube n:=by
 induction n with
 |zero=>have hh:x=(fun i=>Fin.elim0 i):=by funext i;exact Fin.elim0 i
        rw[hh];exact List.mem_cons_self
 |succ n ih=>
   let tail:=fun i:Fin n=>x i.succ
   have ht:tail∈cube n:=ih tail
   have he:bcons (x 0) tail=x:=by
     funext i
     refine Fin.cases ?_ (fun j=>?_) i
     · rfl
     · rfl
   unfold cube
   rw[List.mem_append]
   cases h:x 0
   · left;apply List.mem_map.mpr;exact ⟨tail,ht,by rw[←h];exact he⟩
   · right;apply List.mem_map.mpr;exact ⟨tail,ht,by rw[←h];exact he⟩
theorem bcons_inj {n:Nat}(b:Bool):Function.Injective (bcons (n:=n) b):=by
 intro x y h
 funext i
 exact congrFun h i.succ
theorem cube_nodup (n:Nat):(cube n).Nodup:=by
 induction n with
 |zero=>simp[cube]
 |succ n ih=>
   unfold cube
   rw[List.nodup_append]
   refine ⟨map_nodup_inj _ (bcons_inj false) _ ih,map_nodup_inj _ (bcons_inj true) _ ih,?_⟩
   intro a ha b hb he
   obtain ⟨x,_,hx⟩:=List.mem_map.mp ha
   obtain ⟨y,_,hy⟩:=List.mem_map.mp hb
   have h:bcons false x=bcons true y:=hx.trans (he.trans hy.symm)
   have hh:=congrFun h 0
   contradiction
def pairs {V A:Type}(xs:List V)(ws:List (List A)):List (V×List A):=
 xs.flatMap (fun x=>ws.map (fun w=>(x,w)))
theorem mem_pairs {V A:Type}(xs:List V)(ws:List (List A))(p:V×List A):
 p∈pairs xs ws↔p.1∈xs∧p.2∈ws:=by
 unfold pairs
 rw[List.mem_flatMap]
 constructor
 · rintro ⟨x,hx,hw⟩
   obtain ⟨w,hw,he⟩:=List.mem_map.mp hw
   rw[←he]
   exact ⟨hx,hw⟩
 · intro hp
   exact ⟨p.1,hp.1,List.mem_map.mpr ⟨p.2,hp.2,by cases p;rfl⟩⟩
theorem pairs_nodup {V A:Type}(xs:List V)(ws:List (List A))(hx:xs.Nodup)(hw:ws.Nodup):
 (pairs xs ws).Nodup:=by
 unfold pairs
 apply flat_nodup _ _ hx
 · intro x _
   exact map_nodup_inj _ (fun a b h=>congrArg Prod.snd h) _ hw
 · intro x y _ _ he p hp hq
   obtain ⟨a,_,ha⟩:=List.mem_map.mp hp
   obtain ⟨b,_,hb⟩:=List.mem_map.mp hq
   have h:(x,a)=(y,b):=ha.trans hb.symm
   exact he (congrArg Prod.fst h)
theorem rotation_inj {V A:Type}(move:A→V→V)(hm:∀j s,move j (move j s)=s):
 Function.Injective (rot move):=by
 intro p q he
 obtain ⟨x,w⟩:=p
 obtain ⟨y,r⟩:=q
 cases w with
 |nil=>
   cases r with
   |nil=>exact he
   |cons i r=>
     have h:=congrArg Prod.snd he
     change ([]:List A)=r++[i] at h
     have hh:=congrArg List.length h
     simp at hh
 |cons j w=>
   cases r with
   |nil=>
     have h:=congrArg Prod.snd he
     change w++[j]=([]:List A) at h
     have hh:=congrArg List.length h
     simp at hh
   |cons i r=>
     have hs:=congrArg Prod.snd he
     change w++[j]=r++[i] at hs
     have hh:=congrArg List.reverse hs
     simp only[List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append] at hh
     have hhi:=List.cons.inj hh
     have hji:j=i:=hhi.1
     have hwr:w=r:=List.reverse_inj.mp hhi.2
     subst i
     subst r
     have h:=congrArg Prod.fst he
     change move j x=move j y at h
     have hxy:=congrArg (move j) h
     rw[hm,hm] at hxy
     subst y
     rfl
theorem nodup_subset_same_length_perm {X:Type}(xs ys:List X)(hx:xs.Nodup)(hy:ys.Nodup)
 (hsub:xs⊆ys)(hlen:xs.length=ys.length):xs.Perm ys:=by
 classical
 apply (List.perm_ext_iff_of_nodup hx hy).mpr
 intro x
 constructor
 · intro hx;exact hsub hx
 · intro hm
   by_cases he:x∈xs
   · exact he
   · exfalso
     have hn:(x::xs).Nodup:=List.nodup_cons.mpr ⟨he,hx⟩
     have hs:(x::xs)⊆ys:=by
       intro z hz
       rw[List.mem_cons] at hz
       rcases hz with rfl|h
       · exact hm
       · exact hsub h
     have h:=List.Nodup.length_le_of_subset hn hs
     rw[List.length_cons,hlen] at h
     omega
theorem toggle_involution {n:Nat}(j:Fin (n+1))(x:Fin n→Bool):toggle j (toggle j x)=x:=by
 funext i;unfold toggle
 cases x i <;> cases (j==i.castSucc) <;> cases (j==Fin.last n) <;> rfl
theorem cube_pair_rotation_perm (n:Nat):
 ((pairs (cube n) (perms (n+1))).map (rot toggle)).Perm (pairs (cube n) (perms (n+1))):=by
 let ps:=pairs (cube n) (perms (n+1))
 have hn:ps.Nodup:=pairs_nodup _ _ (cube_nodup n) (perms_nodup (n+1))
 have hm:(ps.map (rot toggle)).Nodup:=map_nodup_inj _ (rotation_inj toggle (fun j s=>toggle_involution j s)) _ hn
 apply nodup_subset_same_length_perm _ _ hm hn _ (List.length_map _)
 intro p hp
 obtain ⟨q,hq,hqp⟩:=List.mem_map.mp hp
 rw[←hqp]
 obtain ⟨x,w⟩:=q
 have hw: w∈perms (n+1):=(mem_pairs _ _ _).mp hq |>.2
 cases w with
 |nil=>have hh:([ ]:List (Fin (n+1))).length=n+1:=(mem_perms_iff _ _).mp hw |>.1
       simp at hh
 |cons j r=>
   change (toggle j x,r++[j])∈pairs (cube n) (perms (n+1))
   apply (mem_pairs _ _ _).mpr
   refine ⟨cube_mem n _,?_⟩
   have hP:(r++[j]).Perm (j::r):=List.perm_append_comm
   apply (mem_perms_iff _ _).mpr
   have h:=(mem_perms_iff _ _).mp hw
   exact ⟨hP.length_eq.trans h.1,hP.nodup_iff.mpr h.2⟩
end ThermalCubeCycles
#print axioms ThermalCubeCycles.cube_mem
#print axioms ThermalCubeCycles.perms_nodup
#print axioms ThermalCubeCycles.cube_pair_rotation_perm

