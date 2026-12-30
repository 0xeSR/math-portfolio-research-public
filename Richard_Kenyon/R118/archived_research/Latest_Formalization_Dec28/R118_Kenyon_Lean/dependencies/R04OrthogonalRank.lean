
import R04SupportRank
namespace R04OrthogonalRank
open SyncPauli R04CSS R04Finite R04Rank R04SupportRank
set_option maxHeartbeats 1000000
def unitVec {n:Nat}(i:Fin n):Vec n:=fun j=>decide (j=i)
def xUnit {n:Nat}(i:Fin n):Label n:=(unitVec i,fun _=>false)
def zUnit {n:Nat}(i:Fin n):Label n:=(fun _=>false,unitVec i)
theorem parity_single {α:Type}[DecidableEq α](l:List α)(h:l.Nodup)(i:α)(b:Bool):
 parityOn l (fun j=>if j=i then b else false)=(if i∈l then b else false):=by
 induction l with
 | nil=>rfl
 | cons j l ih =>
   obtain ⟨hj,hl⟩:=List.nodup_cons.mp h
   simp only [parityOn,ih hl,List.mem_cons]
   by_cases he:j=i
   · subst j
     simp [hj]
   · have hi:i≠j:=Ne.symm he
     simp [he,hi]
theorem pairing_xUnit {n:Nat}(u:Label n)(i:Fin n):pairing u (xUnit i)=u.2 i:=by
 unfold pairing pairingOn
 have hf:(fun j=> ((u.1 j && (xUnit i).2 j) != (u.2 j && (xUnit i).1 j)))=
   (fun j=>if j=i then u.2 i else false):=by
   funext j
   by_cases h:j=i
   · subst j;simp[xUnit,unitVec]
   · simp[xUnit,unitVec,h]
 rw[hf,parity_single _ (List.nodup_finRange n) i (u.2 i)]
 simp[List.mem_finRange]
theorem pairing_zUnit {n:Nat}(u:Label n)(i:Fin n):pairing u (zUnit i)=u.1 i:=by
 unfold pairing pairingOn
 have hf:(fun j=> ((u.1 j && (zUnit i).2 j) != (u.2 j && (zUnit i).1 j)))=
   (fun j=>if j=i then u.1 i else false):=by
   funext j
   by_cases h:j=i
   · subst j;simp[zUnit,unitVec]
   · simp[zUnit,unitVec,h]
 rw[hf,parity_single _ (List.nodup_finRange n) i (u.1 i)]
 simp[List.mem_finRange]
theorem xUnit_supported {n:Nat}(S:Mask n)(i:Fin n)(hi:S i=true):Supported S (xUnit i):=by
 intro j hj
 have he:j≠i:=by intro h;subst j;rw[hi] at hj;contradiction
 simp[xUnit,unitVec,he]
theorem zUnit_supported {n:Nat}(S:Mask n)(i:Fin n)(hi:S i=true):Supported S (zUnit i):=by
 intro j hj
 have he:j≠i:=by intro h;subst j;rw[hi] at hj;contradiction
 simp[zUnit,unitVec,he]
theorem support_nondegenerate {n:Nat}(S:Mask n)(u:Label n)(hu:Supported S u)(hn:u≠zero):
 ∃v,Supported S v∧pairing u v=true:=by
 classical
 by_cases h1:∃i,u.1 i=true
 · obtain ⟨i,hi⟩:=h1
   have hS:S i=true:=by cases he:S i <;> simp_all [Supported]
   exact ⟨zUnit i,zUnit_supported S i hS,by rw[pairing_zUnit,hi]⟩
 · by_cases h2:∃i,u.2 i=true
   · obtain ⟨i,hi⟩:=h2
     have hS:S i=true:=by cases he:S i <;> simp_all [Supported]
     exact ⟨xUnit i,xUnit_supported S i hS,by rw[pairing_xUnit,hi]⟩
   · exfalso
     apply hn
     apply label_ext <;> intro i
     · change u.1 i=false
       cases he:u.1 i
       · rfl
       · exact False.elim (h1 ⟨i,he⟩)
     · change u.2 i=false
       cases he:u.2 i
       · rfl
       · exact False.elim (h2 ⟨i,he⟩)
def annihilator {n:Nat}(P:Label n→Prop)(S:Mask n)(v:Label n):Prop:=
 Supported S v∧∀u,P u→pairing u v=false
theorem annihilator_subspace {n:Nat}(P:Label n→Prop)(S:Mask n):Subspace (annihilator P S):=by
 refine ⟨⟨supported_zero S,?_⟩,?_⟩
 · intro u _
   rw[pairing_symm u zero,pairing_zero]
 · intro u v hu hv
   exact ⟨supported_add S u v hu.1 hv.1,orthocomplement_closed_add P u v hu.2 hv.2⟩
theorem sumInt_perm {l m:List Int}(h:l.Perm m):l.sum=m.sum:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp only[List.sum_cons,ih]
 | swap a b l=>simp only[List.sum_cons];omega
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
theorem sumInt_map_neg {α:Type}(l:List α)(f:α→Int):
 (l.map (fun x=> -(f x))).sum= -((l.map f).sum):=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>simp only[List.map_cons,List.sum_cons,ih];omega
theorem sumInt_map_add {α:Type}(l:List α)(f g:α→Int):
 (l.map (fun x=>f x+g x)).sum=(l.map f).sum+(l.map g).sum:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>simp only[List.map_cons,List.sum_cons,ih];omega
theorem sumInt_constant {α:Type}(l:List α)(k:Int):(l.map (fun _=>k)).sum=(l.length:Int)*k:=by
 induction l with
 | nil=>simp
 | cons x xs ih=>simp only[List.map_cons,List.sum_cons,List.length_cons,ih];grind
theorem sumInt_indicator {α:Type}(l:List α)(p:α→Bool)(k:Int):
 (l.map (fun x=>if p x then k else 0)).sum=((l.filter p).length:Int)*k:=by
 induction l with
 | nil=>simp
 | cons x xs ih=>
   simp only[List.map_cons,List.sum_cons,List.filter_cons]
   cases h:p x <;> simp_all <;> grind
theorem sumInt_swap {α β:Type}(l:List α)(m:List β)(f:α→β→Int):
 (l.map (fun a=>(m.map (f a)).sum)).sum=(m.map (fun b=>(l.map (fun a=>f a b)).sum)).sum:=by
 induction l with
 | nil=>simp only[List.map_nil,List.sum_nil];rw[sumInt_constant];omega
 | cons a l ih=>
   simp only[List.map_cons,List.sum_cons]
   rw[sumInt_map_add,ih]
def signBit (b:Bool):Int:=if b then -1 else 1
def character {n:Nat}(x y:Label n):Int:=signBit (pairing x y)
theorem character_symm {n:Nat}(x y:Label n):character x y=character y x:=by unfold character;rw[pairing_symm x y]
theorem character_add_flip {n:Nat}(x v y:Label n)(h:pairing v y=true):character (add x v) y= -character x y:=by
 unfold character
 rw[pairing_add_left,h]
 unfold signBit
 cases pairing x y <;> rfl
noncomputable def charSum {n:Nat}(P:Label n→Prop)(y:Label n):Int:= ( (elems P).map (fun x=>character x y)).sum
theorem charSum_trivial {n:Nat}(P:Label n→Prop)(y:Label n)(h:∀x,P x→pairing x y=false):charSum P y=(card P:Int):=by
 unfold charSum card
 have hm:((elems P).map (fun x=>character x y))=(elems P).map (fun _=> (1:Int)):=by
   apply List.map_congr_left
   intro x hx
   unfold character signBit
   rw[h x ((mem_elems P x).mp hx)]
   rfl
 rw[hm,sumInt_constant];omega
theorem subspace_translate_perm {n:Nat}(P:Label n→Prop)(hP:Subspace P)(v:Label n)(hv:P v):
 ((elems P).map (fun x=>add x v)).Perm (elems P):=by
 apply (List.perm_ext_iff_of_nodup (nodup_map_of_injective _ _ (elems_nodup P) (fun a b _ _ he=>by
   have hh:=congrArg (fun z=>add z v) he;rw[add_cancel,add_cancel] at hh;exact hh)) (elems_nodup P)).mpr
 intro x;rw[List.mem_map,mem_elems]
 constructor
 · rintro ⟨a,ha,rfl⟩;exact hP.2 a v ((mem_elems P a).mp ha) hv
 · intro hx
   exact ⟨add x v,(mem_elems P _).mpr (hP.2 x v hx hv),add_cancel x v⟩
theorem charSum_cancel {n:Nat}(P:Label n→Prop)(hP:Subspace P)(y v:Label n)(hv:P v)(h:pairing v y=true):
 charSum P y=0:=by
 have hp:=subspace_translate_perm P hP v hv
 have hs:=sumInt_perm (List.Perm.map (fun x=>character x y) hp)
 rw[List.map_map] at hs
 have he:((elems P).map ((fun x=>character x y) ∘ (fun x=>add x v)))=(elems P).map (fun x=> -(character x y)):=by
   apply List.map_congr_left
   intro x _;exact character_add_flip x v y h
 rw[he,sumInt_map_neg] at hs
 unfold charSum
 omega
theorem charSum_dichotomy {n:Nat}(P:Label n→Prop)(hP:Subspace P)(y:Label n):
 charSum P y= (open Classical in if (∀x,P x→pairing x y=false) then (card P:Int) else 0):=by
 classical
 split
 · next h=>exact charSum_trivial P y h
 · next h=>
   have hv:∃v,P v∧pairing v y=true:=by
     by_cases he:∃v,P v∧pairing v y=true
     · exact he
     · exfalso
       apply h
       intro v hv
       cases hb:pairing v y
       · rfl
       · exact False.elim (he ⟨v,hv,hb⟩)
   obtain ⟨v,hv,hp⟩:=hv
   exact charSum_cancel P hP y v hv hp
theorem orthogonal_cardinality {n:Nat}(P:Label n→Prop)(S:Mask n)
 (hP:Subspace P)(hSupp:∀u,P u→Supported S u):
 card P*card (annihilator P S)=card (Supported S):=by
 classical
 let W:=Supported S
 have hW:Subspace W:=⟨supported_zero S,fun x y hx hy=>supported_add S x y hx hy⟩
 let Q:=annihilator P S
 have hRows:((elems P).map (charSum W)).sum=(card W:Int):=by
   have hm:(elems P).map (charSum W)=(elems P).map (fun x=>if x=zero then (card W:Int) else 0):=by
     apply List.map_congr_left
     intro x hx
     by_cases he:x=zero
     · rw[if_pos he,he]
       exact charSum_trivial W zero (fun u _=>by rw[pairing_symm u zero,pairing_zero])
     · rw[if_neg he]
       obtain ⟨v,hv,hp⟩:=support_nondegenerate S x (hSupp x ((mem_elems P x).mp hx)) he
       rw[pairing_symm x v] at hp
       exact charSum_cancel W hW x v hv hp
   rw[hm]
   have hInd:=sumInt_indicator (elems P) (fun x=>decide (x=(zero:Label n))) (card W:Int)
   simp only [decide_eq_true_eq] at hInd
   rw[hInd]
   have hcount:((elems P).filter (fun x=>decide (x=(zero:Label n)))).length=1:=by
     have hmem:∀x:Label n,x∈((elems P).filter (fun x=>decide (x=(zero:Label n))))↔x∈[zero]:=by
       intro x
       rw[List.mem_filter,mem_elems]
       simp only [decide_eq_true_eq,List.mem_singleton]
       constructor
       · exact fun h=>h.2
       · intro hx;subst x;exact ⟨hP.1,rfl⟩
     exact enum_length_eq _ _ (List.Pairwise.filter _ (elems_nodup P)) (by simp) hmem
   rw[hcount];omega
 have hCols:((elems W).map (charSum P)).sum=((card P*card Q:Nat):Int):=by
   have hm:(elems W).map (charSum P)=(elems W).map (fun y=>if (∀x,P x→pairing x y=false) then (card P:Int) else 0):=by
     apply List.map_congr_left
     intro y _;exact charSum_dichotomy P hP y
   rw[hm]
   have hInd:=sumInt_indicator (elems W) (fun y=>decide (∀x,P x→pairing x y=false)) (card P:Int)
   simp only [decide_eq_true_eq] at hInd
   rw[hInd]
   have hcount:((elems W).filter (fun y=>decide (∀x,P x→pairing x y=false))).length=card Q:=by
     unfold card
     apply enum_length_eq _ _ (List.Pairwise.filter _ (elems_nodup W)) (elems_nodup Q)
     intro y
     rw[List.mem_filter,mem_elems,mem_elems,decide_eq_true_eq]
     rfl
   rw[hcount]
   simp [Int.mul_comm]
 have hswap:=sumInt_swap (elems P) (elems W) (fun x y=>character x y)
 have hsymm: (elems P).map (fun x=>((elems W).map (character x)).sum)=(elems P).map (charSum W):=by
   apply List.map_congr_left
   intro x _
   unfold charSum
   apply congrArg List.sum
   apply List.map_congr_left
   intro y _;exact character_symm x y
 rw[hsymm] at hswap
 change ((elems P).map (charSum W)).sum=((elems W).map (charSum P)).sum at hswap
 rw[hRows,hCols] at hswap
 dsimp [W,Q] at hswap
 omega
theorem orthogonal_rank {n:Nat}(P:Label n→Prop)(S:Mask n)
 (hP:Subspace P)(hSupp:∀u,P u→Supported S u):
 rank P+rank (annihilator P S)=2*maskCount S:=by
 have hW:Subspace (Supported S):=⟨supported_zero S,fun x y hx hy=>supported_add S x y hx hy⟩
 have h:=rank_mul P (annihilator P S) (Supported S) hP (annihilator_subspace P S) hW
   (orthogonal_cardinality P S hP hSupp).symm
 rw[supported_rank] at h
 exact h.symm
theorem isotropic_rank_bound {n:Nat}(P:Label n→Prop)(S:Mask n)
 (hP:Subspace P)(hIso:Isotropic P)(hSupp:∀u,P u→Supported S u):
 rank P≤maskCount S:=by
 have h:=orthogonal_rank P S hP hSupp
 have hmono:=rank_mono P (annihilator P S) hP (annihilator_subspace P S)
   (fun u hu=>⟨hSupp u hu,fun x hx=>hIso x u hx hu⟩)
 omega
#print axioms orthogonal_cardinality
#print axioms isotropic_rank_bound
end R04OrthogonalRank

