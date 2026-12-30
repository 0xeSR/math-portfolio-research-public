
import R04EntropyRank
namespace R04ClassicalSecret
open SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank
set_option maxHeartbeats 1500000
def Image {n:Nat}(P:Label n→Prop)(S:Mask n)(u:Label n):Prop:=∃x,P x∧restrict S x=u
theorem image_projected_equiv {n:Nat}(P:Label n→Prop)(S:Mask n)(u:Label n):
 Image P S u↔Projected P S (compMask S) u:=by
 unfold Image Projected
 rw[union_comp_full]
 constructor
 · rintro ⟨x,hx,rfl⟩;exact ⟨x,⟨hx,full_support x⟩,rfl⟩
 · rintro ⟨x,hx,rfl⟩;exact ⟨x,hx.1,rfl⟩
theorem image_subspace {n:Nat}(P:Label n→Prop)(S:Mask n)(hP:Subspace P):Subspace (Image P S):=by
 refine ⟨⟨zero,hP.1,restrict_zero S⟩,?_⟩
 rintro u v ⟨x,hx,hxu⟩ ⟨y,hy,hyv⟩
 exact ⟨add x y,hP.2 x y hx hy,by rw[restrict_add,hxu,hyv]⟩
theorem image_supported {n:Nat}(P:Label n→Prop)(S:Mask n)(u:Label n)(hu:Image P S u):Supported S u:=by
 obtain ⟨x,_,rfl⟩:=hu
 exact restrict_supported S x
theorem image_rank {n:Nat}(P:Label n→Prop)(S:Mask n)(hP:Subspace P):
 rank P=rank (Image P S)+rank (On P (compMask S)):=by
 have h:=rank_projection P S (compMask S) S (fun _ h=>h) (comp_disjoint S) hP
 rw[union_comp_full,rank_on_full] at h
 have he:rank (On (Projected P S (compMask S)) S)=rank (Image P S):=by
   unfold rank
   rw[card_eq _ _ (fun u=>⟨fun hu=>(image_projected_equiv P S u).mpr hu.1,
      fun hu=>⟨(image_projected_equiv P S u).mp hu,image_supported P S u hu⟩⟩)]
 rw[he] at h
 exact h
theorem image_mono {n:Nat}(P Q:Label n→Prop)(S:Mask n)(h:∀x,P x→Q x)(u:Label n)(hu:Image P S u):Image Q S u:=by
 obtain ⟨x,hx,rfl⟩:=hu
 exact ⟨x,h x hx,rfl⟩
theorem image_rank_mono {n:Nat}(P Q:Label n→Prop)(S:Mask n)(hP:Subspace P)(hQ:Subspace Q)(h:∀x,P x→Q x):
 rank (Image P S)≤rank (Image Q S):=
 rank_mono _ _ (image_subspace P S hP) (image_subspace Q S hQ) (image_mono P Q S h)
theorem restrict_subset {n:Nat}(S T:Mask n)(hST:Submask S T)(u:Label n):restrict S (restrict T u)=restrict S u:=by
 rw[restrict_overlap]
 have he:interMask S T=S:=by
   funext i
   unfold interMask
   cases h:S i
   · rfl
   · rw[hST i h];rfl
 rw[he]
theorem pair_restrict_right_supported {n:Nat}(S:Mask n)(u v:Label n)(hv:Supported S v):
 pairing (restrict S u) v=pairing u v:=by
 unfold pairing pairingOn
 apply congrArg (parityOn (List.finRange n))
 funext i
 cases h:S i
 · obtain ⟨h1,h2⟩:=hv i h
   simp [restrict,h,h1,h2]
 · simp[restrict,h]
theorem annihilator_image_eq {n:Nat}(P:Label n→Prop)(S:Mask n)(v:Label n):
 annihilator P S v↔annihilator (Image P S) S v:=by
 constructor
 · intro h
   refine ⟨h.1,?_⟩
   rintro u ⟨x,hx,rfl⟩
   rw[pair_restrict_right_supported S x v h.1]
   exact h.2 x hx
 · intro h
   refine ⟨h.1,?_⟩
   intro x hx
   have hh:=h.2 (restrict S x) ⟨x,hx,rfl⟩
   rwa[pair_restrict_right_supported S x v h.1] at hh
theorem annihilator_rank_from_image {n:Nat}(P:Label n→Prop)(S:Mask n)(hP:Subspace P):
 rank (Image P S)+rank (annihilator P S)=2*maskCount S:=by
 have h:=orthogonal_rank (Image P S) S (image_subspace P S hP) (image_supported P S)
 have he:rank (annihilator (Image P S) S)=rank (annihilator P S):=by
   unfold rank
   rw[card_eq _ _ (fun v=>(annihilator_image_eq P S v).symm)]
 rw[he] at h
 exact h
def orth {n:Nat}(P:Label n→Prop):Label n→Prop:=annihilator P fullMask
theorem orth_rank {n:Nat}(P:Label n→Prop)(hP:Subspace P):rank P+rank (orth P)=2*n:=by
 have h:=orthogonal_rank P fullMask hP (fun u _=>full_support u)
 rw[mask_count_full] at h
 exact h
theorem orth_subspace {n:Nat}(P:Label n→Prop):Subspace (orth P):=annihilator_subspace P fullMask
theorem rank_strict_of_proper {n:Nat}(P Q:Label n→Prop)(hP:Subspace P)(hQ:Subspace Q)
 (hPQ:∀x,P x→Q x)(v:Label n)(hv:Q v)(hn:¬P v):rank P<rank Q:=by
 have hN:((elems P)++[v]).Nodup:=by
   rw[List.nodup_append]
   refine ⟨elems_nodup _,by simp,?_⟩
   intro x hx y hy he
   have hye:y=v:=by simpa using hy
   rw[hye] at he
   subst x
   exact hn ((mem_elems P v).mp hx)
 have hle:((elems P)++[v]).length≤(elems Q).length:=List.Nodup.length_le_of_subset hN (by
   intro x hx
   apply (mem_elems Q x).mpr
   cases List.mem_append.mp hx with
   | inl hx=>exact hPQ x ((mem_elems P x).mp hx)
   | inr hx=>
     have he:x=v:=by simpa using hx
     subst x
     exact hv)
 rw[List.length_append] at hle
 change card P+1≤card Q at hle
 have hcp:=card_eq_pow_rank P hP
 have hcq:=card_eq_pow_rank Q hQ
 by_cases hh:rank P<rank Q
 · exact hh
 · have hpow:2^rank Q≤2^rank P:=Nat.pow_le_pow_right (by decide) (by omega)
   rw[hcp,hcq] at hle;omega
theorem double_orthogonal {n:Nat}(P:Label n→Prop)(hP:Subspace P)(u:Label n):orth (orth P) u↔P u:=by
 have h1:=orth_rank P hP
 have h2:=orth_rank (orth P) (orth_subspace P)
 have hSub:∀x,P x→orth (orth P) x:=by
   intro x hx
   refine ⟨full_support x,?_⟩
   intro y hy
   rw[pairing_symm y x]
   exact hy.2 x hx
 constructor
 · intro hu
   by_cases h:P u
   · exact h
   · have hs:=rank_strict_of_proper P (orth (orth P)) hP (orth_subspace (orth P)) hSub u hu h
     omega
 · exact hSub u
theorem linear_separation {n:Nat}(P:Label n→Prop)(hP:Subspace P)(u:Label n)(hu:¬P u):
 ∃v,orth P v∧pairing u v=true:=by
 classical
 by_cases h:∃v,orth P v∧pairing u v=true
 · exact h
 · exfalso
   apply hu
   apply (double_orthogonal P hP u).mp
   refine ⟨full_support u,?_⟩
   intro v hv
   rw[pairing_symm v u]
   cases he:pairing u v
   · rfl
   · exact False.elim (h ⟨v,hv,he⟩)
theorem pairing_linear_bit {n:Nat}(v:Label n):LinearBit (fun x=>pairing x v):=⟨pairing_zero v,fun x y=>pairing_add_left x y v⟩
theorem proper_hyperplane {n:Nat}(U C:Label n→Prop)(hU:Subspace U)(_hC:Subspace C)
 (_hUC:∀x,U x→C x)(c:Label n)(_hc:C c)(hn:¬U c):
 ∃f:Label n→Bool,LinearBit f∧f c=true∧∀x,U x→f x=false:=by
 obtain ⟨v,hv,hcv⟩:=linear_separation U hU c hn
 exact ⟨fun x=>pairing x v,pairing_linear_bit v,hcv,fun x hx=>hv.2 x hx⟩
def Coset {n:Nat}(K:Label n→Prop)(c v:Label n):Prop:=∃k,K k∧v=add k c
theorem bit_split {n:Nat}(C:Label n→Prop)(hC:Subspace C)(f:Label n→Bool)(hf:LinearBit f)
 (c:Label n)(hc:C c)(hfc:f c=true)(x:Label n):
 C x↔(C x∧f x=false)∨Coset (fun y=>C y∧f y=false) c x:=by
 constructor
 · intro hx
   cases he:f x
   · exact Or.inl ⟨hx,rfl⟩
   · right
     refine ⟨add x c,⟨hC.2 x c hx hc,?_⟩,?_⟩
     · rw[hf.2,he,hfc];rfl
     · exact (add_cancel x c).symm
 · intro h
   cases h with
   | inl h=>exact h.1
   | inr h=>obtain ⟨k,hk,rfl⟩:=h;exact hC.2 k c hk.1 hc
theorem image_bit_split {n:Nat}(C:Label n→Prop)(hC:Subspace C)(f:Label n→Bool)(hf:LinearBit f)
 (c:Label n)(hc:C c)(hfc:f c=true)(S:Mask n)(u:Label n):
 Image C S u↔Image (fun x=>C x∧f x=false) S u∨Coset (Image (fun x=>C x∧f x=false) S) (restrict S c) u:=by
 constructor
 · rintro ⟨x,hx,rfl⟩
   cases (bit_split C hC f hf c hc hfc x).mp hx with
   | inl h=>exact Or.inl ⟨x,h,rfl⟩
   | inr h=>
     obtain ⟨k,hk,rfl⟩:=h
     exact Or.inr ⟨restrict S k,⟨k,hk,rfl⟩,restrict_add S k c⟩
 · intro h
   cases h with
   | inl h=>
     obtain ⟨k,hk,rfl⟩:=h;exact ⟨k,hk.1,rfl⟩
   | inr h=>
     obtain ⟨v,⟨k,hk,rfl⟩,rfl⟩:=h
     exact ⟨add k c,hC.2 k c hk.1 hc,restrict_add S k c⟩
theorem coset_inside_if_member {n:Nat}(P:Label n→Prop)(hP:Subspace P)(c:Label n)(hc:P c)(x:Label n):
 Coset P c x→P x:=by rintro ⟨k,hk,rfl⟩;exact hP.2 k c hk hc
theorem coset_disjoint_if_nonmember {n:Nat}(P:Label n→Prop)(hP:Subspace P)(c:Label n)(hc:¬P c)(x:Label n):
 Coset P c x→¬P x:=by
 rintro ⟨k,hk,rfl⟩ hx
 have hh:=hP.2 (add k c) k hx hk
 rw[add_comm k c,add_cancel] at hh
 exact hc hh
theorem coset_cardinality {n:Nat}(P:Label n→Prop)(c:Label n):card (Coset P c)=card P:=by
 symm
 apply card_bijection _ _ (fun x=>add x c)
 · intro a b _ _ he;have h:=congrArg (fun z=>add z c) he;rw[add_cancel,add_cancel] at h;exact h
 · intro b
   unfold Coset
   constructor <;> rintro ⟨a,ha,he⟩ <;> exact ⟨a,ha,he.symm⟩
theorem card_disjoint_union {n:Nat}(P Q:Label n→Prop)(h:∀x,P x→¬Q x):
 card (fun x=>P x∨Q x)=card P+card Q:=by
 unfold card
 rw[←List.length_append]
 apply enum_length_eq _ _ (elems_nodup _) (by
   rw[List.nodup_append]
   exact ⟨elems_nodup _,elems_nodup _,fun a ha b hb he=>h a ((mem_elems P a).mp ha) (he.symm ▸ (mem_elems Q b).mp hb)⟩)
 intro x
 rw[mem_elems,List.mem_append,mem_elems,mem_elems]
theorem rank_bit_gap {n:Nat}(C:Label n→Prop)(hC:Subspace C)(f:Label n→Bool)(hf:LinearBit f)
 (c:Label n)(hc:C c)(hfc:f c=true)(S:Mask n):
 let K:=fun x=>C x∧f x=false
 rank (Image C S)=rank (Image K S)+(open Classical in if Image K S (restrict S c) then 0 else 1):=by
 classical
 dsimp only
 let K:=fun x=>C x∧f x=false
 let P:=Image K S
 let r:=restrict S c
 have hK:=bit_kernel_subspace C hC f hf
 have hP:=image_subspace K S hK
 have hsplit:∀x,Image C S x↔P x∨Coset P r x:=image_bit_split C hC f hf c hc hfc S
 change rank (Image C S)=rank P+(if P r then 0 else 1)
 by_cases hr:P r
 · rw[if_pos hr,Nat.add_zero]
   unfold rank
   have he:card (Image C S)=card P:=card_eq _ _ (fun x=>⟨fun hx=>
     match (hsplit x).mp hx with | Or.inl h=>h | Or.inr h=>coset_inside_if_member P hP r hr x h,
     fun hx=>(hsplit x).mpr (Or.inl hx)⟩)
   rw[he]
 · rw[if_neg hr]
   have hd:∀x,P x→¬Coset P r x:=fun x hx hcos=>coset_disjoint_if_nonmember P hP r hr x hcos hx
   have he:=card_eq (Image C S) (fun x=>P x∨Coset P r x) hsplit
   rw[card_disjoint_union P (Coset P r) hd,coset_cardinality P r] at he
   unfold rank
   rw[he]
   have hp:=card_eq_pow_rank P hP
   rw[hp]
   have hs:2^rank P+2^rank P=2^(rank P+1):=by rw[Nat.pow_succ];omega
   rw[hs,Nat.log2_two_pow,Nat.log2_two_pow]
#print axioms proper_hyperplane
#print axioms rank_bit_gap

theorem comp_comp {n:Nat}(S:Mask n):compMask (compMask S)=S:=by
 funext i;unfold compMask;cases S i <;> rfl
theorem orth_on_eq_annihilator {n:Nat}(V:Label n→Prop)(S:Mask n)(x:Label n):
 On (orth V) S x↔annihilator V S x:=by
 unfold On orth annihilator
 constructor
 · rintro ⟨⟨_,h⟩,hs⟩;exact ⟨hs,h⟩
 · rintro ⟨hs,h⟩;exact ⟨⟨full_support x,h⟩,hs⟩
theorem image_orth_rank {n:Nat}(V:Label n→Prop)(S:Mask n)(hV:Subspace V):
 rank (Image (orth V) S)+rank (On V S)=2*maskCount S:=by
 have h1:=image_rank (orth V) S (orth_subspace V)
 have h2:=orth_rank V hV
 have h3:=image_rank V (compMask S) hV
 rw[comp_comp] at h3
 have h4:=annihilator_rank_from_image V (compMask S) hV
 have he:rank (On (orth V) (compMask S))=rank (annihilator V (compMask S)):=by
   unfold rank
   rw[card_eq _ _ (orth_on_eq_annihilator V (compMask S))]
 rw[he] at h1
 have h5:=mask_count_comp S
 omega
noncomputable def infoRank {n:Nat}(C U:Label n→Prop)(S:Mask n):Int:=
 (rank (Image C S):Int)-(rank (Image U S):Int)
theorem infoRank_nonnegative {n:Nat}(C U:Label n→Prop)(S:Mask n)(hC:Subspace C)(hU:Subspace U)
 (hUC:∀x,U x→C x):0≤infoRank C U S:=by
 unfold infoRank
 have h:=image_rank_mono U C S hU hC hUC
 omega
theorem css_info_rank_formula {n:Nat}(U V:Label n→Prop)(S:Mask n)(hU:Subspace U)(hV:Subspace V):
 infoRank (orth V) U S=
 2*(maskCount S:Int)-(rank (On V S):Int)-(rank U:Int)+(rank (On U (compMask S)):Int):=by
 have h1:=image_orth_rank V S hV
 have h2:=image_rank U S hU
 unfold infoRank
 omega
theorem css_entropy_to_classical_access {n:Nat}(U V:Label n→Prop)(S:Mask n)(hU:Subspace U)(hV:Subspace V):
 cssEntropyRank U V S-cssEntropyRank U V (compMask S)=
 infoRank (orth V) U S-infoRank (orth V) U (compMask S):=by
 rw[css_info_rank_formula U V S hU hV,css_info_rank_formula U V (compMask S) hU hV,comp_comp]
 unfold cssEntropyRank
 rw[cssOn_rank U V S hU hV,cssOn_rank U V (compMask S) hU hV]
 omega
theorem css_orth_contains_U {n:Nat}(U V:Label n→Prop)(hOrth:∀u v,U u→V v→pairing u v=false):
 ∀u,U u→orth V u:=by
 intro u hu
 refine ⟨full_support u,?_⟩
 intro v hv
 rw[pairing_symm v u]
 exact hOrth u v hu hv
noncomputable def learnedBit {n:Nat}(K:Label n→Prop)(c:Label n)(S:Mask n):Int:=
 open Classical in if Image K S (restrict S c) then 0 else 1
theorem learnedBit_le_one {n:Nat}(K:Label n→Prop)(c:Label n)(S:Mask n):learnedBit K c S≤1:=by
 classical
 unfold learnedBit
 split <;> omega
theorem learnedBit_nonnegative {n:Nat}(K:Label n→Prop)(c:Label n)(S:Mask n):0≤learnedBit K c S:=by
 classical
 unfold learnedBit
 split <;> omega
theorem learnedBit_zero {n:Nat}(K:Label n→Prop)(c:Label n)(S:Mask n):learnedBit K c S=0↔Image K S (restrict S c):=by
 classical
 unfold learnedBit
 split <;> simp_all
theorem learnedBit_one {n:Nat}(K:Label n→Prop)(c:Label n)(S:Mask n):learnedBit K c S=1↔¬Image K S (restrict S c):=by
 classical
 unfold learnedBit
 split <;> simp_all
theorem learnedBit_monotone {n:Nat}(K:Label n→Prop)(c:Label n)(S T:Mask n)(hST:Submask S T):
 learnedBit K c S≤learnedBit K c T:=by
 classical
 have h:Image K T (restrict T c)→Image K S (restrict S c):=by
   rintro ⟨x,hx,hEq⟩
   refine ⟨x,hx,?_⟩
   have he:=congrArg (restrict S) hEq
   rw[restrict_subset S T hST,restrict_subset S T hST] at he
   exact he
 unfold learnedBit
 by_cases hs:Image K S (restrict S c) <;> by_cases ht:Image K T (restrict T c) <;> simp_all
theorem info_bit_step {n:Nat}(C U:Label n→Prop)(hC:Subspace C)(f:Label n→Bool)(hf:LinearBit f)
 (c:Label n)(hc:C c)(hfc:f c=true)(S:Mask n):
 let K:=fun x=>C x∧f x=false
 infoRank C U S=learnedBit K c S+infoRank K U S:=by
 classical
 dsimp only
 have h:=rank_bit_gap C hC f hf c hc hfc S
 dsimp only at h
 unfold infoRank learnedBit
 by_cases h0:Image (fun x=>C x∧f x=false) S (restrict S c)
 · rw[if_pos h0] at h
   rw[if_pos h0];omega
 · rw[if_neg h0] at h
   rw[if_neg h0];omega
noncomputable def accessScore {n:Nat}(C U:Label n→Prop)(patterns:List (Mask n)):Int:=
 (patterns.map (fun S=>infoRank C U S-infoRank C U (compMask S))).sum
noncomputable def bitScore {n:Nat}(K:Label n→Prop)(c:Label n)(patterns:List (Mask n)):Int:=
 (patterns.map (fun S=>learnedBit K c S-learnedBit K c (compMask S))).sum
theorem access_score_step {n:Nat}(C U:Label n→Prop)(hC:Subspace C)(f:Label n→Bool)(hf:LinearBit f)
 (c:Label n)(hc:C c)(hfc:f c=true)(patterns:List (Mask n)):
 let K:=fun x=>C x∧f x=false
 accessScore C U patterns=bitScore K c patterns+accessScore K U patterns:=by
 dsimp only
 unfold accessScore bitScore
 have hmap:patterns.map (fun S=>infoRank C U S-infoRank C U (compMask S))=
  patterns.map (fun S=>(learnedBit (fun x=>C x∧f x=false) c S-learnedBit (fun x=>C x∧f x=false) c (compMask S))+
   (infoRank (fun x=>C x∧f x=false) U S-infoRank (fun x=>C x∧f x=false) U (compMask S))):=by
   apply List.map_congr_left
   intro S _
   rw[info_bit_step C U hC f hf c hc hfc S,info_bit_step C U hC f hf c hc hfc (compMask S)]
   omega
 rw[hmap,sumInt_map_add]
theorem rank_bit_kernel {n:Nat}(C:Label n→Prop)(hC:Subspace C)(f:Label n→Bool)(hf:LinearBit f)
 (c:Label n)(hc:C c)(hfc:f c=true):
 rank C=rank (fun x=>C x∧f x=false)+1:=by
 have hK:=bit_kernel_subspace C hC f hf
 have he:=bit_halving C hC f hf c hc hfc
 unfold rank
 rw[he,card_eq_pow_rank _ hK]
 have hp:2*(2^rank (fun x=>C x∧f x=false))=2^(rank (fun x=>C x∧f x=false)+1):=by rw[Nat.pow_succ];omega
 rw[hp,Nat.log2_two_pow,Nat.log2_two_pow]
theorem access_score_bound {n:Nat}(C U:Label n→Prop)(hC:Subspace C)(hU:Subspace U)
 (hUC:∀x,U x→C x)(patterns:List (Mask n))(B:Int)
 (hBit:∀K:Label n→Prop,Subspace K→∀c,¬K c→bitScore K c patterns≤B):
 accessScore C U patterns≤B*((rank C:Int)-(rank U:Int)):=by
 classical
 have aux:∀m:Nat,∀C:Label n→Prop,Subspace C→(∀x,U x→C x)→rank C=m→accessScore C U patterns≤B*((rank C:Int)-(rank U:Int)):=by
   intro m
   induction m using Nat.strongRecOn with
   | ind m ih =>
     intro D hD hUD hDm
     by_cases hDU:∀x,D x→U x
     · have hr:rank D=rank U:=by
         unfold rank
         rw[card_eq _ _ (fun x=>⟨hDU x,hUD x⟩)]
       rw[hr]
       have hi:∀S,infoRank D U S=0:=by
         intro S
         have he:rank (Image D S)=rank (Image U S):=by
           unfold rank
           rw[card_eq _ _ (fun x=>⟨image_mono D U S hDU x,image_mono U D S hUD x⟩)]
         unfold infoRank;rw[he];omega
       unfold accessScore
       have hm:patterns.map (fun S=>infoRank D U S-infoRank D U (compMask S))=patterns.map (fun _=>0):=by
         apply List.map_congr_left
         intro S _;rw[hi,hi];omega
       rw[hm,sumInt_constant];omega
     · have hOutside:∃c,D c∧¬U c:=by
         by_cases h:∃c,D c∧¬U c
         · exact h
         · exfalso
           apply hDU
           intro c hc
           by_cases hu:U c
           · exact hu
           · exact False.elim (h ⟨c,hc,hu⟩)
       obtain ⟨c,hc,hcU⟩:=hOutside
       obtain ⟨f,hf,hfc,hUbit⟩:=proper_hyperplane U D hU hD hUD c hc hcU
       let K:=fun x=>D x∧f x=false
       have hK:=bit_kernel_subspace D hD f hf
       have hUK:∀x,U x→K x:=fun x hx=>⟨hUD x hx,hUbit x hx⟩
       have hKrank:rank D=rank K+1:=rank_bit_kernel D hD f hf c hc hfc
       have hsmall:rank K<m:=by omega
       have hPrev:=ih (rank K) hsmall K hK hUK rfl
       have hcK:¬K c:=by intro h;have he:=h.2;rw[hfc] at he;contradiction
       have hb:=hBit K hK c hcK
       have hStep:accessScore D U patterns=bitScore K c patterns+accessScore K U patterns:=
         access_score_step D U hD f hf c hc hfc patterns
       rw[hStep]
       have hR:B*((rank D:Int)-(rank U:Int))=B+B*((rank K:Int)-(rank U:Int)):=by rw[hKrank];grind
       rw[hR]
       omega
 exact aux (rank C) C hC hUC rfl
#print axioms css_entropy_to_classical_access
#print axioms access_score_bound
end R04ClassicalSecret

