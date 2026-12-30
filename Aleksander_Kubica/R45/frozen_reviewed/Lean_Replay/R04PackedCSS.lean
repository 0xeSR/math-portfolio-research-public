
import R04PauliOperator
namespace R04PackedCSS
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04PauliOperator R04Reindex
set_option maxHeartbeats 1500000
def joinVec {n:Nat}(u v:Vec n):Vec (n+n):=Fin.addCases u v
def packCSS {n:Nat}(p:CSSLabel n):Label (n+n):=
 (joinVec p.1.1 p.1.2,joinVec p.2.2 p.2.1)
def packMask {n:Nat}(S:Mask n):Mask (n+n):=joinVec S S
def unpackCSS {n:Nat}(u:Label (n+n)):CSSLabel n:=
 ((fun i=>u.1 (Fin.castAdd n i),fun i=>u.1 (Fin.natAdd n i)),
 (fun i=>u.2 (Fin.natAdd n i),fun i=>u.2 (Fin.castAdd n i)))
theorem joinVec_left {n:Nat}(u v:Vec n)(i:Fin n):joinVec u v (Fin.castAdd n i)=u i:=Fin.addCases_left i
theorem joinVec_right {n:Nat}(u v:Vec n)(i:Fin n):joinVec u v (Fin.natAdd n i)=v i:=Fin.addCases_right i
theorem unpack_pack {n:Nat}(p:CSSLabel n):unpackCSS (packCSS p)=p:=by
 obtain ⟨⟨a,b⟩,⟨c,d⟩⟩:=p
 unfold packCSS unpackCSS
 simp only[joinVec_left,joinVec_right]
theorem pack_injective {n:Nat}(p q:CSSLabel n)(h:packCSS p=packCSS q):p=q:=by
 have hh:=congrArg unpackCSS h
 rw[unpack_pack,unpack_pack] at hh;exact hh
theorem joinVec_xor {n:Nat}(a b c d:Vec n):joinVec (vxor a c) (vxor b d)=vxor (joinVec a b) (joinVec c d):=by
 funext j
 refine Fin.addCases ?_ ?_ j
 · intro i;unfold vxor;rw[joinVec_left,joinVec_left,joinVec_left]
 · intro i;unfold vxor;rw[joinVec_right,joinVec_right,joinVec_right]
theorem pack_add {n:Nat}(p q:CSSLabel n):packCSS (cssAdd p q)=add (packCSS p) (packCSS q):=by
 unfold packCSS cssAdd add
 rw[joinVec_xor,joinVec_xor]
theorem pack_zero {n:Nat}:packCSS (cssZero (n:=n))=zero:=by
 apply label_ext <;> intro i
 · change joinVec (fun _=>false) (fun _=>false) i=false
   refine Fin.addCases ?_ ?_ i
   · intro j;exact joinVec_left _ _ j
   · intro j;exact joinVec_right _ _ j
 · change joinVec (fun _=>false) (fun _=>false) i=false
   refine Fin.addCases ?_ ?_ i
   · intro j;exact joinVec_left _ _ j
   · intro j;exact joinVec_right _ _ j
theorem pack_supported_iff {n:Nat}(S:Mask n)(p:CSSLabel n):Supported (packMask S) (packCSS p)↔cssSupported S p:=by
 constructor
 · intro h
   constructor
   · intro i hi
     have h1:=h (Fin.castAdd n i) (by change joinVec S S (Fin.castAdd n i)=false;rw[joinVec_left,hi])
     have h2:=h (Fin.natAdd n i) (by change joinVec S S (Fin.natAdd n i)=false;rw[joinVec_right,hi])
     exact ⟨by have hh:=h1.1;change joinVec p.1.1 p.1.2 (Fin.castAdd n i)=false at hh;rwa[joinVec_left] at hh,
      by have hh:=h2.1;change joinVec p.1.1 p.1.2 (Fin.natAdd n i)=false at hh;rwa[joinVec_right] at hh⟩
   · intro i hi
     have h1:=h (Fin.castAdd n i) (by change joinVec S S (Fin.castAdd n i)=false;rw[joinVec_left,hi])
     have h2:=h (Fin.natAdd n i) (by change joinVec S S (Fin.natAdd n i)=false;rw[joinVec_right,hi])
     exact ⟨by have hh:=h2.2;change joinVec p.2.2 p.2.1 (Fin.natAdd n i)=false at hh;rwa[joinVec_right] at hh,
      by have hh:=h1.2;change joinVec p.2.2 p.2.1 (Fin.castAdd n i)=false at hh;rwa[joinVec_left] at hh⟩
 · intro h j hj
   refine Fin.addCases ?_ ?_ j hj
   · intro i hi
     change joinVec S S (Fin.castAdd n i)=false at hi
     rw[joinVec_left] at hi
     exact ⟨by change joinVec p.1.1 p.1.2 (Fin.castAdd n i)=false;rw[joinVec_left];exact (h.1 i hi).1,
       by change joinVec p.2.2 p.2.1 (Fin.castAdd n i)=false;rw[joinVec_left];exact (h.2 i hi).2⟩
   · intro i hi
     change joinVec S S (Fin.natAdd n i)=false at hi
     rw[joinVec_right] at hi
     exact ⟨by change joinVec p.1.1 p.1.2 (Fin.natAdd n i)=false;rw[joinVec_right];exact (h.1 i hi).2,
       by change joinVec p.2.2 p.2.1 (Fin.natAdd n i)=false;rw[joinVec_right];exact (h.2 i hi).1⟩
theorem finRange_split_perm (n:Nat):
 (List.finRange (n+n)).Perm ((List.finRange n).map (Fin.castAdd n)++(List.finRange n).map (Fin.natAdd n)):=by
 have hN:(List.finRange n).Nodup:=List.nodup_finRange n
 have h0:((List.finRange n).map (Fin.castAdd n)).Nodup:=nodup_map_of_injective _ _ hN (fun i j _ _ h=>by
   apply Fin.ext;exact congrArg (fun z:Fin (n+n)=>z.val) h)
 have h1:((List.finRange n).map (Fin.natAdd n)).Nodup:=nodup_map_of_injective _ _ hN (fun i j _ _ h=>by
   apply Fin.ext;have hh:=congrArg Fin.val h;change n+i.val=n+j.val at hh;omega)
 have hBoth:((List.finRange n).map (Fin.castAdd n)++(List.finRange n).map (Fin.natAdd n)).Nodup:=by
   rw[List.nodup_append];refine ⟨h0,h1,?_⟩
   intro a ha b hb h
   obtain ⟨i,_,rfl⟩:=List.mem_map.mp ha
   obtain ⟨j,_,rfl⟩:=List.mem_map.mp hb
   have hh:=congrArg Fin.val h
   change i.val=n+j.val at hh;omega
 apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) hBoth).mpr
 intro i
 constructor
 · intro _
   refine Fin.addCases ?_ ?_ i
   · intro j;exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩))
   · intro j;exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩))
 · intro _;exact List.mem_finRange i
theorem parity_append {α:Type}(l m:List α)(f:α→Bool):parityOn (l++m) f=(parityOn l f != parityOn m f):=by
 induction l with
 | nil=>simp[parityOn]
 | cons a l ih=>simp only[List.cons_append,parityOn,ih];cases f a <;> cases parityOn l f <;> cases parityOn m f <;> rfl
theorem dotBit_join {n:Nat}(a b c d:Vec n):dotBit (joinVec a b) (joinVec c d)=(dotBit a c != dotBit b d):=by
 unfold dotBit
 rw[parity_perm _ _ (finRange_split_perm n),parity_append,parity_map,parity_map]
 have h0:(fun i=>joinVec a b (Fin.castAdd n i)&&joinVec c d (Fin.castAdd n i))=(fun i=>a i&&c i):=by funext i;rw[joinVec_left,joinVec_left]
 have h1:(fun i=>joinVec a b (Fin.natAdd n i)&&joinVec c d (Fin.natAdd n i))=(fun i=>b i&&d i):=by funext i;rw[joinVec_right,joinVec_right]
 change (parityOn (List.finRange n) (fun i=>joinVec a b (Fin.castAdd n i)&&joinVec c d (Fin.castAdd n i)) !=
   parityOn (List.finRange n) (fun i=>joinVec a b (Fin.natAdd n i)&&joinVec c d (Fin.natAdd n i)))=_
 rw[h0,h1]
theorem pack_cross_dot {n:Nat}(p q:CSSLabel n):dotBit (packCSS p).2 (packCSS q).1=pairing p.2 q.1:=by
 unfold packCSS
 rw[dotBit_join]
 unfold dotBit pairing pairingOn
 rw[←parity_xor]
 apply congrArg (parityOn (List.finRange n))
 funext i
 cases p.2.1 i <;> cases p.2.2 i <;> cases q.1.1 i <;> cases q.1.2 i <;> rfl
theorem pairing_dot_distribute {n:Nat}(u v:Label n):pairing u v=(dotBit u.1 v.2 != dotBit u.2 v.1):=by
 unfold pairing pairingOn dotBit
 rw[←parity_xor]
theorem pack_pairing {n:Nat}(p q:CSSLabel n):pairing (packCSS p) (packCSS q)=cssPairing p q:=by
 rw[pairing_dot_distribute,dotBit_symm (packCSS p).1 (packCSS q).2,pack_cross_dot q p,pack_cross_dot p q,pairing_symm q.2 p.1]
 rfl
def PackedCSS {n:Nat}(U V:Label n→Prop)(u:Label (n+n)):Prop:=∃p,CSSProduct U V p∧packCSS p=u
theorem packed_subspace {n:Nat}(U V:Label n→Prop)(hU:Subspace U)(hV:Subspace V):Subspace (PackedCSS U V):=by
 refine ⟨⟨cssZero,⟨hU.1,hV.1⟩,pack_zero⟩,?_⟩
 rintro u v ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
 exact ⟨cssAdd p q,⟨hU.2 _ _ hp.1 hq.1,hV.2 _ _ hp.2 hq.2⟩,pack_add p q⟩
theorem packed_isotropic {n:Nat}(U V:Label n→Prop)(hOrth:∀u v,U u→V v→pairing u v=false):Isotropic (PackedCSS U V):=by
 rintro u v ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
 rw[pack_pairing]
 exact css_product_isotropic U V hOrth p q hp hq
theorem packed_rank_on {n:Nat}(U V:Label n→Prop)(S:Mask n):
 rank (On (PackedCSS U V) (packMask S))=cssRank (fun p=>CSSProduct U V p∧cssSupported S p):=by
 have h:card (On (PackedCSS U V) (packMask S))=cssCard (fun p=>CSSProduct U V p∧cssSupported S p):=by
   symm
   unfold card cssCard
   apply enum_bijection_length _ _ (cssElems_nodup _) (elems_nodup _) packCSS
   · intro a b _ _ he;exact pack_injective a b he
   · intro u
     rw[mem_elems]
     constructor
     · rintro ⟨⟨p,hp,rfl⟩,hs⟩
       exact ⟨p,(mem_cssElems _ _).mpr ⟨hp,(pack_supported_iff S p).mp hs⟩,rfl⟩
     · rintro ⟨p,hp,rfl⟩
       have hh:=(mem_cssElems (fun p=>CSSProduct U V p∧cssSupported S p) p).mp hp
       exact ⟨⟨p,hh.1,rfl⟩,(pack_supported_iff S p).mpr hh.2⟩
 unfold rank cssRank
 rw[h]
theorem packMask_count {n:Nat}(S:Mask n):maskCount (packMask S)=2*maskCount S:=by
 unfold maskCount
 have hperm:((List.finRange (n+n)).filter (packMask S)).Perm
    (((List.finRange n).filter S).map (Fin.castAdd n)++((List.finRange n).filter S).map (Fin.natAdd n)):=by
   have hN:((List.finRange n).filter S).Nodup:=List.Pairwise.filter S (List.nodup_finRange n)
   have h0:(((List.finRange n).filter S).map (Fin.castAdd n)).Nodup:=nodup_map_of_injective _ _ hN (fun i j _ _ h=>by apply Fin.ext;exact congrArg (fun z:Fin (n+n)=>z.val) h)
   have h1:(((List.finRange n).filter S).map (Fin.natAdd n)).Nodup:=nodup_map_of_injective _ _ hN (fun i j _ _ h=>by
     apply Fin.ext;have hh:=congrArg Fin.val h;change n+i.val=n+j.val at hh;omega)
   have hBoth:(((List.finRange n).filter S).map (Fin.castAdd n)++((List.finRange n).filter S).map (Fin.natAdd n)).Nodup:=by
     rw[List.nodup_append];refine ⟨h0,h1,?_⟩
     intro a ha b hb h
     obtain ⟨i,_,rfl⟩:=List.mem_map.mp ha
     obtain ⟨j,_,rfl⟩:=List.mem_map.mp hb
     have hh:=congrArg Fin.val h
     change i.val=n+j.val at hh;omega
   apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (List.nodup_finRange _)) hBoth).mpr
   intro j
   constructor
   · intro h
     have hs:packMask S j=true:=(List.mem_filter.mp h).2
     refine Fin.addCases ?_ ?_ j hs
     · intro i hi
       change joinVec S S (Fin.castAdd n i)=true at hi
       rw[joinVec_left] at hi
       exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,hi⟩,rfl⟩))
     · intro i hi
       change joinVec S S (Fin.natAdd n i)=true at hi
       rw[joinVec_right] at hi
       exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,hi⟩,rfl⟩))
   · intro h
     apply List.mem_filter.mpr
     refine ⟨List.mem_finRange _,?_⟩
     cases List.mem_append.mp h with
     | inl h=>
       obtain ⟨i,hi,rfl⟩:=List.mem_map.mp h
       change joinVec S S (Fin.castAdd n i)=true
       rw[joinVec_left];exact (List.mem_filter.mp hi).2
     | inr h=>
       obtain ⟨i,hi,rfl⟩:=List.mem_map.mp h
       change joinVec S S (Fin.natAdd n i)=true
       rw[joinVec_right];exact (List.mem_filter.mp hi).2
 have hlen:=hperm.length_eq
 rw[List.length_append,List.length_map,List.length_map] at hlen
 omega
theorem packed_entropy_eq {n:Nat}(U V:Label n→Prop)(S:Mask n):
 entropyRank (PackedCSS U V) (packMask S)=cssEntropyRank U V S:=by
 unfold entropyRank cssEntropyRank
 rw[packMask_count,packed_rank_on];omega
section Field
variable {F:Type}[Field F]
theorem packed_phase_law {n:Nat}(U V:Label n→Prop)(hOrth:∀u v,U u→V v→pairing u v=false):
 PhaseLaw (PackedCSS U V) (fun _=>(1:F)):=by
 refine ⟨rfl,?_⟩
 rintro u v ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
 rw[pack_cross_dot,pairing_symm p.2 q.1,hOrth q.1 p.2 hq.1 hp.2]
 unfold signF;grind
theorem actual_CSS_state_flat {n:Nat}(U V:Label n→Prop)(S:Mask n)(hU:Subspace U)(hV:Subspace V)
 (hOrth:∀u v,U u→V v→pairing u v=false)(h2:(2:F)≠0):
 (∀ψ x,densityAction (PackedCSS U V) (packMask S) (fun _=>(1:F))
      (densityAction (PackedCSS U V) (packMask S) (fun _=>(1:F)) ψ) x=
    (1/(2:F)^entropyBits (PackedCSS U V) (packMask S))*densityAction (PackedCSS U V) (packMask S) (fun _=>(1:F)) ψ x)∧
 (sumOn (listSupportedVec (packMask S)) (fun x=>densityMatrix (PackedCSS U V) (packMask S) (fun _=>(1:F)) x x)=1)∧
 (cssEntropyRank U V S=(entropyBits (PackedCSS U V) (packMask S):Int)):=by
 have hL:=packed_subspace U V hU hV
 have hI:=packed_isotropic U V hOrth
 have hφ:=packed_phase_law (F:=F) U V hOrth
 refine ⟨?_,density_trace_one _ _ hL _ hφ h2,?_⟩
 · intro ψ x
   rw[density_square _ _ hL _ hφ,density_flat_scale _ _ hL hI h2]
 · rw[←packed_entropy_eq]
   exact entropy_rank_eq_bits _ _ hL hI
#print axioms actual_CSS_state_flat
end Field
end R04PackedCSS

