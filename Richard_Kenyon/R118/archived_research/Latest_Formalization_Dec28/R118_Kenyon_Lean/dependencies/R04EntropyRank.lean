
import R04OrthogonalRank
namespace R04EntropyRank
open SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank
set_option maxHeartbeats 1000000
theorem mask_union_count_on_list {n:Nat}(S F:Mask n)(h:Disjoint S F)(l:List (Fin n)):
 (l.filter (unionMask S F)).length=(l.filter S).length+(l.filter F).length:=by
 induction l with
 | nil=>rfl
 | cons i l ih=>
   simp only[List.filter_cons]
   unfold unionMask at ih ⊢
   have hh:=h i
   cases hS:S i <;> cases hF:F i <;> simp_all <;> omega
theorem mask_union_count {n:Nat}(S F:Mask n)(h:Disjoint S F):
 maskCount (unionMask S F)=maskCount S+maskCount F:=mask_union_count_on_list S F h _
theorem submask_disjoint {n:Nat}(S A F:Mask n)(hSA:Submask S A)(hAF:Disjoint A F):Disjoint S F:=
 fun i hi=>hAF i (hSA i hi)
def compMask {n:Nat}(S:Mask n):Mask n:=fun i=> !(S i)
def fullMask {n:Nat}:Mask n:=fun _=>true
theorem comp_disjoint {n:Nat}(S:Mask n):Disjoint S (compMask S):=by intro i hi;simp[compMask,hi]
theorem union_comp_full {n:Nat}(S:Mask n):unionMask S (compMask S)=fullMask:=by
 funext i;unfold unionMask compMask fullMask;cases S i <;> rfl
theorem full_support {n:Nat}(u:Label n):Supported fullMask u:=by intro i hi;contradiction
theorem rank_on_full {n:Nat}(L:Label n→Prop):rank (On L fullMask)=rank L:=by
 unfold rank
 rw[card_eq _ _ (fun u=>⟨fun h=>h.1,fun h=>⟨h,full_support u⟩⟩)]
theorem mask_count_full (n:Nat):maskCount (fullMask (n:=n))=n:=by
 unfold maskCount fullMask
 have he:((List.finRange n).filter (fun _=>true))=List.finRange n:=(List.filter_eq_self).mpr (fun _ _=>rfl)
 rw[he,List.length_finRange]
theorem mask_count_comp {n:Nat}(S:Mask n):maskCount S+maskCount (compMask S)=n:=by
 have h:=mask_union_count S (compMask S) (comp_disjoint S)
 rw[union_comp_full,mask_count_full] at h
 exact h.symm
theorem rank_on_isotropic_bound {n:Nat}(L:Label n→Prop)(S:Mask n)(hL:Subspace L)(hIso:Isotropic L):
 rank (On L S)≤maskCount S:=isotropic_rank_bound _ _ (on_subspace L S hL)
 (fun x y hx hy=>hIso x y hx.1 hy.1) (fun _ hu=>hu.2)
noncomputable def entropyRank {n:Nat}(L:Label n→Prop)(S:Mask n):Int:=(maskCount S:Int)-(rank (On L S):Int)
noncomputable def conditionalRankEntropy {n:Nat}(L:Label n→Prop)(S F:Mask n):Int:=
 entropyRank L (unionMask S F)-entropyRank L F
theorem entropyRank_nonnegative {n:Nat}(L:Label n→Prop)(S:Mask n)(hL:Subspace L)(hIso:Isotropic L):0≤entropyRank L S:=by
 unfold entropyRank
 have h:=rank_on_isotropic_bound L S hL hIso;omega
theorem conditional_rank_entropy_projection {n:Nat}(L:Label n→Prop)(A F S:Mask n)(hSA:Submask S A)(hAF:Disjoint A F)(hL:Subspace L):
 conditionalRankEntropy L S F=(maskCount S:Int)-(rank (On (Projected L A F) S):Int):=by
 unfold conditionalRankEntropy entropyRank
 rw[mask_union_count S F (submask_disjoint S A F hSA hAF),rank_projection L A F S hSA hAF hL]
 omega
def allCSS (n:Nat):List (CSSLabel n):=cross (allLabel n) (allLabel n)
theorem allCSS_mem {n:Nat}(p:CSSLabel n):p∈allCSS n:=(cross_mem _ _ _).mpr ⟨allLabel_mem p.1,allLabel_mem p.2⟩
theorem allCSS_nodup (n:Nat):(allCSS n).Nodup:=cross_nodup _ _ (allLabel_nodup n) (allLabel_nodup n)
noncomputable def cssElems {n:Nat}(P:CSSLabel n→Prop):List (CSSLabel n):=
 open Classical in (allCSS n).filter (fun p=>decide (P p))
noncomputable def cssCard {n:Nat}(P:CSSLabel n→Prop):Nat:=(cssElems P).length
noncomputable def cssRank {n:Nat}(P:CSSLabel n→Prop):Nat:=(cssCard P).log2
theorem mem_cssElems {n:Nat}(P:CSSLabel n→Prop)(p:CSSLabel n):p∈cssElems P↔P p:=by
 classical
 unfold cssElems
 simp only[List.mem_filter,decide_eq_true_eq]
 exact ⟨fun h=>h.2,fun h=>⟨allCSS_mem p,h⟩⟩
theorem cssElems_nodup {n:Nat}(P:CSSLabel n→Prop):(cssElems P).Nodup:=by
 classical
 unfold cssElems
 exact List.Pairwise.filter _ (allCSS_nodup n)
theorem cssProduct_card {n:Nat}(U V:Label n→Prop):cssCard (CSSProduct U V)=card U*card V:=by
 unfold cssCard card
 rw[←cross_length]
 apply enum_length_eq _ _ (cssElems_nodup _) (cross_nodup _ _ (elems_nodup U) (elems_nodup V))
 intro p
 rw[mem_cssElems,cross_mem,mem_elems,mem_elems]
 rfl
theorem cssOn_card {n:Nat}(U V:Label n→Prop)(S:Mask n):
 cssCard (fun p=>CSSProduct U V p∧cssSupported S p)=card (On U S)*card (On V S):=by
 unfold cssCard card
 rw[←cross_length]
 apply enum_length_eq _ _ (cssElems_nodup _) (cross_nodup _ _ (elems_nodup _) (elems_nodup _))
 intro p
 rw[mem_cssElems,cross_mem,mem_elems,mem_elems]
 unfold CSSProduct cssSupported On
 constructor
 · rintro ⟨⟨hu,hv⟩,⟨hsu,hsv⟩⟩;exact ⟨⟨hu,hsu⟩,⟨hv,hsv⟩⟩
 · rintro ⟨⟨hu,hsu⟩,⟨hv,hsv⟩⟩;exact ⟨⟨hu,hv⟩,⟨hsu,hsv⟩⟩
theorem cssOn_rank {n:Nat}(U V:Label n→Prop)(S:Mask n)(hU:Subspace U)(hV:Subspace V):
 cssRank (fun p=>CSSProduct U V p∧cssSupported S p)=rank (On U S)+rank (On V S):=by
 unfold cssRank
 rw[cssOn_card,card_eq_pow_rank _ (on_subspace U S hU),card_eq_pow_rank _ (on_subspace V S hV),←Nat.pow_add,Nat.log2_two_pow]
theorem cssProduct_rank {n:Nat}(U V:Label n→Prop)(hU:Subspace U)(hV:Subspace V):
 cssRank (CSSProduct U V)=rank U+rank V:=by
 unfold cssRank
 rw[cssProduct_card,card_eq_pow_rank U hU,card_eq_pow_rank V hV,←Nat.pow_add,Nat.log2_two_pow]
theorem cssOn_rank_bound {n:Nat}(U V:Label n→Prop)(S:Mask n)(hU:Subspace U)(hV:Subspace V)
 (hOrth:∀u v,U u→V v→pairing u v=false):
 cssRank (fun p=>CSSProduct U V p∧cssSupported S p)≤2*maskCount S:=by
 have hA:=orthogonal_rank (On U S) S (on_subspace U S hU) (fun u hu=>hu.2)
 have hB:=rank_mono (On V S) (annihilator (On U S) S) (on_subspace V S hV) (annihilator_subspace (On U S) S)
   (fun v hv=>⟨hv.2,fun u hu=>hOrth u v hu.1 hv.1⟩)
 rw[cssOn_rank U V S hU hV]
 omega
noncomputable def cssEntropyRank {n:Nat}(U V:Label n→Prop)(S:Mask n):Int:=
 2*(maskCount S:Int)-(cssRank (fun p=>CSSProduct U V p∧cssSupported S p):Int)
theorem css_entropy_nonnegative {n:Nat}(U V:Label n→Prop)(S:Mask n)(hU:Subspace U)(hV:Subspace V)
 (hOrth:∀u v,U u→V v→pairing u v=false):0≤cssEntropyRank U V S:=by
 unfold cssEntropyRank
 have h:=cssOn_rank_bound U V S hU hV hOrth
 omega
theorem doubled_css_entropy_rank_compression {n:Nat}(L:Label n→Prop)(A F G S:Mask n)
 (hL:Subspace L)(hSA:Submask S A)(hAF:Disjoint A F)(hAG:Disjoint A G):
 conditionalRankEntropy L S F+conditionalRankEntropy L S G=
 cssEntropyRank (Projected L A F) (Projected L A G) S:=by
 rw[conditional_rank_entropy_projection L A F S hSA hAF hL,
    conditional_rank_entropy_projection L A G S hSA hAG hL]
 unfold cssEntropyRank
 rw[cssOn_rank _ _ S (projected_subspace L A F hL) (projected_subspace L A G hL)]
 omega
theorem doubled_css_actual_valid_and_entropy {n:Nat}(L:Label n→Prop)(A F G:Mask n)(hL:Subspace L)
 (hIso:Isotropic L)(hAF:Disjoint A F)(hAG:Disjoint A G)(hFG:Disjoint F G):
 (∀p q,CSSProduct (Projected L A F) (Projected L A G) p→CSSProduct (Projected L A F) (Projected L A G) q→
 parityOn (List.finRange n) (physicalLocalPairing p q)=false) ∧
 (∀S,Submask S A→ conditionalRankEntropy L S F+conditionalRankEntropy L S G=
 cssEntropyRank (Projected L A F) (Projected L A G) S)∧
 (∀S,0≤cssEntropyRank (Projected L A F) (Projected L A G) S):=by
 exact ⟨fun p q hp hq=>css_from_disjoint_projection L A F G hIso hFG p q hp hq,
   fun S hSA=>doubled_css_entropy_rank_compression L A F G S hL hSA hAF hAG,
   fun S=>css_entropy_nonnegative _ _ S (projected_subspace L A F hL) (projected_subspace L A G hL) (projected_orthogonal L A F G hIso hFG)⟩
#print axioms doubled_css_actual_valid_and_entropy
#print axioms rank_on_isotropic_bound
end R04EntropyRank

