
import R04KingPawn
namespace R04Reindex
open SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04ClassicalSecret R04KingPawn
set_option maxHeartbeats 1500000
def Injective {m n:Nat}(e:Fin m→Fin n):Prop:=∀i j,e i=e j→i=j
noncomputable def liftMask {m n:Nat}(e:Fin m→Fin n)(S:Mask m):Mask n:=
 open Classical in fun j=>decide (∃i:Fin m,S i=true∧e i=j)
noncomputable def indexRange {m n:Nat}(e:Fin m→Fin n):Mask n:=liftMask e fullMask
def pull {m n:Nat}(e:Fin m→Fin n)(x:Label n):Label m:=(fun i=>x.1 (e i),fun i=>x.2 (e i))
noncomputable def push {m n:Nat}(e:Fin m→Fin n)(u:Label m):Label n:=
 open Classical in
 (fun j=>if h:∃i,e i=j then u.1 (Classical.choose h) else false,
  fun j=>if h:∃i,e i=j then u.2 (Classical.choose h) else false)
theorem liftMask_spec {m n:Nat}(e:Fin m→Fin n)(S:Mask m)(j:Fin n):liftMask e S j=true↔∃i,S i=true∧e i=j:=by
 classical
 unfold liftMask
 simp
theorem liftMask_at {m n:Nat}(e:Fin m→Fin n)(he:Injective e)(S:Mask m)(i:Fin m):liftMask e S (e i)=S i:=by
 cases h:S i
 · cases hh:liftMask e S (e i)
   · rfl
   · obtain ⟨j,hj,hje⟩:=(liftMask_spec e S (e i)).mp hh
     have hji:=he j i hje
     subst j;rw[h] at hj;contradiction
 · exact (liftMask_spec e S (e i)).mpr ⟨i,h,rfl⟩
theorem liftMask_subrange {m n:Nat}(e:Fin m→Fin n)(S:Mask m):Submask (liftMask e S) (indexRange e):=by
 intro j hj
 obtain ⟨i,hi,he⟩:=(liftMask_spec e S j).mp hj
 exact (liftMask_spec e fullMask j).mpr ⟨i,rfl,he⟩
theorem liftMask_comp_partition {m n:Nat}(e:Fin m→Fin n)(he:Injective e)(S:Mask m):
 unionMask (liftMask e S) (liftMask e (compMask S))=indexRange e ∧
 Disjoint (liftMask e S) (liftMask e (compMask S)):=by
 constructor
 · funext j
   cases h:indexRange e j
   · have h1:liftMask e S j=false:=by
       cases hh:liftMask e S j
       · rfl
       · have hR:=liftMask_subrange e S j hh;rw[h] at hR;contradiction
     have h2:liftMask e (compMask S) j=false:=by
       cases hh:liftMask e (compMask S) j
       · rfl
       · have hR:=liftMask_subrange e (compMask S) j hh;rw[h] at hR;contradiction
     unfold unionMask;rw[h1,h2];rfl
   · obtain ⟨i,_,rfl⟩:=(liftMask_spec e fullMask j).mp h
     unfold unionMask
     rw[liftMask_at e he S i,liftMask_at e he (compMask S) i]
     unfold compMask
     cases S i <;> rfl
 · intro j hj
   obtain ⟨i,hi,rfl⟩:=(liftMask_spec e S j).mp hj
   rw[liftMask_at e he (compMask S) i]
   unfold compMask;rw[hi];rfl
theorem pull_add {m n:Nat}(e:Fin m→Fin n)(x y:Label n):pull e (add x y)=add (pull e x) (pull e y):=rfl
theorem pull_zero {m n:Nat}(e:Fin m→Fin n):pull e zero=zero:=rfl
theorem pull_push {m n:Nat}(e:Fin m→Fin n)(he:Injective e)(u:Label m):pull e (push e u)=u:=by
 classical
 apply label_ext
 · intro i
   dsimp only [pull,push]
   have h:∃j,e j=e i:=⟨i,rfl⟩
   rw[dif_pos h]
   have hh:=he _ _ (Classical.choose_spec h)
   rw[hh]
 · intro i
   dsimp only [pull,push]
   have h:∃j,e j=e i:=⟨i,rfl⟩
   rw[dif_pos h]
   have hh:=he _ _ (Classical.choose_spec h)
   rw[hh]
theorem pull_injective_on_range {m n:Nat}(e:Fin m→Fin n)(x y:Label n)
 (hx:Supported (indexRange e) x)(hy:Supported (indexRange e) y)(h:pull e x=pull e y):x=y:=by
 classical
 apply label_ext
 · intro j
   by_cases hj:∃i:Fin m,e i=j
   · obtain ⟨i,rfl⟩:=hj;exact congrArg (fun u:Label m=>u.1 i) h
   · have hh:indexRange e j=false:=by
       cases hR:indexRange e j
       · rfl
       · obtain ⟨i,_,hi⟩:=(liftMask_spec e fullMask j).mp hR;exact False.elim (hj ⟨i,hi⟩)
     rw[(hx j hh).1,(hy j hh).1]
 · intro j
   by_cases hj:∃i:Fin m,e i=j
   · obtain ⟨i,rfl⟩:=hj;exact congrArg (fun u:Label m=>u.2 i) h
   · have hh:indexRange e j=false:=by
       cases hR:indexRange e j
       · rfl
       · obtain ⟨i,_,hi⟩:=(liftMask_spec e fullMask j).mp hR;exact False.elim (hj ⟨i,hi⟩)
     rw[(hx j hh).2,(hy j hh).2]
theorem pull_supported {m n:Nat}(e:Fin m→Fin n)(he:Injective e)(S:Mask m)(x:Label n)
 (hx:Supported (liftMask e S) x):Supported S (pull e x):=by
 intro i hi
 have hh:liftMask e S (e i)=false:=by rw[liftMask_at e he S i,hi]
 exact hx (e i) hh
theorem supported_from_pull {m n:Nat}(e:Fin m→Fin n)(he:Injective e)(S:Mask m)(x:Label n)
 (hx:Supported (indexRange e) x)(hy:Supported S (pull e x)):Supported (liftMask e S) x:=by
 intro j hj
 cases hR:indexRange e j
 · exact hx j hR
 · obtain ⟨i,_,rfl⟩:=(liftMask_spec e fullMask j).mp hR
   have hS:S i=false:=by rw[←liftMask_at e he S i];exact hj
   exact hy i hS
theorem liftMask_count {m n:Nat}(e:Fin m→Fin n)(he:Injective e)(S:Mask m):maskCount (liftMask e S)=maskCount S:=by
 unfold maskCount
 rw[←List.length_map e]
 apply enum_length_eq
 · exact List.Pairwise.filter _ (List.nodup_finRange n)
 · apply nodup_map_of_injective _ _ (List.Pairwise.filter _ (List.nodup_finRange m))
   intro i j _ _ h;exact he i j h
 · intro j;rw[List.mem_filter,List.mem_map,liftMask_spec]
   constructor
   · rintro ⟨_,i,hi,hij⟩;exact ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,hi⟩,hij⟩
   · rintro ⟨i,hi,hij⟩;exact ⟨List.mem_finRange j,⟨i,(List.mem_filter.mp hi).2,hij⟩⟩
theorem parity_perm {α:Type}(l m:List α)(h:l.Perm m)(f:α→Bool):parityOn l f=parityOn m f:=by
 induction h with
 | nil=>rfl
 | cons a _ ih=>simp only[parityOn,ih]
 | swap a b l=>
   simp only[parityOn]
   cases f a <;> cases f b <;> cases parityOn l f <;> rfl
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
theorem parity_map {α β:Type}(l:List α)(e:α→β)(f:β→Bool):parityOn (l.map e) f=parityOn l (f∘e):=by
 induction l with
 | nil=>rfl
 | cons a l ih=>simp only[List.map_cons,parityOn,ih,Function.comp_apply]
theorem parity_filter_support {α:Type}(l:List α)(S f:α→Bool)(h:∀i,S i=false→f i=false):
 parityOn (l.filter S) f=parityOn l f:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>
   simp only[List.filter_cons,parityOn]
   cases hs:S a
   · have hf:=h a hs
     simp [hf,ih]
   · simp[parityOn,ih]
theorem pairing_pull {m n:Nat}(e:Fin m→Fin n)(he:Injective e)(x y:Label n)
 (hx:Supported (indexRange e) x):pairing (pull e x) (pull e y)=pairing x y:=by
 let f:=fun j:Fin n=>(x.1 j && y.2 j) !=(x.2 j && y.1 j)
 have hperm:((List.finRange m).map e).Perm ((List.finRange n).filter (indexRange e)):=by
   apply (List.perm_ext_iff_of_nodup (nodup_map_of_injective _ _ (List.nodup_finRange m) (fun i j _ _ h=>he i j h)) (List.Pairwise.filter _ (List.nodup_finRange n))).mpr
   intro j;rw[List.mem_map,List.mem_filter]
   constructor
   · rintro ⟨i,_,rfl⟩;exact ⟨List.mem_finRange _,(liftMask_spec e fullMask _).mpr ⟨i,rfl,rfl⟩⟩
   · intro hj
     obtain ⟨i,_,hi⟩:=(liftMask_spec e fullMask j).mp hj.2
     exact ⟨i,List.mem_finRange i,hi⟩
 have h1:parityOn ((List.finRange m).map e) f=parityOn ((List.finRange n).filter (indexRange e)) f:=parity_perm _ _ hperm f
 rw[parity_map] at h1
 have h2:parityOn ((List.finRange n).filter (indexRange e)) f=parityOn (List.finRange n) f:=by
   apply parity_filter_support
   intro j hj
   obtain ⟨h3,h4⟩:=hx j hj
   unfold f;rw[h3,h4];rfl
 exact h1.trans h2
def pullSpace {m n:Nat}(e:Fin m→Fin n)(P:Label n→Prop)(u:Label m):Prop:=∃x,P x∧pull e x=u
theorem pullSpace_subspace {m n:Nat}(e:Fin m→Fin n)(P:Label n→Prop)(hP:Subspace P):Subspace (pullSpace e P):=by
 refine ⟨⟨zero,hP.1,pull_zero e⟩,?_⟩
 rintro u v ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
 exact ⟨add x y,hP.2 x y hx hy,pull_add e x y⟩
theorem pullSpace_orthogonal {m n:Nat}(e:Fin m→Fin n)(he:Injective e)(P Q:Label n→Prop)
 (hP:∀x,P x→Supported (indexRange e) x)(hOrth:∀x y,P x→Q y→pairing x y=false)
 (u v:Label m)(hu:pullSpace e P u)(hv:pullSpace e Q v):pairing u v=false:=by
 obtain ⟨x,hx,rfl⟩:=hu
 obtain ⟨y,hy,rfl⟩:=hv
 rw[pairing_pull e he x y (hP x hx)]
 exact hOrth x y hx hy
theorem pullSpace_on_card {m n:Nat}(e:Fin m→Fin n)(he:Injective e)(P:Label n→Prop)
 (hP:∀x,P x→Supported (indexRange e) x)(S:Mask m):
 card (On P (liftMask e S))=card (On (pullSpace e P) S):=by
 apply card_bijection _ _ (pull e)
 · intro x y hx hy h
   exact pull_injective_on_range e x y (hP x hx.1) (hP y hy.1) h
 · intro u
   constructor
   · rintro ⟨⟨x,hx,hxu⟩,hu⟩
     exact ⟨x,⟨hx,supported_from_pull e he S x (hP x hx) (hxu.symm ▸ hu)⟩,hxu⟩
   · rintro ⟨x,hx,rfl⟩
     exact ⟨⟨x,hx.1,rfl⟩,pull_supported e he S x hx.2⟩
theorem pullSpace_on_rank {m n:Nat}(e:Fin m→Fin n)(he:Injective e)(P:Label n→Prop)
 (hP:∀x,P x→Supported (indexRange e) x)(S:Mask m):
 rank (On P (liftMask e S))=rank (On (pullSpace e P) S):=by
 unfold rank;rw[pullSpace_on_card e he P hP S]
theorem cssEntropy_reindex {m n:Nat}(e:Fin m→Fin n)(he:Injective e)(P Q:Label n→Prop)
 (hP:Subspace P)(hQ:Subspace Q)
 (hp:∀x,P x→Supported (indexRange e) x)(hq:∀x,Q x→Supported (indexRange e) x)(S:Mask m):
 cssEntropyRank P Q (liftMask e S)=cssEntropyRank (pullSpace e P) (pullSpace e Q) S:=by
 unfold cssEntropyRank
 rw[liftMask_count e he S,cssOn_rank P Q _ hP hQ,
   cssOn_rank _ _ S (pullSpace_subspace e P hP) (pullSpace_subspace e Q hQ),
   pullSpace_on_rank e he P hp S,pullSpace_on_rank e he Q hq S]
noncomputable def conditionalPairContrast {n:Nat}(L:Label n→Prop)(F G S T:Mask n):Int:=
 (conditionalRankEntropy L S F-conditionalRankEntropy L T F)+
 (conditionalRankEntropy L S G-conditionalRankEntropy L T G)
noncomputable def localRankNumerator {n:Nat}(L:Label n→Prop)(e:Fin 6→Fin n)(F G:Mask n):Int:=
 (goodPatterns.map (fun S=>conditionalPairContrast L F G (liftMask e S) (liftMask e (compMask S)))).sum+
 14*conditionalPairContrast L F G (liftMask e emptyMask) (liftMask e (compMask emptyMask))
theorem local_actual_css_contrast {n:Nat}(L:Label n→Prop)(e:Fin 6→Fin n)(he:Injective e)(F G:Mask n)
 (hL:Subspace L)(hAF:Disjoint (indexRange e) F)(hAG:Disjoint (indexRange e) G)(S:Mask 6):
 conditionalPairContrast L F G (liftMask e S) (liftMask e (compMask S))=
 cssEntropyRank (pullSpace e (Projected L (indexRange e) F)) (pullSpace e (Projected L (indexRange e) G)) S-
 cssEntropyRank (pullSpace e (Projected L (indexRange e) F)) (pullSpace e (Projected L (indexRange e) G)) (compMask S):=by
 let P:=Projected L (indexRange e) F
 let Q:=Projected L (indexRange e) G
 have hS:=doubled_css_entropy_rank_compression L (indexRange e) F G (liftMask e S) hL (liftMask_subrange e S) hAF hAG
 have hT:=doubled_css_entropy_rank_compression L (indexRange e) F G (liftMask e (compMask S)) hL (liftMask_subrange e (compMask S)) hAF hAG
 change conditionalRankEntropy L (liftMask e S) F+conditionalRankEntropy L (liftMask e S) G=cssEntropyRank P Q (liftMask e S) at hS
 change conditionalRankEntropy L (liftMask e (compMask S)) F+conditionalRankEntropy L (liftMask e (compMask S)) G=cssEntropyRank P Q (liftMask e (compMask S)) at hT
 have hps:=projected_subspace L (indexRange e) F hL
 have hqs:=projected_subspace L (indexRange e) G hL
 have hp:=projected_supported L (indexRange e) F
 have hq:=projected_supported L (indexRange e) G
 rw[cssEntropy_reindex e he P Q hps hqs hp hq S] at hS
 rw[cssEntropy_reindex e he P Q hps hqs hp hq (compMask S)] at hT
 unfold conditionalPairContrast
 dsimp [P,Q] at hS hT
 omega
theorem local_rank_numerator_nonpositive {n:Nat}(L:Label n→Prop)(e:Fin 6→Fin n)(he:Injective e)(F G:Mask n)
 (hL:Subspace L)(hIso:Isotropic L)(hAF:Disjoint (indexRange e) F)(hAG:Disjoint (indexRange e) G)(hFG:Disjoint F G):
 localRankNumerator L e F G≤0:=by
 let P:=Projected L (indexRange e) F
 let Q:=Projected L (indexRange e) G
 let U:=pullSpace e P
 let V:=pullSpace e Q
 have hU:Subspace U:=pullSpace_subspace e P (projected_subspace L (indexRange e) F hL)
 have hV:Subspace V:=pullSpace_subspace e Q (projected_subspace L (indexRange e) G hL)
 have hOrth:∀u v,U u→V v→pairing u v=false:=pullSpace_orthogonal e he P Q (projected_supported L (indexRange e) F) (projected_orthogonal L (indexRange e) F G hIso hFG)
 have h:=css_router_rank_nonpositive U V hU hV hOrth
 unfold localRankNumerator
 have hm:goodPatterns.map (fun S=>conditionalPairContrast L F G (liftMask e S) (liftMask e (compMask S)))=
   goodPatterns.map (fun S=>cssEntropyRank U V S-cssEntropyRank U V (compMask S)):=by
   apply List.map_congr_left
   intro S _
   exact local_actual_css_contrast L e he F G hL hAF hAG S
 rw[hm,local_actual_css_contrast L e he F G hL hAF hAG emptyMask]
 exact h
#print axioms local_rank_numerator_nonpositive
end R04Reindex

