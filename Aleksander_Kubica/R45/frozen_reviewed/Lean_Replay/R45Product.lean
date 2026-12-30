import R45HermitianSign
import R04ActualRouting
import R04FlaggedEntropy
namespace R45Product
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04PauliOperator R45NormalForm R45Bell R45BellProjector R45AxisFourier R45MomentAssembly R45HermitianSign
theorem restrict_disjoint_zero {n:Nat}(S T:Mask n)(h:Disjoint S T)(u:Label n)(hu:Supported T u):
 restrict S u=zero:=by
 apply label_ext <;> intro i <;> unfold restrict
 · change (S i&&u.1 i)=false
   cases hs:S i
   · rfl
   · rw[(hu i (h i hs)).1];rfl
 · change (S i&&u.2 i)=false
   cases hs:S i
   · rfl
   · rw[(hu i (h i hs)).2];rfl
theorem disjoint_sym {n:Nat}(S T:Mask n)(h:Disjoint S T):Disjoint T S:=by
 intro i ht;cases hs:S i
 · rfl
 · have he:=h i hs;rw[ht] at he;contradiction
theorem disjoint_pairing_zero {n:Nat}(S T:Mask n)(h:Disjoint S T)(u v:Label n)(hu:Supported S u)(hv:Supported T v):
 pairing u v=false:=by
 unfold pairing pairingOn
 have he:(fun i:Fin n=>((u.1 i&&v.2 i)!=(u.2 i&&v.1 i)))=(fun _=>false):=by
   funext i
   cases hs:S i
   · rw[(hu i hs).1,(hu i hs).2];rfl
   · rw[(hv i (h i hs)).1,(hv i (h i hs)).2];cases u.1 i <;> cases u.2 i <;> rfl
 rw[he,parity_false]
theorem disjoint_dot_zero {n:Nat}(S T:Mask n)(h:Disjoint S T)(u v:Label n)(hu:Supported S u)(hv:Supported T v):
 dotBit u.2 v.1=false:=dotBit_disjoint S T h u.2 v.1 (fun i hi=>(hu i hi).2) (fun i hi=>(hv i hi).1)
def ProductL (P Q:Label n→Prop)(w:Label n):Prop:=∃u v,P u∧Q v∧w=add u v
theorem product_subspace {n:Nat}(P Q:Label n→Prop)(hp:Subspace P)(hq:Subspace Q):Subspace (ProductL P Q):=by
 constructor
 · exact ⟨zero,zero,hp.1,hq.1,(add_zero zero).symm⟩
 · intro w z hw hz
   obtain ⟨u,v,hu,hv,rfl⟩:=hw
   obtain ⟨u',v',hu',hv',rfl⟩:=hz
   refine ⟨add u u',add v v',hp.2 _ _ hu hu',hq.2 _ _ hv hv',?_⟩
   rw[add_assoc u v (add u' v'),←add_assoc v u' v',add_comm v u',add_assoc u' v v',←add_assoc u u' (add v v')]
theorem product_support {n:Nat}(P Q:Label n→Prop)(S T:Mask n)
 (hp:∀u,P u→Supported S u)(hq:∀v,Q v→Supported T v)(w:Label n)(hw:ProductL P Q w):
 Supported (unionMask S T) w:=by
 obtain ⟨u,v,hu,hv,rfl⟩:=hw
 exact supported_add _ _ _ (support_mono (union_submask_left S T) u (hp _ hu))
   (support_mono (union_submask_right S T) v (hq _ hv))
theorem product_restrict {n:Nat}(P Q:Label n→Prop)(S T:Mask n)(h:Disjoint S T)
 (hp:∀u,P u→Supported S u)(hq:∀v,Q v→Supported T v)(u v:Label n)(hu:P u)(hv:Q v):
 restrict S (add u v)=u∧restrict T (add u v)=v:=by
 constructor
 · rw[restrict_add,restrict_fixed S u (hp _ hu),restrict_disjoint_zero S T h v (hq _ hv),add_zero]
 · rw[restrict_add,restrict_disjoint_zero T S (disjoint_sym S T h) u (hp _ hu),restrict_fixed T v (hq _ hv),zero_add]
theorem product_restriction_membership {n:Nat}(P Q:Label n→Prop)(S T:Mask n)(h:Disjoint S T)
 (hp:∀u,P u→Supported S u)(hq:∀v,Q v→Supported T v)(w:Label n)(hw:ProductL P Q w):
 P (restrict S w)∧Q (restrict T w)∧w=add (restrict S w) (restrict T w):=by
 obtain ⟨u,v,hu,hv,rfl⟩:=hw
 have hh:=product_restrict P Q S T h hp hq u v hu hv
 rw[hh.1,hh.2];exact ⟨hu,hv,rfl⟩
theorem product_isotropic {n:Nat}(P Q:Label n→Prop)(S T:Mask n)(h:Disjoint S T)(hi:Isotropic P)(hj:Isotropic Q)
 (hp:∀u,P u→Supported S u)(hq:∀v,Q v→Supported T v):Isotropic (ProductL P Q):=by
 intro w z hw hz
 obtain ⟨u,v,hu,hv,rfl⟩:=hw
 obtain ⟨u',v',hu',hv',rfl⟩:=hz
 rw[pairing_add_left,pairing_symm u (add u' v'),pairing_add_left,pairing_symm v (add u' v'),pairing_add_left]
 rw[hi u' u hu' hu,hj v' v hv' hv,disjoint_pairing_zero T S (disjoint_sym S T h) v' u (hq v' hv') (hp u hu),
 disjoint_pairing_zero S T h u' v (hp u' hu') (hq v hv)]
 rfl
theorem product_elems_perm {n:Nat}(P Q:Label n→Prop)(S T:Mask n)(h:Disjoint S T)
 (hp:∀u,P u→Supported S u)(hq:∀v,Q v→Supported T v):
 (elems (ProductL P Q)).Perm ((elems P).flatMap (fun u=>(elems Q).map (fun v=>add u v))):=by
 classical
 let L:List (Label n):=(elems P).flatMap (fun u=>(elems Q).map (fun v=>add u v))
 have hmem:∀w,w∈L↔ProductL P Q w:=by
   intro w
   unfold L
   rw[List.mem_flatMap]
   constructor
   · rintro ⟨u,hu,hv⟩
     obtain ⟨v,hv,he⟩:=List.mem_map.mp hv
     exact ⟨u,v,(mem_elems _ _).mp hu,(mem_elems _ _).mp hv,he.symm⟩
   · rintro ⟨u,v,hu,hv,rfl⟩
     exact ⟨u,(mem_elems _ _).mpr hu,List.mem_map.mpr ⟨v,(mem_elems _ _).mpr hv,rfl⟩⟩
 have hn:L.Nodup:=by
   unfold L
   apply nodup_flatMap_of_disjoint _ _ (elems_nodup P)
   · intro u hu
     apply nodup_map_of_injective _ _ (elems_nodup Q)
     intro v w hv hw he
     exact add_left_cancel u v w he
   · intro u v hu hv hne
     intro w hw1 hw2
     obtain ⟨x,hx,hxw⟩:=List.mem_map.mp hw1
     obtain ⟨y,hy,hyw⟩:=List.mem_map.mp hw2
     have he:=congrArg (restrict S) (hxw.trans hyw.symm)
     rw[(product_restrict P Q S T h hp hq u x ((mem_elems _ _).mp hu) ((mem_elems _ _).mp hx)).1,
       (product_restrict P Q S T h hp hq v y ((mem_elems _ _).mp hv) ((mem_elems _ _).mp hy)).1] at he
     exact hne he
 have hperm:(elems (ProductL P Q)).Perm L:=(List.perm_ext_iff_of_nodup (elems_nodup _) hn).mpr (fun w=>by rw[mem_elems,hmem])
 exact hperm
theorem product_card {n:Nat}(P Q:Label n→Prop)(S T:Mask n)(h:Disjoint S T)
 (hp:∀u,P u→Supported S u)(hq:∀v,Q v→Supported T v):
 card (ProductL P Q)=card P*card Q:=by
 classical
 let L:List (Label n):=(elems P).flatMap (fun u=>(elems Q).map (fun v=>add u v))
 have hmem:∀w,w∈L↔ProductL P Q w:=by
   intro w
   unfold L
   rw[List.mem_flatMap]
   constructor
   · rintro ⟨u,hu,hv⟩
     obtain ⟨v,hv,he⟩:=List.mem_map.mp hv
     exact ⟨u,v,(mem_elems _ _).mp hu,(mem_elems _ _).mp hv,he.symm⟩
   · rintro ⟨u,v,hu,hv,rfl⟩
     exact ⟨u,(mem_elems _ _).mpr hu,List.mem_map.mpr ⟨v,(mem_elems _ _).mpr hv,rfl⟩⟩
 have hn:L.Nodup:=by
   unfold L
   apply nodup_flatMap_of_disjoint _ _ (elems_nodup P)
   · intro u hu
     apply nodup_map_of_injective _ _ (elems_nodup Q)
     intro v w hv hw he
     exact add_left_cancel u v w he
   · intro u v hu hv hne
     intro w hw1 hw2
     obtain ⟨x,hx,hxw⟩:=List.mem_map.mp hw1
     obtain ⟨y,hy,hyw⟩:=List.mem_map.mp hw2
     have he:=congrArg (restrict S) (hxw.trans hyw.symm)
     rw[(product_restrict P Q S T h hp hq u x ((mem_elems _ _).mp hu) ((mem_elems _ _).mp hx)).1,
       (product_restrict P Q S T h hp hq v y ((mem_elems _ _).mp hv) ((mem_elems _ _).mp hy)).1] at he
     exact hne he
 have hperm:(elems (ProductL P Q)).Perm L:=(List.perm_ext_iff_of_nodup (elems_nodup _) hn).mpr (fun w=>by rw[mem_elems,hmem])
 unfold card
 rw[hperm.length_eq]
 unfold L
 have hlen:∀xs:List (Label n),(xs.flatMap (fun u=>(elems Q).map (fun v=>add u v))).length=xs.length*(elems Q).length:=by
   intro xs;induction xs with
   | nil=>simp
   | cons u us ih=>rw[List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul];omega
 exact hlen _
theorem product_rank {n:Nat}(P Q:Label n→Prop)(S T:Mask n)(h:Disjoint S T)(hp:Subspace P)(hq:Subspace Q)
 (hs:∀u,P u→Supported S u)(ht:∀v,Q v→Supported T v):
 rank (ProductL P Q)=rank P+rank Q:=rank_mul P Q _ hp hq (product_subspace P Q hp hq) (product_card P Q S T h hs ht)
section Field
variable {F:Type}[Field F]
def productPhase (S T:Mask n)(φ χ:Label n→F)(w:Label n):F:=φ (restrict S w)*χ (restrict T w)
theorem product_phase_law {n:Nat}(P Q:Label n→Prop)(S T:Mask n)(h:Disjoint S T)
 (hp:∀u,P u→Supported S u)(hq:∀v,Q v→Supported T v)(φ χ:Label n→F)(hφ:PhaseLaw P φ)(hχ:PhaseLaw Q χ):
 PhaseLaw (ProductL P Q) (productPhase S T φ χ):=by
 constructor
 · unfold productPhase;rw[restrict_zero,restrict_zero,hφ.1,hχ.1];grind
 · intro w z hw hz
   obtain ⟨u,v,hu,hv,rfl⟩:=hw
   obtain ⟨u',v',hu',hv',rfl⟩:=hz
   have h1:=product_restrict P Q S T h hp hq u v hu hv
   have h2:=product_restrict P Q S T h hp hq u' v' hu' hv'
   unfold productPhase
   rw[restrict_add S (add u v) (add u' v'),restrict_add T (add u v) (add u' v'),h1.1,h1.2,h2.1,h2.2,hφ.2 u u' hu hu',hχ.2 v v' hv hv']
   change _=φ u*χ v*(φ u'*χ v')*signF (dotBit (vxor u.2 v.2) (vxor u'.1 v'.1))
   rw[dotBit_add_left,dotBit_add_right,dotBit_add_right,disjoint_dot_zero S T h u v' (hp u hu) (hq v' hv'),disjoint_dot_zero T S (disjoint_sym S T h) v u' (hq v hv) (hp u' hu')]
   have hb:((dotBit u.2 u'.1 != false) != (false != dotBit v.2 v'.1)) = (dotBit u.2 u'.1 != dotBit v.2 v'.1):=by cases dotBit u.2 u'.1 <;> cases dotBit v.2 v'.1 <;> rfl
   rw[hb,signF_xor]
   grind
end Field
theorem restrict_vec_partition {n:Nat}(S T:Mask n)(h:Disjoint S T)(x:Vec n)(hx:supportedVec (unionMask S T) x):
 vxor (vRestrict S x) (vRestrict T x)=x:=by
 funext i
 unfold vxor vRestrict
 cases hs:S i
 · cases ht:T i
   · have hz:=hx i (by unfold unionMask;rw[hs,ht];rfl)
     rw[hz];rfl
   · cases x i <;> rfl
 · rw[h i hs];cases x i <;> rfl
theorem restrict_vec_disjoint {n:Nat}(S T:Mask n)(h:Disjoint S T)(x:Vec n)(hx:supportedVec T x):
 vRestrict S x=zvec:=by
 funext i;unfold vRestrict;cases hs:S i
 · rfl
 · rw[hx i (h i hs)];rfl
theorem dot_restrict_left {n:Nat}(S:Mask n)(x y:Vec n)(hx:supportedVec S x):
 dotBit x (vRestrict S y)=dotBit x y:=by
 unfold dotBit
 apply congrArg (parityOn (List.finRange n))
 funext i;unfold vRestrict;cases hs:S i
 · rw[hx i hs];rfl
 · cases x i <;> cases y i <;> rfl
section Matrix
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
theorem product_matrix_entry {n:Nat}(S T:Mask n)(h:Disjoint S T)(u v:Label n)(hu:Supported S u)(hv:Supported T v)
 (x y:Vec n)(hx:supportedVec (unionMask S T) x)(hy:supportedVec (unionMask S T) y):
 matrixEntry (F:=F) (add u v) x y=
 matrixEntry u (vRestrict S x) (vRestrict S y)*matrixEntry v (vRestrict T x) (vRestrict T y):=by
 classical
 have hshift:x=vxor y (add u v).1↔
   vRestrict S x=vxor (vRestrict S y) u.1∧vRestrict T x=vxor (vRestrict T y) v.1:=by
   constructor
   · intro he
     constructor
     · rw[he,R04ActualRouting.vRestrict_xor]
       change _=_
       have hh:vRestrict S (add u v).1=u.1:=congrArg Prod.fst ((product_restrict (fun w=>w=u) (fun w=>w=v) S T h (fun w hw=>hw.symm ▸ hu) (fun w hw=>hw.symm ▸ hv) u v rfl rfl).1)
       rw[hh]
     · rw[he,R04ActualRouting.vRestrict_xor]
       have hh:vRestrict T (add u v).1=v.1:=congrArg Prod.fst ((product_restrict (fun w=>w=u) (fun w=>w=v) S T h (fun w hw=>hw.symm ▸ hu) (fun w hw=>hw.symm ▸ hv) u v rfl rfl).2)
       rw[hh]
   · rintro ⟨hs,ht⟩
     have hpx:=restrict_vec_partition S T h x hx
     have hpy:=restrict_vec_partition S T h y hy
     rw[hs,ht] at hpx
     calc
       x=vxor (vxor (vRestrict S y) u.1) (vxor (vRestrict T y) v.1):=hpx.symm
       _=vxor (vxor (vRestrict S y) (vRestrict T y)) (vxor u.1 v.1):=by
          funext i
          change (((vRestrict S y) i != u.1 i) != ((vRestrict T y) i != v.1 i))=(((vRestrict S y) i != (vRestrict T y) i) != (u.1 i != v.1 i))
          cases (vRestrict S y) i <;> cases (vRestrict T y) i <;> cases u.1 i <;> cases v.1 i <;> rfl
       _=vxor y (add u v).1:=by rw[hpy];rfl
 unfold matrixEntry
 by_cases hxy:x=vxor y (add u v).1
 · obtain ⟨hs,ht⟩:=hshift.mp hxy
   rw[if_pos hxy,if_pos hs,if_pos ht]
   change signF (dotBit (vxor u.2 v.2) y)=signF (dotBit u.2 (vRestrict S y))*signF (dotBit v.2 (vRestrict T y))
   rw[dotBit_add_left,signF_xor,dot_restrict_left S u.2 y (fun i hi=>(hu i hi).2),dot_restrict_left T v.2 y (fun i hi=>(hv i hi).2)]
 · rw[if_neg hxy]
   by_cases hs:vRestrict S x=vxor (vRestrict S y) u.1
   · rw[if_pos hs,if_neg (fun ht=>hxy (hshift.mpr ⟨hs,ht⟩))];grind
   · rw[if_neg hs];grind
theorem product_density_matrix {n:Nat}(P Q:Label n→Prop)(S T:Mask n)(h:Disjoint S T)
 (hp:∀u,P u→Supported S u)(hq:∀v,Q v→Supported T v)(φ χ:Label n→F)
 (x y:Vec n)(hx:supportedVec (unionMask S T) x)(hy:supportedVec (unionMask S T) y)(h2:(2:F)≠0):
 densityMatrix (ProductL P Q) (unionMask S T) (productPhase S T φ χ) x y=
 densityMatrix P S φ (vRestrict S x) (vRestrict S y)*densityMatrix Q T χ (vRestrict T x) (vRestrict T y):=by
 unfold densityMatrix
 rw[mask_union_count S T h]
 have hpperm:(elems (On P S)).Perm (elems P):=(List.perm_ext_iff_of_nodup (elems_nodup _) (elems_nodup _)).mpr (fun u=>by
   rw[mem_elems,mem_elems];exact ⟨fun hu=>hu.1,fun hu=>⟨hu,hp u hu⟩⟩)
 have hqperm:(elems (On Q T)).Perm (elems Q):=(List.perm_ext_iff_of_nodup (elems_nodup _) (elems_nodup _)).mpr (fun u=>by
   rw[mem_elems,mem_elems];exact ⟨fun hu=>hu.1,fun hu=>⟨hu,hq u hu⟩⟩)
 have hlocal:(elems (On (ProductL P Q) (unionMask S T))).Perm (elems (ProductL P Q)):=(List.perm_ext_iff_of_nodup (elems_nodup _) (elems_nodup _)).mpr (fun w=>by
   rw[mem_elems,mem_elems];exact ⟨fun hw=>hw.1,fun hw=>⟨hw,product_support P Q S T hp hq w hw⟩⟩)
 rw[sumOn_perm _ _ hpperm,sumOn_perm _ _ hqperm,sumOn_perm _ _ hlocal,sumOn_perm _ _ (product_elems_perm P Q S T h hp hq)]
 rw[R04FlaggedEntropy.sumOn_flatMap]
 have he:sumOn (elems P) (fun u=>sumOn ((elems Q).map (fun v=>add u v)) (fun w=>productPhase S T φ χ w*matrixEntry w x y))=
   sumOn (elems P) (fun u=>sumOn (elems Q) (fun v=>(φ u*matrixEntry u (vRestrict S x) (vRestrict S y))*(χ v*matrixEntry v (vRestrict T x) (vRestrict T y)))):=by
   apply sumOn_congr
   intro u hu
   rw[sumOn_map]
   apply sumOn_congr
   intro v hv
   have hh:=product_restrict P Q S T h hp hq u v ((mem_elems _ _).mp hu) ((mem_elems _ _).mp hv)
   change productPhase S T φ χ (add u v)*matrixEntry (add u v) x y=_
   unfold productPhase
   rw[hh.1,hh.2,product_matrix_entry S T h u v (hp _ ((mem_elems _ _).mp hu)) (hq _ ((mem_elems _ _).mp hv)) x y hx hy]
   grind
 rw[he]
 have hf:(fun u:Label n=>sumOn (elems Q) (fun v=>(φ u*matrixEntry u (vRestrict S x) (vRestrict S y))*(χ v*matrixEntry v (vRestrict T x) (vRestrict T y))))=
  (fun u=>(φ u*matrixEntry u (vRestrict S x) (vRestrict S y))*sumOn (elems Q) (fun v=>χ v*matrixEntry v (vRestrict T x) (vRestrict T y))):=by
    funext u;rw[sumOn_mul_left]
 rw[hf,sumOn_mul_right]
 have hpow:∀a b:Nat,(2:F)^(a+b)=(2:F)^a*(2:F)^b:=by
   intro a b
   induction b with
   | zero=>rw[Nat.add_zero,Semiring.pow_zero];grind
   | succ b ih=>rw[Nat.add_succ,Semiring.pow_succ,ih,Semiring.pow_succ];grind
 rw[hpow]
 have ha:=pow_two_nonzero h2 (maskCount S)
 have hb:=pow_two_nonzero h2 (maskCount T)
 have hc:=pow_two_nonzero h2 (maskCount S+maskCount T)
 rw[hpow] at hc
 grind
theorem product_unit_phases {n:Nat}(P Q:Label n→Prop)(S T:Mask n)(h:Disjoint S T)
 (hp:∀u,P u→Supported S u)(hq:∀v,Q v→Supported T v)(φ χ:Label n→F)(star:F→F)(hstar:StarField star)
 (hφ:∀u,P u→star (φ u)*φ u=1)(hχ:∀v,Q v→star (χ v)*χ v=1):
 ∀w,ProductL P Q w→star (productPhase S T φ χ w)*productPhase S T φ χ w=1:=by
 intro w hw
 obtain ⟨u,v,hu,hv,rfl⟩:=hw
 have hh:=product_restrict P Q S T h hp hq u v hu hv
 unfold productPhase
 rw[hh.1,hh.2,hstar.mul]
 have he:=hφ u hu
 have hf:=hχ v hv
 grind
theorem product_pure_rank {n:Nat}(P Q:Label n→Prop)(S T:Mask n)(h:Disjoint S T)(hp:Subspace P)(hq:Subspace Q)
 (hs:∀u,P u→Supported S u)(ht:∀v,Q v→Supported T v)(hrp:rank P=maskCount S)(hrq:rank Q=maskCount T):
 rank (ProductL P Q)=maskCount (unionMask S T):=by
 rw[product_rank P Q S T h hp hq hs ht,hrp,hrq,mask_union_count S T h]
end Matrix
#print axioms product_pure_rank
#print axioms product_density_matrix
#print axioms product_matrix_entry
#print axioms product_phase_law
#print axioms product_rank
end R45Product

