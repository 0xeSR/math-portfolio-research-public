import R45Partition
namespace R45ProductMoment
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04PauliOperator R45NormalForm R45Bell R45BellProjector R45AxisFourier R45MomentAssembly R45HermitianSign R45Product R45Blocks R45Partition
theorem restrict_label_partition (S T:Mask n)(h:Disjoint S T)(w:Label n)(hw:Supported (unionMask S T) w):
 add (restrict S w) (restrict T w)=w:=by
 apply Prod.ext
 · exact restrict_vec_partition S T h w.1 (fun i hi=>(hw i hi).1)
 · exact restrict_vec_partition S T h w.2 (fun i hi=>(hw i hi).2)
theorem product_membership_iff (P Q:Label n→Prop)(S T:Mask n)(h:Disjoint S T)
 (hp:∀u,P u→Supported S u)(hq:∀v,Q v→Supported T v)(w:Label n)(hw:Supported (unionMask S T) w):
 ProductL P Q w↔P (restrict S w)∧Q (restrict T w):=
 ⟨fun he=>⟨(product_restriction_membership P Q S T h hp hq w he).1,(product_restriction_membership P Q S T h hp hq w he).2.1⟩,
  fun he=>⟨restrict S w,restrict T w,he.1,he.2,(restrict_label_partition S T h w hw).symm⟩⟩
variable {F:Type}[Field F]
theorem phase_disjoint_add (I:F)(S T:Mask n)(h:Disjoint S T)(u v:Label n)(hu:Supported S u)(hv:Supported T v):
 labelPhase I (add u v)=labelPhase I u*labelPhase I v:=by
 unfold labelPhase
 rw[←prod_mul]
 apply prod_congr
 intro i _
 unfold localPhase ai add vxor
 change (if true&&(u.1 i != v.1 i)&&(u.2 i != v.2 i) then I else 1)=
  (if true&&u.1 i&&u.2 i then I else 1)*(if true&&v.1 i&&v.2 i then I else 1)
 cases hs:S i
 · rw[(hu i hs).1,(hu i hs).2]
   cases v.1 i <;> cases v.2 i <;> simp <;> grind
 · rw[(hv i (h i hs)).1,(hv i (h i hs)).2]
   cases u.1 i <;> cases u.2 i <;> simp <;> grind
theorem dot_disjoint_add (S T:Mask n)(h:Disjoint S T)(u v:Label n)(hu:Supported S u)(hv:Supported T v):
 dotBit (add u v).2 (add u v).1=(dotBit u.2 u.1 != dotBit v.2 v.1):=by
 change dotBit (vxor u.2 v.2) (vxor u.1 v.1)=_
 rw[dotBit_add_left,dotBit_add_right,dotBit_add_right,disjoint_dot_zero S T h u v hu hv,disjoint_dot_zero T S (disjoint_sym S T h) v u hv hu]
 cases dotBit u.2 u.1 <;> cases dotBit v.2 v.1 <;> rfl
theorem product_hermitian_moment (P Q:Label n→Prop)(S T:Mask n)(h:Disjoint S T)
 (hp:∀u,P u→Supported S u)(hq:∀v,Q v→Supported T v)(φ χ:Label n→F)(I:F)(w:Label n)
 (hw:Supported (unionMask S T) w)(h2:(2:F)≠0):
 hermitianMoment (ProductL P Q) (unionMask S T) (productPhase S T φ χ) I w=
 hermitianMoment P S φ I (restrict S w)*hermitianMoment Q T χ I (restrict T w):=by
 classical
 unfold hermitianMoment
 rw[raw_moment_formula _ _ _ _ hw h2,raw_moment_formula _ _ _ _ (restrict_supported S w) h2,raw_moment_formula _ _ _ _ (restrict_supported T w) h2]
 have hm:=product_membership_iff P Q S T h hp hq w hw
 by_cases hs:P (restrict S w)
 · by_cases ht:Q (restrict T w)
   · rw[if_pos (hm.mpr ⟨hs,ht⟩),if_pos hs,if_pos ht]
     unfold productPhase
     have he:=restrict_label_partition S T h w hw
     have hp':labelPhase I w=labelPhase I (restrict S w)*labelPhase I (restrict T w):=by
       rw[←phase_disjoint_add I S T h _ _ (restrict_supported S w) (restrict_supported T w),he]
     have hd:dotBit w.2 w.1=(dotBit (restrict S w).2 (restrict S w).1 != dotBit (restrict T w).2 (restrict T w).1):=by
       rw[←dot_disjoint_add S T h _ _ (restrict_supported S w) (restrict_supported T w),he]
     rw[hp',hd,signF_xor];grind
   · rw[if_neg (fun hh=>ht (hm.mp hh).2),if_pos hs,if_neg ht];grind
 · rw[if_neg (fun hh=>hs (hm.mp hh).1),if_neg hs];grind
theorem block_partition_matrices_moments (star:F→F)(hstar:StarField star)(I:F)(l:List (PureBlock n F star))
 (h:l.Pairwise (fun a b=>Disjoint a.mask b.mask))(h2:(2:F)≠0):
 ∃p:PureBlock n F star,p.mask=maskUnion (l.map PureBlock.mask)∧
 (∀x y,supportedVec p.mask x→supportedVec p.mask y→
 densityMatrix p.labels p.mask p.phase x y=
 prodOn l (fun b=>densityMatrix b.labels b.mask b.phase (vRestrict b.mask x) (vRestrict b.mask y)))∧
 (∀w,Supported p.mask w→hermitianMoment p.labels p.mask p.phase I w=
 prodOn l (fun b=>hermitianMoment b.labels b.mask b.phase I (restrict b.mask w))):=by
 classical
 induction l with
 | nil=>
   let p:=emptyBlock n star hstar
   refine ⟨p,rfl,?_,?_⟩
   · intro x y hx hy
     have hP:(elems (On p.labels p.mask)).Perm [zero]:=(List.perm_ext_iff_of_nodup (elems_nodup _) (by simp)).mpr (fun u=>by
       rw[mem_elems,List.mem_singleton];constructor
       · intro h;exact h.1
       · intro h;subst u;exact ⟨rfl,supported_zero _⟩)
     have hex:x=zvec:=by funext i;exact hx i rfl
     have hey:y=zvec:=by funext i;exact hy i rfl
     unfold densityMatrix
     rw[sumOn_perm _ _ hP]
     change (1/(2:F)^maskCount (emptyMask n))*sumOn [zero] (fun u=>1*matrixEntry u x y)=1
     rw[empty_count,Semiring.pow_zero,sumOn,sumOn,hex,hey]
     unfold matrixEntry
     rw[if_pos (by change zvec=vxor zvec zvec;rw[vxor_zero])]
     change (1/1:F)*(1*signF (dotBit zvec zvec)+0)=1
     rw[dotBit_zero];unfold signF;grind
   · intro w hw
     have he:w=zero:=label_ext (fun i=>(hw i rfl).1) (fun i=>(hw i rfl).2)
     subst w
     unfold hermitianMoment
     rw[zero_phase,raw_moment_formula _ _ _ _ (supported_zero _) h2,if_pos (show p.labels zero from rfl)]
     change (1:F)*(1*signF (dotBit zvec zvec))=1
     rw[dotBit_zero];unfold signF;grind
 | cons a as ih=>
   obtain ⟨hhead,htail⟩:=List.pairwise_cons.mp h
   obtain ⟨b,hmask,hb,hbm⟩:=ih htail
   have hd:Disjoint a.mask b.mask:=by
     rw[hmask];apply disjoint_union_list
     intro m hm;obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hm
     exact hhead c hc
   let p:=combineBlock star hstar a b hd
   refine ⟨p,?_,?_,?_⟩
   · change unionMask a.mask b.mask=unionMask a.mask (maskUnion (as.map PureBlock.mask));rw[hmask]
   · intro x y hx hy
     rw[combine_density star hstar a b hd x y hx hy h2]
     rw[hb (vRestrict b.mask x) (vRestrict b.mask y) (vRestrict_supported _ _) (vRestrict_supported _ _)]
     rw[prodOn]
     apply congrArg (fun z=>densityMatrix a.labels a.mask a.phase (vRestrict a.mask x) (vRestrict a.mask y)*z)
     apply prod_congr
     intro c hc
     have hsub:Submask c.mask b.mask:=by
       rw[hmask];intro i hi;exact (union_mask_membership _ _).mpr ⟨c.mask,List.mem_map.mpr ⟨c,hc,rfl⟩,hi⟩
     have he:∀z:Vec n,vRestrict c.mask (vRestrict b.mask z)=vRestrict c.mask z:=by
       intro z;funext i;unfold vRestrict;cases hci:c.mask i
       · rfl
       · rw[hsub i hci];cases z i <;> rfl
     rw[he,he]
   · intro w hw
     change hermitianMoment (ProductL a.labels b.labels) (unionMask a.mask b.mask) (productPhase a.mask b.mask a.phase b.phase) I w=_
     rw[product_hermitian_moment a.labels b.labels a.mask b.mask hd a.support b.support a.phase b.phase I w hw h2]
     rw[hbm (restrict b.mask w) (restrict_supported _ _),prodOn]
     apply congrArg (fun z=>hermitianMoment a.labels a.mask a.phase I (restrict a.mask w)*z)
     apply prod_congr
     intro c hc
     have hsub:Submask c.mask b.mask:=by
       rw[hmask];intro i hi;exact (union_mask_membership _ _).mpr ⟨c.mask,List.mem_map.mpr ⟨c,hc,rfl⟩,hi⟩
     have he:restrict c.mask (restrict b.mask w)=restrict c.mask w:=by
       rw[restrict_overlap]
       have hmask':interMask c.mask b.mask=c.mask:=by
         funext i;unfold interMask;cases hc:c.mask i
         · rfl
         · rw[hsub i hc];rfl
       rw[hmask']
     rw[he]
theorem pure_block_zero_moment (star:F→F)(p:PureBlock n F star)(I:F)(h2:(2:F)≠0):
 hermitianMoment p.labels p.mask p.phase I zero=1:=by
 classical
 unfold hermitianMoment
 rw[zero_phase,raw_moment_formula _ _ _ _ (supported_zero _) h2,if_pos p.subspace.1,p.law.1]
 change (1:F)*(1*signF (dotBit zvec zvec))=1
 rw[dotBit_zero];unfold signF;grind
theorem prod_one {α:Type}(l:List α):prodOn l (fun _=>(1:F))=1:=by
 induction l with
 | nil=>rfl
 | cons a as ih=>rw[prodOn,ih];grind
theorem prod_single {α:Type}[DecidableEq α](l:List α)(h:l.Nodup)(a:α)(ha:a∈l)(v:F):
 prodOn l (fun x=>if x=a then v else 1)=v:=by
 induction l with
 | nil=>cases ha
 | cons x xs ih=>
   obtain ⟨hn,hs⟩:=List.nodup_cons.mp h
   rcases List.mem_cons.mp ha with hxa|ha
   · subst x;rw[prodOn,if_pos rfl]
     have he:prodOn xs (fun x=>if x=a then v else 1)=prodOn xs (fun _=>1):=by
       apply prod_congr
       intro x hx
       have hne:x≠a:=by intro he;subst x;exact hn hx
       rw[if_neg hne]
     rw[he,prod_one];grind
   · have he:x≠a:=fun hh=>hn (hh.symm ▸ ha)
     rw[prodOn,if_neg he,ih hs ha];grind
theorem prod_zero_member {α:Type}(l:List α)(a:α)(ha:a∈l)(f:α→F)(h:f a=0):prodOn l f=0:=by
 induction l with
 | nil=>cases ha
 | cons x xs ih=>
   rw[prodOn]
   rcases List.mem_cons.mp ha with h|ha
   · subst x;rw[h];grind
   · rw[ih ha];grind
theorem label_restrict_empty (S:Mask n)(u:Label n)(h:∀i,S i=true→¬supportAt u i):
 restrict S u=zero:=by
 apply label_ext <;> intro i
 · change (S i&&u.1 i)=false
   cases hs:S i
   · rfl
   · have hh:=congrArg Prod.fst (no_support_axis u i (h i hs))
     change u.1 i=false at hh
     rw[hh];rfl
 · change (S i&&u.2 i)=false
   cases hs:S i
   · rfl
   · have hh:=congrArg Prod.snd (no_support_axis u i (h i hs))
     change u.2 i=false at hh
     rw[hh];rfl
theorem restrict_at_support (S:Mask n)(u:Label n)(i:Fin n)(h:S i=true):ai (restrict S u) i=ai u i:=by
 apply Prod.ext <;> unfold ai restrict <;> change (_&&_)=_ <;> rw[h] <;> rfl
theorem restrict_single_pauli (u:Label n)(i:Fin n):
 restrict (singletonMask i) u=singlePauli i (ai u i):=by
 apply label_ext <;> intro j
 · change ((singletonMask i) j&&u.1 j)=(decide (j=i)&&u.1 i)
   by_cases h:j=i
   · subst j;simp[singletonMask]
   · simp[singletonMask,h]
 · change ((singletonMask i) j&&u.2 j)=(decide (j=i)&&u.2 i)
   by_cases h:j=i
   · subst j;simp[singletonMask]
   · simp[singletonMask,h]
theorem single_restrict_zero (u:Label n)(i:Fin n)(h:¬supportAt u i):restrict (singletonMask i) u=zero:=by
 apply label_restrict_empty
 intro j hj
 have he:j=i:=by simpa[singletonMask] using hj
 subst j;exact h
theorem restrict_pair_only (u:Label n)(i j:Fin n):onlyPair (restrict (pairMask i j) u) i j:=
 (pair_support_iff _ _ _).mp (restrict_supported _ _)
theorem low_two_support (u:Label n)(h:LowQuery u)(i j:Fin n)(hij:i≠j)(hi:supportAt u i)(hj:supportAt u j):pairAt u i j:=by
 refine ⟨hij,hi,hj,?_⟩
 rcases h with h0|⟨k,hk⟩|⟨k,l,hkl⟩
 · subst u;exact False.elim (hi rfl)
 · have h1:i=k:=by apply Classical.byContradiction;intro hn;exact hk.2 i hn hi
   have h2:j=k:=by apply Classical.byContradiction;intro hn;exact hk.2 j hn hj
   exact False.elim (hij (h1.trans h2.symm))
 · have h1:i=k∨i=l:=by apply Classical.byContradiction;intro hn;exact hkl.2.2.2 i (fun h=>hn (Or.inl h)) (fun h=>hn (Or.inr h)) hi
   have h2:j=k∨j=l:=by apply Classical.byContradiction;intro hn;exact hkl.2.2.2 j (fun h=>hn (Or.inl h)) (fun h=>hn (Or.inr h)) hj
   rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl
   · exact False.elim (hij rfl)
   · exact hkl.2.2.2
   · exact (pair_at_swap u j i hkl).2.2.2
   · exact False.elim (hij rfl)
theorem bell_cross_no_mate_support (L:Label n→Prop)(u:Label n)(h:LowQuery u)(i j:Fin n)(hb:BellPair L i j)
 (hi:supportAt u i)(hn:¬InternalBell L u):¬supportAt u j:=fun hj=>hn ⟨i,j,hb,low_two_support u h i j (bell_ne L i j hb) hi hj⟩
theorem pair_restrict_single (u:Label n)(i j:Fin n)(_hij:i≠j)(hi:supportAt u i)(hj:¬supportAt u j):
 singleAt (restrict (pairMask i j) u) i:=by
 constructor
 · unfold supportAt
   rw[restrict_at_support _ _ _ (by simp[pairMask])];exact hi
 · intro k hk hs
   by_cases he:k=j
   · subst k;unfold supportAt at hs;rw[restrict_at_support _ _ _ (by simp[pairMask])] at hs;exact hj hs
   · exact (restrict_pair_only u i j k hk he) hs
theorem bell_cross_zero_moment (star:F→F)(L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)
 (φ:Label n→F)(hφ:PhaseLaw L φ)(hunit:∀u,L u→star (φ u)*φ u=1)(I:F)(u:Label n)
 (i j:Fin n)(hb:BellPair L i j)(hsi:supportAt u i)(hsj:¬supportAt u j)(h2:(2:F)≠0):
 hermitianMoment (bellBlock star L hL hi φ hφ hunit i j hb).labels (pairMask i j) φ I (restrict (pairMask i j) u)=0:=by
 classical
 unfold hermitianMoment
 rw[raw_moment_formula _ _ _ _ (restrict_supported _ _) h2]
 have hn:¬(bellBlock star L hL hi φ hφ hunit i j hb).labels (restrict (pairMask i j) u):=by
   intro h
   exact bell_no_single L hi i j hb _ h.1 (pair_restrict_single u i j (bell_ne L i j hb) hsi hsj)
 rw[if_neg hn];grind
theorem singleton_mismatch_zero (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)(i:Fin n)(a:Axis)(ha:a≠idAxis)
 (t:Bool)(u:Label n)(hu:supportAt u i)(hne:ai u i≠a)(h2:(2:F)≠0):
 hermitianMoment (singletonBlock star hstar I hI hsi i a ha t).labels (singletonMask i)
 (singletonBlock star hstar I hI hsi i a ha t).phase I (restrict (singletonMask i) u)=0:=by
 classical
 unfold hermitianMoment
 rw[raw_moment_formula _ _ _ _ (restrict_supported _ _) h2]
 have hn:¬(singletonBlock star hstar I hI hsi i a ha t).labels (restrict (singletonMask i) u):=by
   intro hh
   change singleGroup (singlePauli i a) (restrict (singletonMask i) u) at hh
   rcases hh with h|h
   · have he:=congrArg (fun z=>ai z i) h
     rw[restrict_at_support _ _ _ (by simp[singletonMask])] at he
     exact hu he
   · have he:=congrArg (fun z=>ai z i) h
     rw[restrict_at_support _ _ _ (by simp[singletonMask]),single_pauli_at] at he
     exact hne he
 rw[if_neg hn];grind
theorem normal_local_no_support (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (hunit:∀u,L u→star (φ u)*φ u=1)(t:Vec n)(i:Fin n)(u:Label n)
 (h:∀j,owner L j=i→¬supportAt u j)(h2:(2:F)≠0):
 let b:=normalBlock star hstar I hI hsi L hL hi φ hφ hunit t i
 hermitianMoment b.labels b.mask b.phase I (restrict b.mask u)=1:=by
 let b:=normalBlock star hstar I hI hsi L hL hi φ hφ hunit t i
 have hm:b.mask=ownerMask L i:=normal_block_mask star hstar I hI hsi L hL hi φ hφ hunit t i
 have hz:restrict b.mask u=zero:=by
   apply label_restrict_empty
   intro j hj
   rw[hm] at hj
   exact h j ((owner_mask_spec L i j).mp hj)
 change hermitianMoment b.labels b.mask b.phase I (restrict b.mask u)=1
 rw[hz];exact pure_block_zero_moment star b I h2
theorem bell_moment_restrict_original (star:F→F)(L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)
 (φ:Label n→F)(hφ:PhaseLaw L φ)(hunit:∀u,L u→star (φ u)*φ u=1)(I:F)(hI:I*I= -1)
 (i j:Fin n)(hb:BellPair L i j)(u:Label n)(hu:Supported (pairMask i j) u)(h2:(2:F)≠0):
 hermitianMoment (bellBlock star L hL hi φ hφ hunit i j hb).labels (pairMask i j) φ I u=StabMoment L (phaseSign φ I) u:=by
 classical
 change hermitianMoment (On L (pairMask i j)) (pairMask i j) φ I u=_
 rw[physical_hermitian_moment _ _ _ (phaseLaw_on L _ φ hφ) I hI u hu h2]
 unfold StabMoment
 by_cases h:L u
 · rw[if_pos (show On L (pairMask i j) u from ⟨h,hu⟩),if_pos h]
 · rw[if_neg (fun hh=>h hh.1),if_neg h]
theorem internal_owner_moment (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (hunit:∀u,L u→star (φ u)*φ u=1)(t:Vec n)(i j:Fin n)(hb:BellPair L i j)(ho:owner L i=i)
 (u:Label n)(hu:pairAt u i j)(h2:(2:F)≠0):
 let b:=normalBlock star hstar I hI hsi L hL hi φ hφ hunit t i
 hermitianMoment b.labels b.mask b.phase I (restrict b.mask u)=StabMoment L (phaseSign φ I) u:=by
 classical
 have hm:mate L i=j:=mate_eq_of_bell L hi i j hb
 dsimp only
 unfold normalBlock
 rw[dif_pos (show BellSite L i from ⟨j,hb⟩),if_pos ho]
 have he:Supported (pairMask i (mate L i)) u:=by rw[hm];exact (pair_support_iff _ _ _).mpr hu.2.2.2
 change hermitianMoment (bellBlock star L hL hi φ hφ hunit i (mate L i) (mate_has_bell L i ⟨j,hb⟩)).labels (pairMask i (mate L i)) φ I (restrict (pairMask i (mate L i)) u)=_
 rw[restrict_fixed _ _ he]
 exact bell_moment_restrict_original star L hL hi φ hφ hunit I hI i (mate L i) (mate_has_bell L i ⟨j,hb⟩) u he h2
theorem normal_internal_product (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (hunit:∀u,L u→star (φ u)*φ u=1)(t:Vec n)(u:Label n)(hu:InternalBell L u)(h2:(2:F)≠0):
 prodOn (List.finRange n) (fun k=>let b:=normalBlock star hstar I hI hsi L hL hi φ hφ hunit t k
  hermitianMoment b.labels b.mask b.phase I (restrict b.mask u))=StabMoment L (phaseSign φ I) u:=by
 classical
 obtain ⟨i,j,hb,hpu⟩:=hu
 let f:=fun k=>let b:=normalBlock star hstar I hI hsi L hL hi φ hφ hunit t k
   hermitianMoment b.labels b.mask b.phase I (restrict b.mask u)
 let k:=owner L i
 have hj:mate L i=j:=mate_eq_of_bell L hi i j hb
 have hown:owner L j=k:=by rw[←hj,owner_mate L hi i]
 have he:prodOn (List.finRange n) f=prodOn (List.finRange n) (fun a=>if a=k then StabMoment L (phaseSign φ I) u else 1):=by
   apply prod_congr
   intro a _
   by_cases ha:a=k
   · rw[if_pos ha];subst a
     have hk:k=i∨k=j:=by
       rcases owner_is_either L i with h|h
       · exact Or.inl h
       · exact Or.inr (h.trans hj)
     have ho:owner L k=k:=owner_idempotent L hi i
     rcases hk with hk|hk
     · change f k=_
       rw[hk] at ho ⊢
       exact internal_owner_moment star hstar I hI hsi L hL hi φ hφ hunit t i j hb ho u hpu h2
     · change f k=_
       rw[hk] at ho ⊢
       exact internal_owner_moment star hstar I hI hsi L hL hi φ hφ hunit t j i (bell_swap L hi i j hb) ho u (pair_at_swap u i j hpu) h2
   · rw[if_neg ha]
     apply normal_local_no_support star hstar I hI hsi L hL hi φ hφ hunit t a u _ h2
     intro b hb'
     have hbi:b≠i:=by intro h;subst b;exact ha hb'.symm
     have hbj:b≠j:=by intro h;subst b;exact ha (hb'.symm.trans hown)
     exact hpu.2.2.2 b hbi hbj
 change prodOn (List.finRange n) f=_
 rw[he,prod_single _ (List.nodup_finRange n) k (List.mem_finRange k)]
theorem normal_residual_product (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (hunit:∀u,L u→star (φ u)*φ u=1)(t:Vec n)(u:Label n)
 (hr:NoBellSupport L u)(ha:AxisCompatible (chosenAxis L) u)(h2:(2:F)≠0):
 prodOn (List.finRange n) (fun k=>let b:=normalBlock star hstar I hI hsi L hL hi φ hφ hunit t k
  hermitianMoment b.labels b.mask b.phase I (restrict b.mask u))=signF (dotBit t (queryMask u)):=by
 classical
 unfold dotBit
 rw[←prod_sign_parity]
 apply prod_congr
 intro i _
 dsimp only
 by_cases hb:BellSite L i
 · have hno:¬supportAt u i:=fun h=>hr i h hb
   have hf:queryMask u i=false:=by
     cases he:queryMask u i
     · rfl
     · exact False.elim (hno ((query_support u i).mp he))
   rw[hf]
   have hright:signF (F:=F) (t i&&false)=1:=by cases t i <;> rfl
   rw[hright]
   apply normal_local_no_support star hstar I hI hsi L hL hi φ hφ hunit t i u _ h2
   intro j hj huj
   have hjnon:¬BellSite L j:=hr j huj
   have he:=owner_of_nonbell L j hjnon
   rw[he] at hj;subst j;exact hjnon hb
 · unfold normalBlock
   rw[dif_neg hb]
   by_cases hu:supportAt u i
   · rw[(query_support u i).mpr hu]
     change hermitianMoment (singletonBlock star hstar I hI hsi i (chosenAxis L i) (chosen_axis_nonzero L i) (t i)).labels
       (singletonMask i) (singletonBlock star hstar I hI hsi i (chosenAxis L i) (chosen_axis_nonzero L i) (t i)).phase I
       (restrict (singletonMask i) u)=signF (t i&&true)
     rw[restrict_single_pauli,ha i hu]
     have hright:signF (F:=F) (t i&&true)=signF (t i):=by cases t i <;> rfl
     rw[hright]
     exact singleton_actual_sign star hstar I hI hsi i _ (chosen_axis_nonzero L i) (t i) h2
   · have hf:queryMask u i=false:=by
       cases he:queryMask u i
       · rfl
       · exact False.elim (hu ((query_support u i).mp he))
     rw[hf]
     change hermitianMoment (singletonBlock star hstar I hI hsi i (chosenAxis L i) (chosen_axis_nonzero L i) (t i)).labels
       (singletonMask i) (singletonBlock star hstar I hI hsi i (chosenAxis L i) (chosen_axis_nonzero L i) (t i)).phase I
       (restrict (singletonMask i) u)=signF (t i&&false)
     rw[single_restrict_zero u i hu]
     have hright:signF (F:=F) (t i&&false)=1:=by cases t i <;> rfl
     rw[hright]
     exact pure_block_zero_moment star _ I h2
theorem pair_mask_comm (i j:Fin n):pairMask i j=pairMask j i:=by funext k;unfold pairMask;simp[Or.comm]
theorem normal_cross_bell_zero (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (hunit:∀u,L u→star (φ u)*φ u=1)(t:Vec n)(u:Label n)(hl:LowQuery u)(hn:¬InternalBell L u)
 (hr:¬NoBellSupport L u)(h2:(2:F)≠0):
 prodOn (List.finRange n) (fun k=>let b:=normalBlock star hstar I hI hsi L hL hi φ hφ hunit t k
  hermitianMoment b.labels b.mask b.phase I (restrict b.mask u))=0:=by
 classical
 have hex:∃i,supportAt u i∧BellSite L i:=by
   apply Classical.byContradiction
   intro hh;apply hr
   intro i hi hb;exact hh ⟨i,hi,hb⟩
 obtain ⟨i,hui,hbi⟩:=hex
 let j:=mate L i
 have hb:BellPair L i j:=mate_has_bell L i hbi
 have hbj:BellSite L j:=mate_bell_site L hi i hbi
 have hju:¬supportAt u j:=bell_cross_no_mate_support L u hl i j hb hui hn
 let k:=owner L i
 have ho:owner L k=k:=owner_idempotent L hi i
 have he:k=i∨k=j:=owner_is_either L i
 apply prod_zero_member _ k (List.mem_finRange k)
 dsimp only
 rcases he with hk|hk
 · rw[hk] at ho ⊢
   unfold normalBlock
   rw[dif_pos hbi,if_pos ho]
   exact bell_cross_zero_moment star L hL hi φ hφ hunit I u i j hb hui hju h2
 · rw[hk] at ho ⊢
   unfold normalBlock
   rw[dif_pos hbj,if_pos ho]
   have hm:mate L j=i:=mate_involution L hi i
   change hermitianMoment (On L (pairMask j (mate L j))) (pairMask j (mate L j)) φ I (restrict (pairMask j (mate L j)) u)=0
   rw[hm,pair_mask_comm j i]
   exact bell_cross_zero_moment star L hL hi φ hφ hunit I u i j hb hui hju h2
theorem normal_mismatch_zero (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (hunit:∀u,L u→star (φ u)*φ u=1)(t:Vec n)(u:Label n)
 (hr:NoBellSupport L u)(ha:¬AxisCompatible (chosenAxis L) u)(h2:(2:F)≠0):
 prodOn (List.finRange n) (fun k=>let b:=normalBlock star hstar I hI hsi L hL hi φ hφ hunit t k
  hermitianMoment b.labels b.mask b.phase I (restrict b.mask u))=0:=by
 classical
 have hex:∃i,supportAt u i∧ai u i≠chosenAxis L i:=by
   apply Classical.byContradiction
   intro hh;apply ha
   intro i hu
   apply Classical.byContradiction
   intro hn;exact hh ⟨i,hu,hn⟩
 obtain ⟨i,hui,hmi⟩:=hex
 apply prod_zero_member _ i (List.mem_finRange i)
 dsimp only
 unfold normalBlock
 rw[dif_neg (hr i hui)]
 exact singleton_mismatch_zero star hstar I hI hsi i (chosenAxis L i) (chosen_axis_nonzero L i) (t i) u hui hmi h2
theorem exact_normal_physical_block_moment (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (hunit:∀u,L u→star (φ u)*φ u=1)(t:Vec n)(u:Label n)(hl:LowQuery u)(h2:(2:F)≠0):
 prodOn (List.finRange n) (fun k=>let b:=normalBlock star hstar I hI hsi L hL hi φ hφ hunit t k
  hermitianMoment b.labels b.mask b.phase I (restrict b.mask u))=blockMoment L (phaseSign φ I) t u:=by
 classical
 unfold blockMoment
 by_cases h:InternalBell L u
 · rw[if_pos h]
   exact normal_internal_product star hstar I hI hsi L hL hi φ hφ hunit t u h h2
 · rw[if_neg h]
   by_cases hr:NoBellSupport L u
   · by_cases ha:AxisCompatible (chosenAxis L) u
     · rw[if_pos ⟨hr,ha⟩]
       exact normal_residual_product star hstar I hI hsi L hL hi φ hφ hunit t u hr ha h2
     · rw[if_neg (fun hh=>ha hh.2)]
       exact normal_mismatch_zero star hstar I hI hsi L hL hi φ hφ hunit t u hr ha h2
   · rw[if_neg (fun hh=>hr hh.1)]
     exact normal_cross_bell_zero star hstar I hI hsi L hL hi φ hφ hunit t u hl h hr h2
theorem prod_map {α β:Type}(l:List α)(f:α→β)(g:β→F):prodOn (l.map f) g=prodOn l (g∘f):=by
 induction l with
 | nil=>rfl
 | cons a as ih=>rw[List.map_cons,prodOn,prodOn,ih];rfl
theorem normal_partition_product_moments (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (hunit:∀u,L u→star (φ u)*φ u=1)(t:Vec n)(h2:(2:F)≠0):
 ∃p:PureBlock n F star,p.mask=R04EntropyRank.fullMask∧
 (∀x y,densityMatrix p.labels p.mask p.phase x y=
 prodOn (List.finRange n) (fun i=>let b:=normalBlock star hstar I hI hsi L hL hi φ hφ hunit t i
   densityMatrix b.labels b.mask b.phase (vRestrict b.mask x) (vRestrict b.mask y)))∧
 (∀u,LowQuery u→hermitianMoment p.labels p.mask p.phase I u=blockMoment L (phaseSign φ I) t u):=by
 let f:=normalBlock star hstar I hI hsi L hL hi φ hφ hunit t
 let l:=(List.finRange n).map f
 have hmask:∀i,(f i).mask=ownerMask L i:=normal_block_mask star hstar I hI hsi L hL hi φ hφ hunit t
 have hp:l.Pairwise (fun a b=>Disjoint a.mask b.mask):=by
   apply mapped_pairwise _ _ (List.nodup_finRange _) _
   intro i j hij;rw[hmask,hmask];exact owner_masks_disjoint L i j hij
 obtain ⟨p,hpMask,hprod,hmom⟩:=block_partition_matrices_moments star hstar I l hp h2
 have hfull:p.mask=R04EntropyRank.fullMask:=by
   rw[hpMask]
   have he:l.map PureBlock.mask=(List.finRange n).map (ownerMask L):=by
     unfold l;rw[List.map_map];apply List.map_congr_left;intro i _;exact hmask i
   rw[he,owner_masks_cover L]
 refine ⟨p,hfull,?_,?_⟩
 · intro x y
   have hx:supportedVec p.mask x:=by rw[hfull];exact R45AxisFourier.full_support x
   have hy:supportedVec p.mask y:=by rw[hfull];exact R45AxisFourier.full_support y
   rw[hprod x y hx hy]
   unfold l;rw[prod_map];rfl
 · intro u hu
   have hs:Supported p.mask u:=by rw[hfull];exact R04EntropyRank.full_support u
   rw[hmom u hs]
   unfold l
   rw[prod_map]
   exact exact_normal_physical_block_moment star hstar I hI hsi L hL hi φ hφ hunit t u hu h2
#print axioms normal_partition_product_moments
#print axioms exact_normal_physical_block_moment
#print axioms normal_residual_product
#print axioms normal_internal_product
#print axioms block_partition_matrices_moments
end R45ProductMoment

