import R45Product
namespace R45Blocks
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04PauliOperator R45NormalForm R45Bell R45BellProjector R45AxisFourier R45MomentAssembly R45HermitianSign R45Product
structure PureBlock (n:Nat)(F:Type)[Field F](star:F→F) where
 mask:Mask n
 labels:Label n→Prop
 phase:Label n→F
 subspace:Subspace labels
 isotropic:Isotropic labels
 support:∀u,labels u→Supported mask u
 pure:rank labels=maskCount mask
 law:PhaseLaw labels phase
 unit:∀u,labels u→star (phase u)*phase u=1
variable {F:Type}[Field F]
def emptyMask (n:Nat):Mask n:=fun _=>false
theorem empty_count (n:Nat):maskCount (emptyMask n)=0:=by unfold maskCount emptyMask;simp
theorem singleton_zero_subspace {n:Nat}:Subspace (fun u:Label n=>u=zero):=by
 exact ⟨rfl,fun u v hu hv=>by rw[hu,hv,add_zero]⟩
theorem singleton_zero_iso {n:Nat}:Isotropic (fun u:Label n=>u=zero):=by
 intro u v hu hv;rw[hu,pairing_zero]
theorem singleton_zero_rank {n:Nat}:rank (fun u:Label n=>u=zero)=0:=by unfold rank;rw[card_singleton];rfl
def emptyBlock (n:Nat)(star:F→F)(hstar:StarField star):PureBlock n F star where
 mask:=emptyMask n
 labels:=fun u=>u=zero
 phase:=fun _=>1
 subspace:=singleton_zero_subspace
 isotropic:=singleton_zero_iso
 support:=fun u hu=>hu.symm ▸ supported_zero _
 pure:=by rw[singleton_zero_rank,empty_count]
 law:=by
   constructor
   · rfl
   · intro u v hu hv
     change u=zero at hu;change v=zero at hv
     rw[hu,hv]
     change (1:F)=1*1*signF (dotBit zvec zvec)
     rw[dotBit_zero];unfold signF;grind
 unit:=by intro u _;rw[hstar.one];grind
def combineBlock (star:F→F)(hstar:StarField star)(a b:PureBlock n F star)(h:Disjoint a.mask b.mask):PureBlock n F star where
 mask:=unionMask a.mask b.mask
 labels:=ProductL a.labels b.labels
 phase:=productPhase a.mask b.mask a.phase b.phase
 subspace:=product_subspace a.labels b.labels a.subspace b.subspace
 isotropic:=product_isotropic a.labels b.labels a.mask b.mask h a.isotropic b.isotropic a.support b.support
 support:=product_support a.labels b.labels a.mask b.mask a.support b.support
 pure:=product_pure_rank a.labels b.labels a.mask b.mask h a.subspace b.subspace a.support b.support a.pure b.pure
 law:=product_phase_law a.labels b.labels a.mask b.mask h a.support b.support a.phase b.phase a.law b.law
 unit:=product_unit_phases a.labels b.labels a.mask b.mask h a.support b.support a.phase b.phase star hstar a.unit b.unit
theorem combine_density (star:F→F)(hstar:StarField star)(a b:PureBlock n F star)(h:Disjoint a.mask b.mask)(x y:Vec n)
 (hx:supportedVec (unionMask a.mask b.mask) x)(hy:supportedVec (unionMask a.mask b.mask) y)(h2:(2:F)≠0):
 densityMatrix (combineBlock star hstar a b h).labels (combineBlock star hstar a b h).mask (combineBlock star hstar a b h).phase x y=
 densityMatrix a.labels a.mask a.phase (vRestrict a.mask x) (vRestrict a.mask y)*
 densityMatrix b.labels b.mask b.phase (vRestrict b.mask x) (vRestrict b.mask y):=
 product_density_matrix a.labels b.labels a.mask b.mask h a.support b.support a.phase b.phase x y hx hy h2
def maskUnion (l:List (Mask n)):Mask n:=
 match l with | []=>emptyMask n | a::as=>unionMask a (maskUnion as)
theorem union_mask_membership (l:List (Mask n))(i:Fin n):maskUnion l i=true↔∃m∈l,m i=true:=by
 induction l with
 | nil=>simp[maskUnion,emptyMask]
 | cons a as ih=>
   change (a i||maskUnion as i)=true↔_
   rw[Bool.or_eq_true,ih]
   constructor
   · rintro (h|h)
     · exact ⟨a,by simp,h⟩
     · obtain ⟨m,hm,he⟩:=h;exact ⟨m,by simp[hm],he⟩
   · rintro ⟨m,hm,he⟩
     rcases List.mem_cons.mp hm with rfl|hm
     · exact Or.inl he
     · exact Or.inr ⟨m,hm,he⟩
theorem disjoint_union_list (a:Mask n)(l:List (Mask n))(h:∀b∈l,Disjoint a b):Disjoint a (maskUnion l):=by
 intro i ha
 cases hu:maskUnion l i
 · rfl
 · obtain ⟨b,hb,he⟩:=(union_mask_membership l i).mp hu
   have hh:=h b hb i ha;rw[he] at hh;contradiction
theorem block_partition_product (star:F→F)(hstar:StarField star)(l:List (PureBlock n F star))
 (h:l.Pairwise (fun a b=>Disjoint a.mask b.mask))(h2:(2:F)≠0):
 ∃p:PureBlock n F star,p.mask=maskUnion (l.map PureBlock.mask)∧
 ∀x y,supportedVec p.mask x→supportedVec p.mask y→
 densityMatrix p.labels p.mask p.phase x y=
 prodOn l (fun b=>densityMatrix b.labels b.mask b.phase (vRestrict b.mask x) (vRestrict b.mask y)):=by
 induction l with
 | nil=>
   let p:=emptyBlock n star hstar
   refine ⟨p,rfl,?_⟩
   intro x y hx hy
   have hP:(elems (On p.labels p.mask)).Perm [zero]:=(List.perm_ext_iff_of_nodup (elems_nodup _) (by simp)).mpr (fun u=>by
     rw[mem_elems,List.mem_singleton]
     constructor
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
 | cons a as ih=>
   obtain ⟨hhead,htail⟩:=List.pairwise_cons.mp h
   obtain ⟨b,hmask,hb⟩:=ih htail
   have hd:Disjoint a.mask b.mask:=by
     rw[hmask]
     apply disjoint_union_list
     intro m hm
     obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hm
     exact hhead c hc
   let p:=combineBlock star hstar a b hd
   refine ⟨p,?_,?_⟩
   · change unionMask a.mask b.mask=unionMask a.mask (maskUnion (as.map PureBlock.mask));rw[hmask]
   · intro x y hx hy
     rw[combine_density star hstar a b hd x y hx hy h2]
     rw[hb (vRestrict b.mask x) (vRestrict b.mask y) (vRestrict_supported _ _) (vRestrict_supported _ _)]
     rw[prodOn]
     apply congrArg (fun z=>densityMatrix a.labels a.mask a.phase (vRestrict a.mask x) (vRestrict a.mask y)*z)
     apply prod_congr
     intro c hc
     have hsub:Submask c.mask b.mask:=by
       rw[hmask]
       intro i hi
       exact (union_mask_membership _ _).mpr ⟨c.mask,List.mem_map.mpr ⟨c,hc,rfl⟩,hi⟩
     have he:∀z:Vec n,vRestrict c.mask (vRestrict b.mask z)=vRestrict c.mask z:=by
       intro z;funext i;unfold vRestrict
       cases hci:c.mask i
       · rfl
       · rw[hsub i hci];cases z i <;> rfl
     rw[he,he]
def singlePauli (i:Fin n)(a:Axis):Label n:=(fun k=>decide (k=i)&&a.1,fun k=>decide (k=i)&&a.2)
theorem single_pauli_at (i:Fin n)(a:Axis):ai (singlePauli i a) i=a:=by
 unfold ai singlePauli
 simp
theorem single_pauli_support (i:Fin n)(a:Axis):Supported (singletonMask i) (singlePauli i a):=by
 intro k hk
 have h:k≠i:=by simpa[singletonMask] using hk
 exact ⟨by simp[singlePauli,h],by simp[singlePauli,h]⟩
theorem single_pauli_nonzero (i:Fin n)(a:Axis)(ha:a≠idAxis):singlePauli i a≠zero:=by
 intro h
 have hh:=single_pauli_at i a
 rw[h] at hh
 exact ha hh.symm
def singleGroup (u:Label n)(w:Label n):Prop:=w=zero∨w=u
theorem single_group_subspace (u:Label n):Subspace (singleGroup u):=by
 constructor
 · exact Or.inl rfl
 · intro x y hx hy
   rcases hx with hx|hx <;> rcases hy with hy|hy <;> subst x <;> subst y
   · exact Or.inl (add_zero zero)
   · exact Or.inr (zero_add u)
   · exact Or.inr (add_zero u)
   · exact Or.inl (add_self u)
theorem pairing_self_zero (u:Label n):pairing u u=false:=by
 unfold pairing pairingOn
 have he:(fun i:Fin n=>((u.1 i&&u.2 i)!=(u.2 i&&u.1 i)))=(fun _=>false):=by
   funext i;cases u.1 i <;> cases u.2 i <;> rfl
 rw[he,parity_false]
theorem single_group_isotropic (u:Label n):Isotropic (singleGroup u):=by
 intro x y hx hy
 rcases hx with hx|hx <;> rcases hy with hy|hy <;> subst x <;> subst y
 · exact pairing_self_zero _
 · exact pairing_zero _
 · rw[pairing_symm,pairing_zero]
 · exact pairing_self_zero _
theorem single_group_card (u:Label n)(hu:u≠zero):card (singleGroup u)=2:=by
 unfold card
 have hp:(elems (singleGroup u)).Perm [zero,u]:=(List.perm_ext_iff_of_nodup (elems_nodup _) (by simp[Ne.symm hu])).mpr (fun w=>by rw[mem_elems];simp[singleGroup])
 exact hp.length_eq
theorem single_group_rank (u:Label n)(hu:u≠zero):rank (singleGroup u)=1:=by unfold rank;rw[single_group_card u hu];rfl
theorem bell_rank (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(i j:Fin n)(hb:BellPair L i j):
 rank (On L (pairMask i j))=2:=by unfold rank;rw[bell_card L hL hi i j hb];rfl
theorem star_label_phase (star:F→F)(hs:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)(u:Label n):
 star (labelPhase I u)*labelPhase I u=1:=by
 unfold labelPhase
 have hlocal:∀a:Axis,star (localPhase I a true)*localPhase I a true=1:=by
   intro a;unfold localPhase
   split
   · rw[hsi];grind
   · rw[hs.one];grind
 induction List.finRange n with
 | nil=>rw[prodOn,hs.one];grind
 | cons x xs ih=>simp only[prodOn,hs.mul];have he:=hlocal (ai u x);grind
noncomputable def singlePhase (u:Label n)(I:F)(bit:Bool)(w:Label n):F:=open Classical in
 if w=zero then 1 else signF bit*labelPhase I u
theorem single_phase_law (u:Label n)(hu:u≠zero)(I:F)(hI:I*I= -1)(bit:Bool):PhaseLaw (singleGroup u) (singlePhase u I bit):=by
 classical
 constructor
 · unfold singlePhase;rw[if_pos rfl]
 · intro x y hx hy
   unfold singlePhase
   rcases hx with hx|hx <;> rcases hy with hy|hy <;> subst x <;> subst y
   · rw[add_zero,if_pos rfl]
     change 1=1*1*signF (dotBit zvec zvec);rw[dotBit_zero];unfold signF;grind
   · rw[zero_add,if_pos rfl,if_neg hu]
     change _=1*(signF bit*labelPhase I u)*signF (dotBit zvec u.1)
     rw[dotBit_zero];unfold signF;grind
   · rw[add_zero,if_pos rfl,if_neg hu]
     change _=signF bit*labelPhase I u*1*signF (dotBit u.2 zvec)
     rw[dotBit_symm,dotBit_zero];unfold signF;grind
   · rw[add_self,if_pos rfl,if_neg hu]
     have he:=label_phase_square I hI u
     have hsign:signF (F:=F) bit*signF bit=1:=by cases bit <;> unfold signF <;> grind
     have hsign2:signF (F:=F) (dotBit u.2 u.1)*signF (dotBit u.2 u.1)=1:=by
       rw[←signF_xor];have hz:(dotBit u.2 u.1 != dotBit u.2 u.1)=false:=by cases dotBit u.2 u.1 <;> rfl
       rw[hz];rfl
     change (1:F)=signF bit*labelPhase I u*(signF bit*labelPhase I u)*signF (dotBit u.2 u.1)
     grind
noncomputable def singletonBlock (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (i:Fin n)(a:Axis)(ha:a≠idAxis)(bit:Bool):PureBlock n F star where
 mask:=singletonMask i
 labels:=singleGroup (singlePauli i a)
 phase:=singlePhase (singlePauli i a) I bit
 subspace:=single_group_subspace _
 isotropic:=single_group_isotropic _
 support:=by intro u hu;rcases hu with rfl|rfl;exact supported_zero _;exact single_pauli_support i a
 pure:=by rw[single_group_rank _ (single_pauli_nonzero i a ha),singleton_mask_count]
 law:=single_phase_law _ (single_pauli_nonzero i a ha) I hI bit
 unit:=by
   classical
   intro u hu
   unfold singlePhase
   rcases hu with rfl|rfl
   · rw[if_pos rfl,hstar.one];grind
   · rw[if_neg (single_pauli_nonzero i a ha),hstar.mul,star_signF star hstar]
     have hh:=star_label_phase star hstar I hI hsi (singlePauli i a)
     cases bit <;> unfold signF <;> grind
def bellBlock (star:F→F)(L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (hunit:∀u,L u→star (φ u)*φ u=1)(i j:Fin n)(hb:BellPair L i j):PureBlock n F star where
 mask:=pairMask i j
 labels:=On L (pairMask i j)
 phase:=φ
 subspace:=on_subspace L _ hL
 isotropic:=fun x y hx hy=>hi x y hx.1 hy.1
 support:=fun _ h=>h.2
 pure:=by rw[bell_rank L hL hi i j hb,pair_mask_count i j (bell_ne L i j hb)]
 law:=phaseLaw_on L _ φ hφ
 unit:=fun u hu=>hunit u hu.1
theorem singleton_actual_sign (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (i:Fin n)(a:Axis)(ha:a≠idAxis)(bit:Bool)(h2:(2:F)≠0):
 hermitianMoment (singletonBlock star hstar I hI hsi i a ha bit).labels (singletonMask i)
  (singletonBlock star hstar I hI hsi i a ha bit).phase I (singlePauli i a)=signF bit:=by
 let u:=singlePauli i a
 change labelPhase I u*rawMoment (singleGroup u) (singletonMask i) (singlePhase u I bit) u=signF bit
 rw[raw_moment_formula _ _ _ _ (single_pauli_support i a) h2,if_pos (show singleGroup u u from Or.inr rfl)]
 unfold singlePhase
 rw[if_neg (single_pauli_nonzero i a ha)]
 have hh:=label_phase_square I hI u
 change labelPhase I u*(signF bit*labelPhase I u*signF (dotBit u.2 u.1))=signF bit
 cases he:dotBit u.2 u.1 <;> rw[he] at hh <;> unfold signF at hh ⊢ <;> grind
#print axioms singleton_actual_sign
#print axioms block_partition_product
end R45Blocks

