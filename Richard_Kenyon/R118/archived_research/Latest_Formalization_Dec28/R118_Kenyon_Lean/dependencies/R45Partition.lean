import R45Blocks
namespace R45Partition
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04PauliOperator R45NormalForm R45Bell R45BellProjector R45AxisFourier R45MomentAssembly R45HermitianSign R45Product R45Blocks
noncomputable def mate (L:Label n→Prop)(i:Fin n):Fin n:=open Classical in
 if h:BellSite L i then Classical.choose h else i
theorem mate_has_bell (L:Label n→Prop)(i:Fin n)(h:BellSite L i):BellPair L i (mate L i):=by
 classical
 unfold mate;rw[dif_pos h];exact Classical.choose_spec h
theorem mate_eq_self (L:Label n→Prop)(i:Fin n)(h:¬BellSite L i):mate L i=i:=by
 classical
 unfold mate;rw[dif_neg h]
theorem mate_eq_of_bell (L:Label n→Prop)(hi:Isotropic L)(i j:Fin n)(h:BellPair L i j):mate L i=j:=bell_mate_unique L hi i _ _ (mate_has_bell L i ⟨j,h⟩) h
theorem mate_involution (L:Label n→Prop)(hi:Isotropic L)(i:Fin n):mate L (mate L i)=i:=by
 classical
 by_cases h:BellSite L i
 · exact mate_eq_of_bell L hi _ _ (bell_swap L hi i _ (mate_has_bell L i h))
 · rw[mate_eq_self L i h,mate_eq_self L i h]
theorem mate_bell_site (L:Label n→Prop)(hi:Isotropic L)(i:Fin n)(h:BellSite L i):BellSite L (mate L i):=
 ⟨i,bell_swap L hi i _ (mate_has_bell L i h)⟩
noncomputable def owner (L:Label n→Prop)(i:Fin n):Fin n:=open Classical in if i.val≤(mate L i).val then i else mate L i
theorem owner_eq_from_le (L:Label n→Prop)(i:Fin n)(h:i.val≤(mate L i).val):owner L i=i:=by
 classical
 unfold owner;rw[if_pos h]
theorem owner_eq_from_gt (L:Label n→Prop)(i:Fin n)(h:(mate L i).val<i.val):owner L i=mate L i:=by
 classical
 unfold owner;rw[if_neg (by omega)]
theorem owner_mate (L:Label n→Prop)(hi:Isotropic L)(i:Fin n):owner L (mate L i)=owner L i:=by
 classical
 unfold owner
 rw[mate_involution L hi i]
 by_cases h:i.val≤(mate L i).val
 · rw[if_pos h]
   by_cases h':(mate L i).val≤i.val
   · rw[if_pos h'];apply Fin.ext;omega
   · rw[if_neg h']
 · rw[if_neg h]
   rw[if_pos (by omega)]
theorem owner_of_nonbell (L:Label n→Prop)(i:Fin n)(h:¬BellSite L i):owner L i=i:=by
 apply owner_eq_from_le
 rw[mate_eq_self L i h];omega
theorem owner_is_either (L:Label n→Prop)(i:Fin n):owner L i=i∨owner L i=mate L i:=by
 classical
 unfold owner;split <;> simp_all
theorem owner_idempotent (L:Label n→Prop)(hi:Isotropic L)(i:Fin n):owner L (owner L i)=owner L i:=by
 rcases owner_is_either L i with h|h
 · exact congrArg (owner L) h
 · exact (congrArg (owner L) h).trans (owner_mate L hi i)
theorem owner_eq_iff (L:Label n→Prop)(hi:Isotropic L)(i j:Fin n):
 owner L i=owner L j↔i=j∨i=mate L j:=by
 constructor
 · intro h
   rcases owner_is_either L i with h1|h1 <;> rcases owner_is_either L j with h2|h2
   · rw[h1,h2] at h;exact Or.inl h
   · rw[h1,h2] at h;exact Or.inr h
   · rw[h1,h2] at h
     have hh:=congrArg (mate L) h
     rw[mate_involution L hi i] at hh;exact Or.inr hh
   · rw[h1,h2] at h
     have hh:=congrArg (mate L) h
     rw[mate_involution L hi i,mate_involution L hi j] at hh;exact Or.inl hh
 · intro h
   rcases h with h|h
   · rw[h]
   · rw[h,owner_mate L hi j]
noncomputable def ownerMask (L:Label n→Prop)(i:Fin n):Mask n:=open Classical in fun j=>decide (owner L j=i)
theorem owner_mask_spec (L:Label n→Prop)(i j:Fin n):ownerMask L i j=true↔owner L j=i:=by
 classical
 simp[ownerMask]
theorem owner_masks_disjoint (L:Label n→Prop)(i j:Fin n)(h:i≠j):Disjoint (ownerMask L i) (ownerMask L j):=by
 intro k hk
 have he:owner L k=i:=(owner_mask_spec L i k).mp hk
 classical
 unfold ownerMask
 simp[he,h]
theorem owner_mask_empty (L:Label n→Prop)(hi:Isotropic L)(i:Fin n)(h:owner L i≠i):ownerMask L i=emptyMask n:=by
 funext j
 unfold emptyMask
 cases hj:ownerMask L i j
 · rfl
 · have he:owner L j=i:=(owner_mask_spec L i j).mp hj
   have hh:=owner_idempotent L hi j
   rw[he] at hh
   exact False.elim (h hh)
theorem owner_mask_nonbell (L:Label n→Prop)(hi:Isotropic L)(i:Fin n)(h:¬BellSite L i):ownerMask L i=singletonMask i:=by
 funext j
 have he:owner L j=i↔j=i:=by
   calc
    owner L j=i↔owner L j=owner L i:=by rw[owner_of_nonbell L i h]
    _↔j=i∨j=mate L i:=owner_eq_iff L hi j i
    _↔j=i:=by rw[mate_eq_self L i h];simp
 unfold ownerMask singletonMask
 simp[he]
theorem owner_mask_bell (L:Label n→Prop)(hi:Isotropic L)(i:Fin n)(_h:BellSite L i)(ho:owner L i=i):
 ownerMask L i=pairMask i (mate L i):=by
 funext j
 have he:owner L j=i↔j=i∨j=mate L i:=by
   calc
     owner L j=i↔owner L j=owner L i:=by rw[ho]
     _↔j=i∨j=mate L i:=owner_eq_iff L hi j i
 classical
 unfold ownerMask pairMask
 simp[he]
theorem owner_masks_cover (L:Label n→Prop):maskUnion ((List.finRange n).map (ownerMask L))=R04EntropyRank.fullMask:=by
 funext i
 apply (union_mask_membership _ _).mpr
 exact ⟨ownerMask L (owner L i),List.mem_map.mpr ⟨owner L i,List.mem_finRange _,rfl⟩,(owner_mask_spec L _ _).mpr rfl⟩
section Field
variable {F:Type}[Field F]
noncomputable def normalBlock (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (hunit:∀u,L u→star (φ u)*φ u=1)(t:Vec n)(i:Fin n):PureBlock n F star:=open Classical in
 if h:BellSite L i then
   if owner L i=i then bellBlock star L hL hi φ hφ hunit i (mate L i) (mate_has_bell L i h)
   else emptyBlock n star hstar
 else singletonBlock star hstar I hI hsi i (chosenAxis L i) (chosen_axis_nonzero L i) (t i)
theorem normal_block_mask (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (hunit:∀u,L u→star (φ u)*φ u=1)(t:Vec n)(i:Fin n):
 (normalBlock star hstar I hI hsi L hL hi φ hφ hunit t i).mask=ownerMask L i:=by
 classical
 unfold normalBlock
 by_cases h:BellSite L i
 · rw[dif_pos h]
   by_cases ho:owner L i=i
   · rw[if_pos ho,owner_mask_bell L hi i h ho];rfl
   · rw[if_neg ho,owner_mask_empty L hi i ho];rfl
 · rw[dif_neg h,owner_mask_nonbell L hi i h];rfl
theorem mapped_pairwise {α β:Type}(l:List α)(f:α→β)(h:l.Pairwise (fun a b=>a≠b))
 (R:β→β→Prop)(hr:∀a b,a≠b→R (f a) (f b)):
 (l.map f).Pairwise R:=by
 induction l with
 | nil=>simp
 | cons a as ih=>
   obtain ⟨hhead,htail⟩:=List.pairwise_cons.mp h
   rw[List.map_cons,List.pairwise_cons]
   refine ⟨?_,ih htail⟩
   intro b hb
   obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hb
   exact hr a c (hhead c hc)
theorem normal_partition_product (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (hunit:∀u,L u→star (φ u)*φ u=1)(t:Vec n)(h2:(2:F)≠0):
 ∃p:PureBlock n F star,p.mask=R04EntropyRank.fullMask∧∀x y,
 densityMatrix p.labels p.mask p.phase x y=
 prodOn (List.finRange n) (fun i=>let b:=normalBlock star hstar I hI hsi L hL hi φ hφ hunit t i
   densityMatrix b.labels b.mask b.phase (vRestrict b.mask x) (vRestrict b.mask y)):=by
 let f:=normalBlock star hstar I hI hsi L hL hi φ hφ hunit t
 let l:=(List.finRange n).map f
 have hmask:∀i,(f i).mask=ownerMask L i:=normal_block_mask star hstar I hI hsi L hL hi φ hφ hunit t
 have hp:l.Pairwise (fun a b=>Disjoint a.mask b.mask):=by
   apply mapped_pairwise _ _ (List.nodup_finRange _) _
   intro i j hij
   rw[hmask,hmask]
   exact owner_masks_disjoint L i j hij
 obtain ⟨p,hpMask,hprod⟩:=block_partition_product star hstar l hp h2
 have hfull:p.mask=R04EntropyRank.fullMask:=by
   rw[hpMask]
   have he:l.map PureBlock.mask=(List.finRange n).map (ownerMask L):=by
     unfold l
     rw[List.map_map]
     apply List.map_congr_left
     intro i _
     exact hmask i
   rw[he,owner_masks_cover L]
 refine ⟨p,hfull,?_⟩
 intro x y
 have hx:supportedVec p.mask x:=by rw[hfull];exact R45AxisFourier.full_support x
 have hy:supportedVec p.mask y:=by rw[hfull];exact R45AxisFourier.full_support y
 rw[hprod x y hx hy]
 unfold l
 have hmap:∀(xs:List (Fin n))(g:PureBlock n F star→F),prodOn (xs.map f) g=prodOn xs (g∘f):=by
   intro xs g;induction xs with
   | nil=>rfl
   | cons i is ih=>rw[List.map_cons,prodOn,prodOn,ih];rfl
 rw[hmap]
 rfl
end Field
#print axioms normal_partition_product
end R45Partition

