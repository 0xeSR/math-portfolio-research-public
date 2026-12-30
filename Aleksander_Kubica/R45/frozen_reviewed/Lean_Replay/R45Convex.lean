import R45ProductMoment
namespace R45Convex
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04PauliOperator R45NormalForm R45Bell R45BellProjector R45AxisFourier R45MomentAssembly R45HermitianSign R45Product R45Blocks R45Partition R45ProductMoment
noncomputable def natWeight (C:Vec n→Prop)(χ:Vec n→Bool)(t:Vec n):Nat:=open Classical in
 if ∃a,C a∧(χ a != dotBit t a)=true then 0 else (bitsOf C).length
section Field
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
theorem axis_probability_nat_ratio (C:Vec n→Prop)(hC:BitSubspace C)(χ:Vec n→Bool)(hχ:SignCharacter C χ)(t:Vec n)(h2:(2:F)≠0):
 axisProbability (F:=F) C χ t=(natWeight C χ t:F)/(2:F)^n:=by
 classical
 unfold axisProbability natWeight
 by_cases h:∃a,C a∧(χ a != dotBit t a)=true
 · rw[if_pos h]
   obtain ⟨a,ha,hb⟩:=h
   have ht:=sumOn_perm _ _ (bits_translate C hC a ha) (fun b=>signF (F:=F) (χ b != dotBit t b))
   rw[sumOn_map] at ht
   have he:sumOn (bitsOf C) ((fun b=>signF (F:=F) (χ b != dotBit t b))∘(fun b=>vxor b a))=
    -(sumOn (bitsOf C) (fun b=>signF (F:=F) (χ b != dotBit t b))) :=by
     rw[←sumOn_neg];apply sumOn_congr;intro b hmem
     change signF (F:=F) (χ (vxor b a) != dotBit t (vxor b a))= -(signF (χ b != dotBit t b))
     rw[hχ.2 b a ((bits_mem C b).mp hmem) ha,dotBit_add_right]
     cases h1:χ b <;> cases h2:χ a <;> cases h3:dotBit t b <;> cases h4:dotBit t a <;> simp_all[signF] <;> grind
   rw[he] at ht
   have hz:sumOn (bitsOf C) (fun b=>signF (F:=F) (χ b != dotBit t b))=0:=by grind
   rw[hz];grind
 · rw[if_neg h]
   have he:sumOn (bitsOf C) (fun b=>signF (F:=F) (χ b != dotBit t b))=sumOn (bitsOf C) (fun _=>1):=by
     apply sumOn_congr;intro b hb
     have hzero:(χ b != dotBit t b)=false:=by
       cases hh:(χ b != dotBit t b)
       · rfl
       · exact False.elim (h ⟨b,(bits_mem C b).mp hb,hh⟩)
     rw[hzero];rfl
   rw[he,sumOn_const];grind
theorem sum_nat_cast {α:Type}(l:List α)(f:α→Nat):sumOn l (fun a=>(f a:F))=((l.map f).sum:F):=by
 induction l with
 | nil=>change (0:F)=(0:Nat);rw[Semiring.natCast_zero]
 | cons x xs ih=>
   rw[sumOn,ih,List.map_cons,List.sum_cons,Semiring.natCast_add]
theorem axis_weight_sum_cast (C:Vec n→Prop)(hC:BitSubspace C)(χ:Vec n→Bool)(hχ:SignCharacter C χ)(h2:(2:F)≠0):
 (((allVec n).map (natWeight C χ)).sum:F)=(2:F)^n:=by
 have h:=axis_probability_normalized (F:=F) C hC χ hχ h2
 have he:(axisProbability (F:=F) C χ)=(fun t=>(natWeight C χ t:F)/(2:F)^n):=by
   funext t;exact axis_probability_nat_ratio C hC χ hχ t h2
 rw[he] at h
 have hfun:(fun t:Vec n=>(natWeight C χ t:F)/(2:F)^n)=(fun t=>(natWeight C χ t:F)*(1/(2:F)^n)):=by funext t;grind
 rw[hfun,sumOn_mul_right,sum_nat_cast] at h
 have hn:=pow_two_nonzero h2 n
 have hh:=congrArg (fun x=>x*(2:F)^n) h
 grind
end Field
theorem axis_weight_total (C:Vec n→Prop)(hC:BitSubspace C)(χ:Vec n→Bool)(hχ:SignCharacter C χ):
 ((allVec n).map (natWeight C χ)).sum=2^n:=by
 have h:=axis_weight_sum_cast (F:=Rat) C hC χ hχ (by decide)
 rw[←natCast_pow_two (F:=Rat)] at h
 exact Rat.ofNat_eq_ofNat.mp h
section Field
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
theorem exact_axis_convex_moment (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(s:Label n→Bool)
 (hc:SignCharacter (axisRestriction L (chosenAxis L)) (residualCharacter L s))(h2:(2:F)≠0)(u:Label n)(hlow:LowQuery u):
 sumOn (allVec n) (fun t=>((natWeight (axisRestriction L (chosenAxis L)) (residualCharacter L s) t:F)/(2:F)^n)*blockMoment L s t u)=StabMoment L s u:=by
 classical
 let C:=axisRestriction L (chosenAxis L)
 let χ:=residualCharacter L s
 let p:=axisProbability (F:=F) C χ
 have hn:=axis_probability_normalized (F:=F) C (axis_restriction_subspace L hL _) χ hc h2
 have hm:=fun a=>axis_moment (F:=F) C χ a h2
 have he:(fun t:Vec n=>(natWeight C χ t:F)/(2:F)^n)=p:=by
   funext t;exact (axis_probability_nat_ratio C (axis_restriction_subspace L hL _) χ hc t h2).symm
 change sumOn (allVec n) (fun t=>((natWeight C χ t:F)/(2:F)^n)*blockMoment L s t u)=_
 have he2:(fun t:Vec n=>((natWeight C χ t:F)/(2:F)^n)*blockMoment L s t u)=(fun t=>p t*blockMoment L s t u):=by
   funext t;rw[←he]
 rw[he2]
 unfold blockMoment
 by_cases hb:InternalBell L u
 · simp only[if_pos hb];rw[sumOn_mul_right,hn];grind
 · simp only[if_neg hb]
   by_cases hr:NoBellSupport L u∧AxisCompatible (chosenAxis L) u
   · simp only[if_pos hr]
     have he:AxisLabel (chosenAxis L) (queryMask u)=u:=axis_mask_eq _ _ hr.2
     rw[hm]
     unfold C χ axisRestriction residualCharacter StabMoment
     rw[he]
   · simp only[if_neg hr]
     have hz:(fun t:Vec n=>p t*0)=(fun _=>0):=by funext t;grind
     rw[hz,sumOn_zero]
     unfold StabMoment
     have hlu:¬L u:=by
       intro hu
       rcases every_low_label_classifies L hi u hu hlow with hres|hbell
       · exact hr ⟨hres,residual_axis_compatible L hi u hu hlow hres⟩
       · exact hb hbell
     rw[if_neg hlu]
end Field
theorem supported_mask_mem {n:Nat}(S:Mask n)(u:Label n)(hu:Supported S u)(i:Fin n)(hi:supportAt u i):
 i∈(List.finRange n).filter S:=by
 rw[List.mem_filter]
 refine ⟨List.mem_finRange i,?_⟩
 cases hs:S i
 · exact False.elim (hi (Prod.ext (hu i hs).1 (hu i hs).2))
 · rfl
theorem support_ne_zero {n:Nat}(u:Label n)(h:∀i,¬supportAt u i):u=zero:=
 label_ext (fun i=>congrArg Prod.fst (no_support_axis u i (h i))) (fun i=>congrArg Prod.snd (no_support_axis u i (h i)))
theorem low_support_from_mask {n:Nat}(S:Mask n)(hS:maskCount S≤2)(u:Label n)(hu:Supported S u):LowQuery u:=by
 classical
 let ls:=(List.finRange n).filter S
 have hlen:ls.length≤2:=hS
 have hm:∀i,supportAt u i→i∈ls:=supported_mask_mem S u hu
 by_cases h0:∀i,¬supportAt u i
 · exact Or.inl (support_ne_zero u h0)
 · have hex:∃i,supportAt u i:=by
     apply Classical.byContradiction;intro h;exact h0 (fun i hi=>h ⟨i,hi⟩)
   obtain ⟨i,hi⟩:=hex
   by_cases h1:∀j,j≠i→¬supportAt u j
   · exact Or.inr (Or.inl ⟨i,hi,h1⟩)
   · have hex:∃j,j≠i∧supportAt u j:=by
       apply Classical.byContradiction;intro h;apply h1;intro j hj huj;exact h ⟨j,hj,huj⟩
     obtain ⟨j,hji,hj⟩:=hex
     refine Or.inr (Or.inr ⟨i,j,Ne.symm hji,hi,hj,?_⟩)
     intro k hki hkj hk
     have hsub:∀x,x∈[i,j,k]→x∈ls:=by
       intro x hx
       simp only[List.mem_cons,List.mem_nil_iff,or_false] at hx
       rcases hx with h|h|h
       · subst x;exact hm i hi
       · subst x;exact hm j hj
       · subst x;exact hm k hk
     have hnd:([i,j,k]:List (Fin n)).Nodup:=by simp[Ne.symm hji,Ne.symm hki,Ne.symm hkj]
     have hh:=List.Nodup.length_le_of_subset hnd hsub
     simp at hh
     omega
section Field
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
theorem density_pauli_expansion (L:Label n→Prop)(S:Mask n)(φ:Label n→F)(hφ:PhaseLaw L φ)(I:F)(hI:I*I= -1)
 (x y:Vec n)(h2:(2:F)≠0):
 densityMatrix L S φ x y=(1/(2:F)^maskCount S)*sumOn (elems (Supported S)) (fun u=>hermitianMoment L S φ I u*labelPhase I u*matrixEntry u x y):=by
 classical
 unfold densityMatrix
 apply congrArg (fun z=>(1/(2:F)^maskCount S)*z)
 have hp:((elems (Supported S)).filter (fun u=>decide (L u))).Perm (elems (On L S)):=
   (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (elems_nodup _)) (elems_nodup _)).mpr (fun u=>by
     rw[List.mem_filter,decide_eq_true_eq,mem_elems,mem_elems];exact ⟨fun h=>⟨h.2,h.1⟩,fun h=>⟨h.2,h.1⟩⟩)
 rw[←sumOn_perm _ _ hp,sumOn_filter]
 apply sumOn_congr
 intro u hu
 rw[physical_hermitian_moment L S φ hφ I hI u ((mem_elems _ _).mp hu) h2]
 have he:decide (L u)=true↔L u:=by simp
 by_cases h:L u
 · rw[if_pos h,if_pos (he.mpr h),phaseSign_correct L φ hφ I hI u h]
 · rw[if_neg h,if_neg (fun hh=>h (he.mp hh))];grind
theorem local_moment_consistency (L:Label n→Prop)(S:Mask n)(φ:Label n→F)(hφ:PhaseLaw L φ)(I:F)(hI:I*I= -1)
 (u:Label n)(hu:Supported S u)(h2:(2:F)≠0):
 hermitianMoment L S φ I u=hermitianMoment L R04EntropyRank.fullMask φ I u:=by
 rw[physical_hermitian_moment L S φ hφ I hI u hu h2,physical_hermitian_moment L _ φ hφ I hI u (R04EntropyRank.full_support _) h2]
theorem normal_convex_matrix_equality (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (hunit:∀u,L u→star (φ u)*φ u=1)(h2:(2:F)≠0):
 ∃B:Vec n→PureBlock n F star,∃w:Vec n→Nat,
 ((allVec n).map w).sum=2^n ∧
 (∀t,(B t).mask=R04EntropyRank.fullMask)∧
 (∀t x y,densityMatrix (B t).labels (B t).mask (B t).phase x y=
 prodOn (List.finRange n) (fun i=>let b:=normalBlock star hstar I hI hsi L hL hi φ hφ hunit t i
   densityMatrix b.labels b.mask b.phase (vRestrict b.mask x) (vRestrict b.mask y)))∧
 (∀S,maskCount S≤2→∀x y,densityMatrix L S φ x y=
 sumOn (allVec n) (fun t=>((w t:F)/(2:F)^n)*densityMatrix (B t).labels S (B t).phase x y)):=by
 classical
 let s:=phaseSign φ I
 let C:=axisRestriction L (chosenAxis L)
 let χ:=residualCharacter L s
 have hc:SignCharacter C χ:=physical_axis_character L hL φ hφ I hI h2 _
 let w:=natWeight C χ
 have hw:((allVec n).map w).sum=2^n:=axis_weight_total C (axis_restriction_subspace L hL _) χ hc
 let B:=fun t=>Classical.choose (normal_partition_product_moments star hstar I hI hsi L hL hi φ hφ hunit t h2)
 have hb:∀t,(B t).mask=R04EntropyRank.fullMask∧
    (∀x y,densityMatrix (B t).labels (B t).mask (B t).phase x y=
      prodOn (List.finRange n) (fun i=>let b:=normalBlock star hstar I hI hsi L hL hi φ hφ hunit t i
        densityMatrix b.labels b.mask b.phase (vRestrict b.mask x) (vRestrict b.mask y)))∧
    (∀u,LowQuery u→hermitianMoment (B t).labels (B t).mask (B t).phase I u=blockMoment L s t u):=fun t=>Classical.choose_spec (normal_partition_product_moments star hstar I hI hsi L hL hi φ hφ hunit t h2)
 refine ⟨B,w,hw,fun t=>(hb t).1,fun t=>(hb t).2.1,?_⟩
 intro S hS x y
 rw[density_pauli_expansion L S φ hφ I hI x y h2]
 have he:(fun t:Vec n=>((w t:F)/(2:F)^n)*densityMatrix (B t).labels S (B t).phase x y)=
   (fun t=>((w t:F)/(2:F)^n)*((1/(2:F)^maskCount S)*sumOn (elems (Supported S)) (fun u=>hermitianMoment (B t).labels S (B t).phase I u*labelPhase I u*matrixEntry u x y))):=by
    funext t;rw[density_pauli_expansion _ _ _ (B t).law I hI x y h2]
 rw[he]
 have hf:(fun t:Vec n=>(w t:F)/(2:F)^n*((1/(2:F)^maskCount S)*sumOn (elems (Supported S)) (fun u=>hermitianMoment (B t).labels S (B t).phase I u*labelPhase I u*matrixEntry u x y)))=
   (fun t=>(1/(2:F)^maskCount S)*sumOn (elems (Supported S)) (fun u=>((w t:F)/(2:F)^n)*(hermitianMoment (B t).labels S (B t).phase I u*labelPhase I u*matrixEntry u x y))):=by
    funext t;rw[sumOn_mul_left];grind
 rw[hf,sumOn_mul_left,sumOn_swap]
 apply congrArg (fun z=>(1/(2:F)^maskCount S)*z)
 apply sumOn_congr
 intro u hu
 have hsu:Supported S u:=(mem_elems _ _).mp hu
 have hlu:LowQuery u:=low_support_from_mask S hS u hsu
 have hterm:(fun t:Vec n=>(w t:F)/(2:F)^n*(hermitianMoment (B t).labels S (B t).phase I u*labelPhase I u*matrixEntry u x y))=
   (fun t=>((w t:F)/(2:F)^n*blockMoment L s t u)*labelPhase I u*matrixEntry u x y):=by
     funext t
     have hm:=local_moment_consistency (B t).labels S (B t).phase (B t).law I hI u hsu h2
     rw[←(hb t).1,(hb t).2.2 u hlu] at hm
     rw[hm];grind
 rw[hterm,sumOn_mul_right,sumOn_mul_right]
 have hsum:=exact_axis_convex_moment (F:=F) L hL hi s hc h2 u hlu
 change sumOn (allVec n) (fun t=>((w t:F)/(2:F)^n)*blockMoment L s t u)=StabMoment L s u at hsum
 rw[hsum,physical_hermitian_moment L S φ hφ I hI u hsu h2]
 rfl
theorem normal_convex_physical_marginals (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (hunit:∀u,L u→star (φ u)*φ u=1)(h2:(2:F)≠0):
 ∃B:Vec n→PureBlock n F star,∃w:Vec n→Nat,
 ((allVec n).map w).sum=2^n ∧
 (∀t,(B t).mask=R04EntropyRank.fullMask)∧
 (∀t x y,densityMatrix (B t).labels (B t).mask (B t).phase x y=
 prodOn (List.finRange n) (fun i=>let b:=normalBlock star hstar I hI hsi L hL hi φ hφ hunit t i
   densityMatrix b.labels b.mask b.phase (vRestrict b.mask x) (vRestrict b.mask y)))∧
 (∀S,maskCount S≤2→∀x y,supportedVec S x→supportedVec S y→
 partialTraceDensity L S φ x y=
 sumOn (allVec n) (fun t=>((w t:F)/(2:F)^n)*partialTraceDensity (B t).labels S (B t).phase x y)):=by
 obtain ⟨B,w,hw,hmask,hprod,hm⟩:=normal_convex_matrix_equality star hstar I hI hsi L hL hi φ hφ hunit h2
 refine ⟨B,w,hw,hmask,hprod,?_⟩
 intro S hs x y hx hy
 rw[partial_trace_stabilizer L S φ x y hx hy h2,hm S hs x y]
 apply sumOn_congr
 intro t _
 rw[partial_trace_stabilizer (B t).labels S (B t).phase x y hx hy h2]
end Field
#print axioms normal_convex_physical_marginals
#print axioms normal_convex_matrix_equality
#print axioms axis_weight_total
#print axioms exact_axis_convex_moment
end R45Convex

