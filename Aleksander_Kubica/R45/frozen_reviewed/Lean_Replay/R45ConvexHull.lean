import R45Convex
namespace R45ConvexHull
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04PauliOperator R45NormalForm R45Bell R45BellProjector R45AxisFourier R45MomentAssembly R45HermitianSign R45Product R45Blocks R45Partition R45ProductMoment R45Convex
variable {F G:Type}[Field F][Field G]
local instance : NatCast F:=Semiring.natCast
local instance : NatCast G:=Semiring.natCast
structure ScalarInclusion (j:G→F):Prop where
 zero:j 0=0
 one:j 1=1
 add:∀a b,j (a+b)=j a+j b
 mul:∀a b,j (a*b)=j a*j b
 div:∀a b,j (a/b)=j a/j b
theorem inclusion_nat (j:G→F)(hj:ScalarInclusion j)(n:Nat):j (n:G)=(n:F):=by
 induction n with
 | zero=>rw[Semiring.natCast_zero,Semiring.natCast_zero,hj.zero]
 | succ n ih=>rw[Semiring.natCast_succ,Semiring.natCast_succ,hj.add,ih,hj.one]
theorem inclusion_pow_two (j:G→F)(hj:ScalarInclusion j)(n:Nat):j ((2:G)^n)=(2:F)^n:=by
 have h:j 2=2:=by
   have hG:(2:G)=1+1:=by grind
   have hF:(2:F)=1+1:=by grind
   rw[hG,hF,hj.add,hj.one]
 induction n with
 | zero=>rw[Semiring.pow_zero,Semiring.pow_zero,hj.one]
 | succ n ih=>rw[Semiring.pow_succ,Semiring.pow_succ,hj.mul,h,ih]
theorem inclusion_weight (j:G→F)(hj:ScalarInclusion j)(n k:Nat)(r:G):
 j (r*((k:G)/(2:G)^n))=j r*((k:F)/(2:F)^n):=by rw[hj.mul,hj.div,inclusion_nat j hj,inclusion_pow_two j hj]
theorem dyadic_weights_normalized (w:Vec n→Nat)(h:((allVec n).map w).sum=2^n)(h2:(2:G)≠0):
 sumOn (allVec n) (fun t=>(w t:G)/(2:G)^n)=1:=by
 have he:(fun t:Vec n=>(w t:G)/(2:G)^n)=(fun t=>(w t:G)*(1/(2:G)^n)):=by funext t;grind
 rw[he,sumOn_mul_right,sum_nat_cast,h,natCast_pow_two]
 have hn:=pow_two_nonzero h2 n
 grind
section Ordered
variable [LE G][LT G][Std.IsLinearOrder G][Std.LawfulOrderLT G][OrderedRing G]
theorem nat_nonnegative (k:Nat):0≤(k:G):=by
 induction k with
 | zero=>rw[Semiring.natCast_zero];grind
 | succ k ih=>rw[Semiring.natCast_succ];grind
theorem pow_two_positive (n:Nat):0<(2:G)^n:=by
 induction n with
 | zero=>rw[Semiring.pow_zero];grind
 | succ n ih=>rw[Semiring.pow_succ];exact OrderedRing.mul_pos ih (by grind)
theorem dyadic_weight_nonnegative (n k:Nat):0≤(k:G)/(2:G)^n:=by
 have hi:0≤((2:G)^n)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by have h:=pow_two_positive (G:=G) n;grind)
 have he:(k:G)/(2:G)^n=(k:G)*((2:G)^n)⁻¹:=by rw[Field.div_eq_mul_inv]
 rw[he];exact OrderedRing.mul_nonneg (nat_nonnegative k) hi
theorem finite_mixture_normal_form (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (j:G→F)(hj:ScalarInclusion j)(h2:(2:F)≠0)(m:Nat)
 (A:Fin m→PureBlock n F star)(_hA:∀i,(A i).mask=R04EntropyRank.fullMask)
 (r:Fin m→G)(hr:∀i,0≤r i)(hrsum:sumOn (List.finRange m) r=1):
 ∃B:Fin m→Vec n→PureBlock n F star,∃q:Fin m→Vec n→G,
 (∀i t,0≤q i t)∧
 sumOn (List.finRange m) (fun i=>sumOn (allVec n) (q i))=1∧
 (∀i t,(B i t).mask=R04EntropyRank.fullMask)∧
 (∀i t x y,densityMatrix (B i t).labels (B i t).mask (B i t).phase x y=
 prodOn (List.finRange n) (fun k=>let b:=normalBlock star hstar I hI hsi (A i).labels (A i).subspace (A i).isotropic (A i).phase (A i).law (A i).unit t k
   densityMatrix b.labels b.mask b.phase (vRestrict b.mask x) (vRestrict b.mask y)))∧
 (∀S,maskCount S≤2→∀x y,supportedVec S x→supportedVec S y→
 sumOn (List.finRange m) (fun i=>j (r i)*partialTraceDensity (A i).labels S (A i).phase x y)=
 sumOn (List.finRange m) (fun i=>sumOn (allVec n) (fun t=>j (q i t)*partialTraceDensity (B i t).labels S (B i t).phase x y))):=by
 classical
 let result:=fun i=>normal_convex_physical_marginals star hstar I hI hsi (A i).labels (A i).subspace (A i).isotropic (A i).phase (A i).law (A i).unit h2
 let B:=fun i=>Classical.choose (result i)
 let w:=fun i=>Classical.choose (Classical.choose_spec (result i))
 have hB:=fun i=>Classical.choose_spec (Classical.choose_spec (result i))
 let q:=fun i t=>r i*((w i t:G)/(2:G)^n)
 refine ⟨B,q,?_,?_,?_,?_,?_⟩
 · intro i t;exact OrderedRing.mul_nonneg (hr i) (dyadic_weight_nonnegative n (w i t))
 · have he:(fun i:Fin m=>sumOn (allVec n) (q i))=r:=by
      funext i
      unfold q
      rw[sumOn_mul_left,dyadic_weights_normalized (w i) (hB i).1 (by grind)]
      grind
   rw[he,hrsum]
 · exact fun i t=>(hB i).2.1 t
 · exact fun i t x y=>(hB i).2.2.1 t x y
 · intro S hs x y hx hy
   apply sumOn_congr
   intro i _
   rw[(hB i).2.2.2 S hs x y hx hy,←sumOn_mul_left]
   apply sumOn_congr
   intro t _
   unfold q
   rw[inclusion_weight j hj n (w i t) (r i)]
   grind
abbrev MarginalData (n:Nat)(F:Type):=Mask n→Vec n→Vec n→F
def StabilizerHull (star:F→F)(j:G→F)(D:MarginalData n F):Prop:=
 ∃α:Type,∃l:List α,∃r:α→G,∃A:α→PureBlock n F star,
 (∀a,a∈l→0≤r a)∧sumOn l r=1∧(∀a,a∈l→(A a).mask=R04EntropyRank.fullMask)∧
 ∀S,maskCount S≤2→∀x y,supportedVec S x→supportedVec S y→
 D S x y=sumOn l (fun a=>j (r a)*partialTraceDensity (A a).labels S (A a).phase x y)
noncomputable def blockGlobalMatrix (star:F→F)(l:List (PureBlock n F star))(x y:Vec n):F:=
 prodOn l (fun b=>densityMatrix b.labels b.mask b.phase (vRestrict b.mask x) (vRestrict b.mask y))
def AllowedBlock (star:F→F)(b:PureBlock n F star):Prop:=maskCount b.mask≤1∨(maskCount b.mask=2∧∀i,b.mask i=true→∀u,b.labels u→Supported (singletonMask i) u→u=zero)
def BlockHull (star:F→F)(j:G→F)(D:MarginalData n F):Prop:=
 ∃α:Type,∃l:List α,∃r:α→G,∃A:α→List (PureBlock n F star),
 (∀a,a∈l→0≤r a)∧sumOn l r=1∧
 (∀a,a∈l→(A a).Pairwise (fun x y=>Disjoint x.mask y.mask)∧
  maskUnion ((A a).map PureBlock.mask)=R04EntropyRank.fullMask∧
  (∀b,b∈A a→AllowedBlock star b))∧
 ∀S,maskCount S≤2→∀x y,supportedVec S x→supportedVec S y→
 D S x y=sumOn l (fun a=>j (r a)*R04ActualRouting.partialMatrix (compMask S) (blockGlobalMatrix star (A a)) x y)
omit [LT G] [Std.IsLinearOrder G] [Std.LawfulOrderLT G] [OrderedRing G] in
theorem block_hull_subset (star:F→F)(hstar:StarField star)(j:G→F)(D:MarginalData n F)(h2:(2:F)≠0)
 (h:BlockHull star j D):StabilizerHull star j D:=by
 classical
 obtain ⟨α,l,r,A,hr,hn,hA,hD⟩:=h
 let p:=fun a=>if ha:a∈l then Classical.choose (block_partition_product star hstar (A a) (hA a ha).1 h2)
    else emptyBlock n star hstar
 have hp:∀a,a∈l→(p a).mask=R04EntropyRank.fullMask∧∀x y,
   densityMatrix (p a).labels (p a).mask (p a).phase x y=blockGlobalMatrix star (A a) x y:=by
   intro a ha
   unfold p
   rw[dif_pos ha]
   obtain ⟨hm,hmat⟩:=Classical.choose_spec (block_partition_product star hstar (A a) (hA a ha).1 h2)
   have hfull:=hm.trans (hA a ha).2.1
   refine ⟨hfull,?_⟩
   intro x y
   have hx:supportedVec (Classical.choose (block_partition_product star hstar (A a) (hA a ha).1 h2)).mask x:=by rw[hfull];exact R45AxisFourier.full_support _
   have hy:supportedVec (Classical.choose (block_partition_product star hstar (A a) (hA a ha).1 h2)).mask y:=by rw[hfull];exact R45AxisFourier.full_support _
   exact hmat x y hx hy
 refine ⟨α,l,r,p,hr,hn,fun a ha=>(hp a ha).1,?_⟩
 intro S hs x y hx hy
 rw[hD S hs x y hx hy]
 apply sumOn_congr
 intro a ha
 apply congrArg (fun z=>j (r a)*z)
 unfold R04ActualRouting.partialMatrix partialTraceDensity
 apply sumOn_congr
 intro t _
 have hh:=(hp a ha).2 (vxor x t) (vxor y t)
 rw[(hp a ha).1] at hh
 exact hh.symm
theorem normal_block_allowed (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (hunit:∀u,L u→star (φ u)*φ u=1)(t:Vec n)(i:Fin n):
 AllowedBlock star (normalBlock star hstar I hI hsi L hL hi φ hφ hunit t i):=by
 classical
 unfold normalBlock
 by_cases h:BellSite L i
 · rw[dif_pos h]
   by_cases ho:owner L i=i
   · rw[if_pos ho]
     right
     refine ⟨pair_mask_count i (mate L i) (bell_ne L _ _ (mate_has_bell L i h)),?_⟩
     intro k hk u hu hs
     change pairMask i (mate L i) k=true at hk
     have he:k=i∨k=mate L i:=by simpa[pairMask] using hk
     rcases he with he|he <;> subst k
     · exact bell_single_only_zero L hi i (mate L i) (mate_has_bell L i h) u ⟨hu.1,hs⟩
     · exact bell_single_only_zero L hi (mate L i) i (bell_swap L hi i _ (mate_has_bell L i h)) u ⟨hu.1,hs⟩
   · rw[if_neg ho]
     left;change maskCount (emptyMask n)≤1;rw[empty_count];omega
 · rw[dif_neg h];left;change maskCount (singletonMask i)≤1;rw[singleton_mask_count];omega
theorem stabilizer_hull_subset (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (j:G→F)(hj:ScalarInclusion j)(D:MarginalData n F)(h2:(2:F)≠0)
 (h:StabilizerHull star j D):BlockHull star j D:=by
 classical
 obtain ⟨α,l,r,A,hr,hn,hA,hD⟩:=h
 let res:=fun a=>normal_convex_physical_marginals star hstar I hI hsi (A a).labels (A a).subspace (A a).isotropic (A a).phase (A a).law (A a).unit h2
 let B:=fun a=>Classical.choose (res a)
 let w:=fun a=>Classical.choose (Classical.choose_spec (res a))
 have hB:=fun a=>Classical.choose_spec (Classical.choose_spec (res a))
 let q:=fun atv:α×Vec n=>r atv.1*((w atv.1 atv.2:G)/(2:G)^n)
 let p:=fun atv:α×Vec n=>(List.finRange n).map (normalBlock star hstar I hI hsi (A atv.1).labels (A atv.1).subspace (A atv.1).isotropic (A atv.1).phase (A atv.1).law (A atv.1).unit atv.2)
 let k:=cross l (allVec n)
 have hk:∀atv,atv∈k↔atv.1∈l ∧ atv.2∈allVec n:=by
   intro atv
   rcases atv with ⟨a,t⟩
   unfold k cross
   simp
 have hs:∀f:(α×Vec n)→G,sumOn k f=sumOn l (fun a=>sumOn (allVec n) (fun t=>f (a,t))):=by
   intro f
   unfold k cross
   rw[R04FlaggedEntropy.sumOn_flatMap]
   apply sumOn_congr;intro a _;rw[sumOn_map];rfl
 have hsF:∀f:(α×Vec n)→F,sumOn k f=sumOn l (fun a=>sumOn (allVec n) (fun t=>f (a,t))):=by
   intro f
   unfold k cross
   rw[R04FlaggedEntropy.sumOn_flatMap]
   apply sumOn_congr;intro a _;rw[sumOn_map];rfl
 refine ⟨α×Vec n,k,q,p,?_,?_,?_,?_⟩
 · intro atv ha;exact OrderedRing.mul_nonneg (hr atv.1 ((hk atv).mp ha).1) (dyadic_weight_nonnegative n (w atv.1 atv.2))
 · rw[hs]
   have he:(fun a:α=>sumOn (allVec n) (fun t=>q (a,t)))=r:=by
     funext a
     change sumOn (allVec n) (fun t=>r a*((w a t:G)/(2:G)^n))=r a
     rw[sumOn_mul_left,dyadic_weights_normalized (w a) (hB a).1 (by grind)];grind
   rw[he,hn]
 · intro atv _
   let f:=normalBlock star hstar I hI hsi (A atv.1).labels (A atv.1).subspace (A atv.1).isotropic (A atv.1).phase (A atv.1).law (A atv.1).unit atv.2
   have hm:∀i,(f i).mask=ownerMask (A atv.1).labels i:=normal_block_mask star hstar I hI hsi _ _ _ _ _ _ _
   refine ⟨?_,?_,?_⟩
   · change ((List.finRange n).map f).Pairwise _
     apply mapped_pairwise _ _ (List.nodup_finRange n) _
     intro i j hij;rw[hm,hm];exact owner_masks_disjoint _ i j hij
   · change maskUnion (((List.finRange n).map f).map PureBlock.mask)=_
     rw[List.map_map]
     have he:(List.finRange n).map (PureBlock.mask∘f)=(List.finRange n).map (ownerMask (A atv.1).labels):=by apply List.map_congr_left;intro i _;exact hm i
     rw[he,owner_masks_cover]
   · intro b hb
     change b∈(List.finRange n).map f at hb
     obtain ⟨i,_,rfl⟩:=List.mem_map.mp hb
     exact normal_block_allowed star hstar I hI hsi _ _ _ _ _ _ _ i
 · intro S hs' x y hx hy
   rw[hD S hs' x y hx hy,hsF]
   apply sumOn_congr
   intro a ha
   rw[(hB a).2.2.2 S hs' x y hx hy,←sumOn_mul_left]
   apply sumOn_congr
   intro t _
   unfold q
   rw[inclusion_weight j hj n (w a t) (r a)]
   have hmat:partialTraceDensity (B a t).labels S (B a t).phase x y=R04ActualRouting.partialMatrix (compMask S) (blockGlobalMatrix star (p (a,t))) x y:=by
     unfold partialTraceDensity R04ActualRouting.partialMatrix
     apply sumOn_congr
     intro z _
     have hb:=(hB a).2.2.1 t (vxor x z) (vxor y z)
     rw[(hB a).2.1 t] at hb
     rw[hb]
     unfold blockGlobalMatrix p
     rw[prod_map];rfl
   rw[hmat]
   grind
theorem exact_two_local_convex_hull (star:F→F)(hstar:StarField star)(I:F)(hI:I*I= -1)(hsi:star I= -I)
 (j:G→F)(hj:ScalarInclusion j)(D:MarginalData n F)(h2:(2:F)≠0):
 StabilizerHull star j D↔BlockHull star j D:=
 ⟨stabilizer_hull_subset star hstar I hI hsi j hj D h2,block_hull_subset star hstar j D h2⟩
omit [LT G] [Std.IsLinearOrder G] [Std.LawfulOrderLT G] [OrderedRing G] in
theorem allowed_two_single_maxmixed (star:F→F)(b:PureBlock n F star)(h:AllowedBlock star b)(h2:maskCount b.mask=2)
 (i:Fin n)(hi:b.mask i=true)(x y:Vec n):
 densityMatrix b.labels (singletonMask i) b.phase x y=(1/2)*matrixEntry zero x y:=by
 classical
 have he:∀u,b.labels u→Supported (singletonMask i) u→u=zero:=by
   rcases h with h|h
   · omega
   · exact h.2 i hi
 have hp:(elems (On b.labels (singletonMask i))).Perm [zero]:=
   (List.perm_ext_iff_of_nodup (elems_nodup _) (by simp)).mpr (fun u=>by
     rw[mem_elems,List.mem_singleton];constructor
     · intro hu;exact he u hu.1 hu.2
     · intro hu;subst u;exact ⟨b.subspace.1,supported_zero _⟩)
 unfold densityMatrix
 rw[singleton_mask_count,Semiring.pow_one,sumOn_perm _ _ hp,sumOn,sumOn,b.law.1]
 grind
end Ordered
section Pure
theorem full_block_idempotent (star:F→F)(b:PureBlock n F star)(h2:(2:F)≠0)(ψ:Vec n→F)(x:Vec n):
 densityAction b.labels b.mask b.phase (densityAction b.labels b.mask b.phase ψ) x=densityAction b.labels b.mask b.phase ψ x:=by
 have hc:card (On b.labels b.mask)=(2:Nat)^maskCount b.mask:=by
   rw[card_eq _ _ (fun u=>⟨fun h=>h.1,fun h=>⟨h,b.support u h⟩⟩),card_eq_pow_rank b.labels b.subspace,b.pure]
 rw[density_square _ _ b.subspace _ b.law,hc,natCast_pow_two]
 have hn:=pow_two_nonzero h2 (maskCount b.mask);grind
theorem full_block_rank_one_eigenlist (star:F→F)(b:PureBlock n F star)(h2:(2:F)≠0)
 (hchar:∀k:Nat,(k:F)=1→k=1)(values:List F)(he:EigenList b.labels b.mask b.phase values):
 values.length=2^maskCount b.mask∧(open Classical in (values.filter (fun x=>decide (x=1))).length=1):=by
 classical
 refine ⟨he.1.trans (listSupportedVec_length b.mask),?_⟩
 have hrank:rank (On b.labels b.mask)=maskCount b.mask:=by
   unfold rank
   rw[card_eq _ _ (fun u=>⟨fun h=>h.1,fun h=>⟨h,b.support u h⟩⟩),card_eq_pow_rank b.labels b.subspace,Nat.log2_two_pow,b.pure]
 have hent:entropyBits b.labels b.mask=0:=by unfold entropyBits;rw[hrank];omega
 have hz:∀lam,lam∈values→lam=0∨lam=1:=by
   intro lam hl
   obtain ⟨ψ,hNZ,hψ⟩:=he.2.2 lam hl
   have ht:=actual_density_spectral_values b.labels b.mask b.subspace b.isotropic b.phase b.law h2 ψ lam hNZ hψ
   rw[hent,Semiring.pow_zero] at ht
   rcases ht with h|h
   · exact Or.inl h
   · exact Or.inr (by rw[h];grind)
 have hsum:sumOn values (fun x=>x)=1:=he.2.1.trans (density_trace_one b.labels b.mask b.subspace b.phase b.law h2)
 have hh:sumOn values (fun x=>x)=sumOn (values.filter (fun x=>decide (x=1))) (fun _=>1):=by
   rw[sumOn_filter];apply sumOn_congr;intro x hx
   rcases hz x hx with h|h
   · rw[h,if_neg (by grind)]
   · rw[h];simp
 rw[hh,sumOn_const] at hsum
 apply hchar
 grind
end Pure
#print axioms full_block_rank_one_eigenlist
#print axioms exact_two_local_convex_hull
#print axioms finite_mixture_normal_form
end R45ConvexHull

