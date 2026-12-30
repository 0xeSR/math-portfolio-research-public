import R04CodeRange_v2
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R04PhysicalCoset
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04ClassicalSecret R04PauliOperator R04FiniteBessel R04ComplexBessel R04Syndrome R04ErasureRank R04PauliBellTrace R04PauliBellOrthogonal R04CodeRange R04FiniteRecovery
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
local instance : NatCast F := Semiring.natCast
theorem act_mul {n:Nat}(p q:Label n)(s:Vec n→F×F)(x:Vec n):
 act p (act q s) x=scaleC (signF (dotBit p.2 q.1)) (act (add p q) s x):=by
 apply Prod.ext
 · exact pauliAction_mul p q (fun y=>(s y).1) x
 · exact pauliAction_mul p q (fun y=>(s y).2) x
theorem act_mulC {n:Nat}(p:Label n)(c:F×F)(s:Vec n→F×F)(x:Vec n):
 act p (fun y=>mulC c (s y)) x=mulC c (act p s x):=by
 unfold act mulC scaleC
 apply Prod.ext <;> grind
theorem error_mul {A:Type}{n:Nat}(p q:Label n)(ψ:A×Vec n→F×F)(ax:A×Vec n):
 errorVec p (errorVec q ψ) ax=scaleC (signF (dotBit p.2 q.1)) (errorVec (add p q) ψ ax):=by
 exact act_mul p q (fun x=>ψ (ax.1,x)) ax.2
theorem coset_phase {A:Type}{n:Nat}(G:Label n→Prop)(c:Label n→F×F)(ψ:A×Vec n→F×F)
 (hCode:∀a,code G c (fun x=>ψ (a,x)))(hUnit:∀g,G g→absSq (c g)=1)
 (u v:Label n)(h: G (add u v)):
 ∃z:F×F,absSq z=1∧∀ax,errorVec u ψ ax=mulC z (errorVec v ψ ax):=by
 let g:=add u v
 let k:F:=signF (dotBit v.2 g.1)
 have hk:k*k=1:=R04PauliBellOrthogonal.sign_square _
 have hvg:add v g=u:=by unfold g;rw[add_comm v (add u v),add_cancel]
 let z:=scaleC k (c g)
 refine ⟨z,?_,?_⟩
 · have hu:=hUnit g h
   unfold z absSq scaleC at *
   grind
 · intro ax
   have hmul:=act_mul v g (fun x=>ψ (ax.1,x)) ax.2
   rw[hvg] at hmul
   have he:act g (fun x=>ψ (ax.1,x))=fun x=>mulC (c g) (ψ (ax.1,x)):=by
     funext x
     exact hCode ax.1 g h x
   rw[he,act_mulC] at hmul
   change mulC (c g) (errorVec v ψ ax)=scaleC k (errorVec u ψ ax) at hmul
   have hRe:=congrArg Prod.fst hmul
   have hIm:=congrArg Prod.snd hmul
   unfold mulC scaleC at hRe hIm
   unfold z mulC scaleC
   apply Prod.ext <;> grind
theorem inner_phase_invariance (im:Bool)(z x y:F×F)(hZ:absSq z=1):
 innerTerm im (mulC z x) (mulC z y)=innerTerm im x y:=by
 unfold absSq at hZ
 cases im <;> unfold innerTerm mulC <;> simp <;> grind
theorem corrected_error_equivalent {A:Type}{n:Nat}(G:Label n→Prop)(hG:Subspace G)
 (c:Label n→F×F)(ψ:A×Vec n→F×F)
 (hCode:∀a,code G c (fun x=>ψ (a,x)))(hUnit:∀g,G g→absSq (c g)=1)
 (E:Mask n)(u r:Label n)(hu:Supported E u)(hr:Supported E r)(hSyn:sameSyndrome G u r):
 let v:=representative (On G E) (add r u)
 annihilator G E (add r u)∧
 ∃z:F×F,absSq z=1∧∀ax,errorVec r (errorVec u ψ) ax=mulC z (errorVec v ψ ax):=by
 dsimp only
 have hAnn:annihilator G E (add r u):=by
   refine ⟨supported_add E r u hr hu,?_⟩
   intro g hg
   rw[add_comm]
   exact (sameSyndrome_add G u r).mp hSyn g hg
 refine ⟨hAnn,?_⟩
 let v:=representative (On G E) (add r u)
 have hRv:representative (On G E) (add r u)=representative (On G E) v:=by
   unfold v
   rw[representative_idem _ (on_subspace G E hG)]
 have hOn:On G E (add (add r u) v):=(representative_eq_iff _ (on_subspace G E hG) _ _).mp hRv
 obtain ⟨z,hZ,hP⟩:=coset_phase G c ψ hCode hUnit (add r u) v hOn.1
 let k:F:=signF (dotBit r.2 u.1)
 have hk:k*k=1:=R04PauliBellOrthogonal.sign_square _
 refine ⟨scaleC k z,?_,?_⟩
 · unfold absSq scaleC at *
   grind
 · intro ax
   rw[error_mul,hP]
   unfold scaleC mulC
   apply Prod.ext <;> grind
#print axioms act_mul
#print axioms act_mulC
#print axioms error_mul
#print axioms coset_phase
#print axioms inner_phase_invariance
#print axioms corrected_error_equivalent
theorem corrected_density_eq {A:Type}{n:Nat}(G:Label n→Prop)(hG:Subspace G)
 (c:Label n→F×F)(ψ:A×Vec n→F×F)
 (hCode:∀a,code G c (fun x=>ψ (a,x)))(hUnit:∀g,G g→absSq (c g)=1)
 (E:Mask n)(u r:Label n)(hu:Supported E u)(hr:Supported E r)(hSyn:sameSyndrome G u r)
 (im:Bool)(ax ay:A×Vec n):
 let v:=representative (On G E) (add r u)
 innerTerm im (errorVec r (errorVec u ψ) ay) (errorVec r (errorVec u ψ) ax)=
 innerTerm im (errorVec v ψ ay) (errorVec v ψ ax):=by
 dsimp only
 obtain ⟨_,z,hz,hv⟩:=corrected_error_equivalent G hG c ψ hCode hUnit E u r hu hr hSyn
 rw[hv ay,hv ax,inner_phase_invariance _ _ _ _ hz]
theorem syndrome_residual_perm {n:Nat}(G:Label n→Prop)(E:Mask n)(r:Label n)(hr:Supported E r):
 ((elems (fun u=>Supported E u∧sameSyndrome G u r)).map (fun u=>add r u)).Perm (elems (annihilator G E)):=by
 apply (List.perm_ext_iff_of_nodup (nodup_map_of_injective _ _ (elems_nodup _) (fun a b _ _ he=>by
   have h:=congrArg (fun z=>add z r) he
   rw[add_comm r a,add_comm r b,add_cancel,add_cancel] at h
   exact h)) (elems_nodup _)).mpr
 intro x
 rw[List.mem_map,mem_elems]
 constructor
 · rintro ⟨u,hu,rfl⟩
   have h:=((mem_elems _ _).mp hu)
   refine ⟨supported_add E r u hr h.1,?_⟩
   intro g hg
   rw[add_comm r u]
   exact (sameSyndrome_add G u r).mp h.2 g hg
 · intro hx
   let u:=add x r
   refine ⟨u,(mem_elems _ _).mpr ⟨supported_add E x r hx.1 hr,?_⟩,?_⟩
   · apply (sameSyndrome_add G u r).mpr
     intro g hg
     unfold u
     rw[add_cancel]
     exact hx.2 g hg
   · unfold u
     rw[add_comm r (add x r),add_cancel]
#print axioms corrected_density_eq
#print axioms syndrome_residual_perm
theorem normalizer_partition_perm {n:Nat}(S N:Label n→Prop)(hS:Subspace S)(hN:Subspace N)(hSN:∀x,S x→N x):
 ((cross (elems (Representatives S N)) (elems S)).map (fun p=>add p.2 p.1)).Perm (elems N):=by
 have hInj:∀(a b:Label n×Label n),a∈cross (elems (Representatives S N)) (elems S)→b∈cross (elems (Representatives S N)) (elems S)→add a.2 a.1=add b.2 b.1→a=b:=by
   rintro ⟨a,k⟩ ⟨b,l⟩ ha hb he
   have ha' := (cross_mem _ _ (a,k)).mp ha
   have hb' := (cross_mem _ _ (b,l)).mp hb
   have hA:Representatives S N a:=(mem_elems _ _).mp ha'.1
   have hB:Representatives S N b:=(mem_elems _ _).mp hb'.1
   have hK:S k:=(mem_elems _ _).mp ha'.2
   have hL:S l:=(mem_elems _ _).mp hb'.2
   change add k a=add l b at he
   have hab:add a b=add k l:=by
     calc
       add a b=add k (add (add k a) b):=by rw[←add_assoc k (add k a) b,←add_assoc k k a,add_self,zero_add]
       _=add k (add (add l b) b):=by rw[he]
       _=add k l:=by rw[add_cancel]
   have hcos:cosetEq S a b:=by unfold cosetEq;rw[hab];exact hS.2 _ _ hK hL
   have hr:=(representative_eq_iff S hS a b).mpr hcos
   rw[hA.2,hB.2] at hr
   subst b
   have hk':k=l:=by
     have hh:=congrArg (fun z=>add z a) he
     simpa only[add_cancel] using hh
   subst l
   rfl
 apply (List.perm_ext_iff_of_nodup (nodup_map_of_injective _ _ (cross_nodup _ _ (elems_nodup _) (elems_nodup _)) hInj) (elems_nodup _)).mpr
 intro x
 rw[List.mem_map,mem_elems]
 constructor
 · rintro ⟨⟨a,k⟩,hm,rfl⟩
   obtain ⟨ha,hk⟩:=(cross_mem _ _ _).mp hm
   exact hN.2 _ _ (hSN _ ((mem_elems _ _).mp hk)) (((mem_elems _ _).mp ha).1)
 · intro hx
   let a:=representative S x
   obtain ⟨k,hk,he⟩:=representative_mem S hS x
   refine ⟨(a,k),(cross_mem _ _ _).mpr ⟨(mem_elems _ _).mpr (representative_in_space S N hS hN hSN x hx),
     (mem_elems _ _).mpr hk⟩,?_⟩
   change add k (representative S x)=x
   rw[he,←add_assoc,add_self,zero_add]
theorem normalizer_rep_sum {n:Nat}(S N:Label n→Prop)(hS:Subspace S)(hN:Subspace N)(hSN:∀x,S x→N x)
 (f:Label n→F):
 sumOn (elems N) (fun x=>f (representative S x))=
 (card S:F)*sumOn (elems (Representatives S N)) f:=by
 have hp:=normalizer_partition_perm S N hS hN hSN
 have he:=sumOn_perm _ _ hp (fun x=>f (representative S x))
 rw[sumOn_map] at he
 rw[←he,sum_cross]
 have hInner:∀a∈elems (Representatives S N),sumOn (elems S) (fun k=>f (representative S (add k a)))=
    (card S:F)*f a:=by
    intro a ha
    have hA:Representatives S N a:=(mem_elems _ _).mp ha
    have hEq:sumOn (elems S) (fun k=>f (representative S (add k a)))=sumOn (elems S) (fun _=>f a):=by
      apply sumOn_congr
      intro k hk
      have hCos:cosetEq S (add k a) a:=by
        unfold cosetEq
        rw[add_cancel]
        exact (mem_elems _ _).mp hk
      rw[(representative_eq_iff S hS _ _).mpr hCos,hA.2]
    rw[hEq,sumOn_const]
    rfl
 have hsum:sumOn (elems (Representatives S N)) (fun a=>sumOn (elems S) (fun k=>f (representative S (add k a))))=
    sumOn (elems (Representatives S N)) (fun a=>(card S:F)*f a):=by
    apply sumOn_congr
    exact hInner
 change sumOn (elems (Representatives S N)) (fun a=>sumOn (elems S) (fun k=>f (representative S (add k a))))=_
 rw[hsum,sumOn_mul_left]
#print axioms normalizer_partition_perm
#print axioms normalizer_rep_sum
theorem corrected_uniform_density_mixture {A:Type}{n:Nat}(G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)
 (c:Label n→F×F)(ψ:A×Vec n→F×F)
 (hCode:∀a,code G c (fun x=>ψ (a,x)))(hUnit:∀g,G g→absSq (c g)=1)
 (E:Mask n)(r:Label n)(hr:Supported E r)(im:Bool)(ax ay:A×Vec n):
 let S:=On G E
 let N:=annihilator G E
 let L:=elems (fun u=>Supported E u∧sameSyndrome G u r)
 let I:=elems (Representatives S N)
 sumOn L (fun u=>innerTerm im (errorVec r (errorVec u ψ) ay) (errorVec r (errorVec u ψ) ax))/(L.length:F)=
 sumOn I (fun v=>innerTerm im (errorVec v ψ ay) (errorVec v ψ ax))/(I.length:F):=by
 dsimp only
 let S:=On G E
 let N:=annihilator G E
 let L:=elems (fun u=>Supported E u∧sameSyndrome G u r)
 let I:=elems (Representatives S N)
 let f:=fun v=>innerTerm im (errorVec v ψ ay) (errorVec v ψ ax)
 have hS:Subspace S:=on_subspace G E hG
 have hN:Subspace N:=annihilator_subspace G E
 have hSN:∀x,S x→N x:=on_in_annihilator G E hIso
 have he:sumOn L (fun u=>innerTerm im (errorVec r (errorVec u ψ) ay) (errorVec r (errorVec u ψ) ax))=
     sumOn L (fun u=>f (representative S (add r u))):=by
   apply sumOn_congr
   intro u hu
   have hu':Supported E u∧sameSyndrome G u r:=(mem_elems _ _).mp hu
   exact corrected_density_eq G hG c ψ hCode hUnit E u r hu'.1 hr hu'.2 im ax ay
 have hp:=syndrome_residual_perm G E r hr
 have hsum:=sumOn_perm _ _ hp (fun x=>f (representative S x))
 rw[sumOn_map] at hsum
 change sumOn L (fun u=>f (representative S (add r u)))=sumOn (elems N) (fun x=>f (representative S x)) at hsum
 have hNorm:=normalizer_rep_sum S N hS hN hSN f
 have hL:L.length=card N:=by
   have hh:=hp.length_eq
   simpa only[List.length_map,card] using hh
 have hCard:card N=I.length*card S:=(representative_partition S N hS hN hSN).symm
 have hSize:0<card S:=by
   rw[card_eq_pow_rank _ hS];exact Nat.pow_pos (by decide)
 have hPos:(0:F)<(card S:F):=cast_pos _ hSize
 have hIpos:0<I.length:=by
   change 0<card (Representatives (On G E) (annihilator G E))
   rw[erased_rank_card G E hG hIso]
   exact Nat.pow_pos (by decide)
 have hIPosF:(0:F)<(I.length:F):=cast_pos _ hIpos
 change sumOn L _/(L.length:F)=sumOn I f/(I.length:F)
 rw[he,hsum,hNorm,hL,hCard,Semiring.natCast_mul]
 change (card S:F)*sumOn I f/((I.length:F)*(card S:F))=sumOn I f/(I.length:F)
 grind
#print axioms corrected_uniform_density_mixture
end R04PhysicalCoset
