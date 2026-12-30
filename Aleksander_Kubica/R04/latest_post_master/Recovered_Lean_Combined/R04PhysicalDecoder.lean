import R04PhysicalCoset
import R04ActualProjector_v2
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R04PhysicalDecoder
open Lean.Grind R04Finite R04PauliOperator R04FiniteBessel R04ComplexBessel R04FiniteRecovery R04IsometricRecovery R04CodeRange R04PhysicalCoset R04PauliBellOrthogonal R04PauliBellTrace SyncPauli R04CSS R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04ClassicalSecret R04ErasureRank R04Syndrome R04ActualFiniteFidelity R04FiniteFlaggedFidelity R04DyadicChord R04ActualProjector R04Multiblock R04AverageErasure
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
local instance : NatCast F := Semiring.natCast
def applyK {Y A:Type}(L:List Y)(K:A→Y→F×F)(s:Y→F×F)(a:A):F×F:=
 (sumOn L (fun y=>(K a y).1*(s y).1-(K a y).2*(s y).2),
  sumOn L (fun y=>(K a y).1*(s y).2+(K a y).2*(s y).1))
def compressK {A B Y:Type}(L:List Y)(U:B→Y→F×F)(K:A→Y→F×F)(a:A)(b:B):F×F:=applyK L K (U b) a
def physicalTP {A Y J:Type}(R:List A)(L:List Y)(Js:List J)(K:J→A→Y→F×F):Prop:=
 ∀s:Y→F×F,sumOn Js (fun j=>sumOn R (fun a=>absSq (applyK L (K j) s a)))=realInner L s s
theorem compression_tp {A B Y J:Type}[DecidableEq B]
 (R:List A)(M:List B)(L:List Y)(Js:List J)(U:B→Y→F×F)(hU:ComplexOrthonormal L M U)
 (K:J→A→Y→F×F)(hK:physicalTP R L Js K):
 tracePreservingDiagonal R M Js (fun j=>compressK L U (K j)):=by
 intro b hb
 have h:=hK (U b)
 have hn:realInner L (U b) (U b)=1:=by simpa using (hU b hb b hb).1
 rw[hn] at h
 exact h
theorem applyK_mulC {A Y:Type}(L:List Y)(K:A→Y→F×F)(s:Y→F×F)(c:F×F)(a:A):
 applyK L K (fun y=>mulC c (s y)) a=mulC c (applyK L K s a):=by
 unfold applyK mulC
 apply Prod.ext
 · change sumOn L _=c.1*sumOn L _-c.2*sumOn L _
   rw[←sumOn_mul_left,←sumOn_mul_left,←sum_sub]
   apply sumOn_congr
   intro y _
   grind
 · change sumOn L _=c.1*sumOn L _+c.2*sumOn L _
   rw[←sumOn_mul_left,←sumOn_mul_left,←sumOn_add]
   apply sumOn_congr
   intro y _
   grind
theorem physical_amplitude_phase {A Y:Type}(R:List A)(L:List Y)(K:A→Y→F×F)(s:A×Y→F×F)(c:F×F):
 (krausAmplitudeRe R L K (fun ax=>mulC c (s ax)),krausAmplitudeIm R L K (fun ax=>mulC c (s ax)))=
 mulC c (krausAmplitudeRe R L K s,krausAmplitudeIm R L K s):=by
 unfold krausAmplitudeRe krausAmplitudeIm mulC
 apply Prod.ext
 · change sumOn (cross R L) _=c.1*sumOn (cross R L) _-c.2*sumOn (cross R L) _
   rw[←sumOn_mul_left,←sumOn_mul_left,←sum_sub]
   apply sumOn_congr
   intro y _
   grind
 · change sumOn (cross R L) _=c.1*sumOn (cross R L) _+c.2*sumOn (cross R L) _
   rw[←sumOn_mul_left,←sumOn_mul_left,←sumOn_add]
   apply sumOn_congr
   intro y _
   grind
theorem absSq_phase (c z:F×F)(hc:absSq c=1):absSq (mulC c z)=absSq z:=by
 unfold absSq mulC at *
 grind
#print axioms compression_tp
#print axioms applyK_mulC
#print axioms physical_amplitude_phase
#print axioms absSq_phase
theorem amplitude_compress_re {A B Y:Type}(R:List A)(M:List B)(L:List Y)
 (U:B→Y→F×F)(K:A→Y→F×F)(v:A×B→F×F):
 krausAmplitudeRe R L K (liftCode M U v)=krausAmplitudeRe R M (compressK L U K) v:=by
 unfold krausAmplitudeRe
 rw[sum_cross,sum_cross]
 apply sumOn_congr
 intro a _
 have he:(fun y=>(K a y).1*(liftCode M U v (a,y)).1-(K a y).2*(liftCode M U v (a,y)).2)=
   (fun y=>sumOn M (fun b=>(K a y).1*((U b y).1*(v (a,b)).1-(U b y).2*(v (a,b)).2)-
      (K a y).2*((U b y).1*(v (a,b)).2+(U b y).2*(v (a,b)).1))) :=by
     funext y
     change (K a y).1*sumOn M _-(K a y).2*sumOn M _=_
     rw[←sumOn_mul_left,←sumOn_mul_left,←sum_sub]
 rw[he,sumOn_swap]
 apply sumOn_congr
 intro b _
 unfold compressK applyK
 change sumOn L _=sumOn L _*(v (a,b)).1-sumOn L _*(v (a,b)).2
 rw[←sumOn_mul_right,←sumOn_mul_right,←sum_sub]
 apply sumOn_congr
 intro y _
 grind
theorem amplitude_compress_im {A B Y:Type}(R:List A)(M:List B)(L:List Y)
 (U:B→Y→F×F)(K:A→Y→F×F)(v:A×B→F×F):
 krausAmplitudeIm R L K (liftCode M U v)=krausAmplitudeIm R M (compressK L U K) v:=by
 unfold krausAmplitudeIm
 rw[sum_cross,sum_cross]
 apply sumOn_congr
 intro a _
 have he:(fun y=>(K a y).1*(liftCode M U v (a,y)).2+(K a y).2*(liftCode M U v (a,y)).1)=
   (fun y=>sumOn M (fun b=>(K a y).1*((U b y).1*(v (a,b)).2+(U b y).2*(v (a,b)).1)+
      (K a y).2*((U b y).1*(v (a,b)).1-(U b y).2*(v (a,b)).2))) :=by
     funext y
     change (K a y).1*sumOn M _+(K a y).2*sumOn M _=_
     rw[←sumOn_mul_left,←sumOn_mul_left,←sumOn_add]
 rw[he,sumOn_swap]
 apply sumOn_congr
 intro b _
 unfold compressK applyK
 change sumOn L _=sumOn L _*(v (a,b)).2+sumOn L _*(v (a,b)).1
 rw[←sumOn_mul_right,←sumOn_mul_right,←sumOn_add]
 apply sumOn_congr
 intro y _
 grind
#print axioms amplitude_compress_re
#print axioms amplitude_compress_im
def physicalScore {A Y J:Type}(R:List A)(L:List Y)(Js:List J)(K:J→A→Y→F×F)(s:A×Y→F×F):F:=
 sumOn Js (fun j=>absSq (krausAmplitudeRe R L (K j) s,krausAmplitudeIm R L (K j) s))
theorem score_phase {A Y J:Type}(R:List A)(L:List Y)(Js:List J)(K:J→A→Y→F×F)(s:A×Y→F×F)(c:F×F)(hc:absSq c=1):
 physicalScore R L Js K (fun ay=>mulC c (s ay))=physicalScore R L Js K s:=by
 unfold physicalScore
 apply sumOn_congr
 intro j _
 rw[physical_amplitude_phase,absSq_phase _ _ hc]
theorem score_compression {A B Y J:Type}(R:List A)(M:List B)(L:List Y)(Js:List J)
 (U:B→Y→F×F)(K:J→A→Y→F×F)(v:A×B→F×F):
 physicalScore R L Js K (liftCode M U v)=physicalScore R M Js (fun j=>compressK L U (K j)) v:=by
 unfold physicalScore
 apply sumOn_congr
 intro j _
 rw[amplitude_compress_re,amplitude_compress_im]
theorem corrected_score_avg {A J:Type}{n:Nat}(R:List A)(Js:List J)(K:J→A→Vec n→F×F)
 (G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)(c:Label n→F×F)(ψ:A×Vec n→F×F)
 (hCode:∀a,code G c (fun x=>ψ (a,x)))(hUnit:∀g,G g→absSq (c g)=1)
 (E:Mask n)(r:Label n)(hr:Supported E r):
 let S:=On G E
 let N:=annihilator G E
 let L:=elems (fun u=>Supported E u∧sameSyndrome G u r)
 let I:=elems (Representatives S N)
 sumOn L (fun u=>physicalScore R (allStates n) Js K (errorVec r (errorVec u ψ)))/(L.length:F)=
 sumOn I (fun v=>physicalScore R (allStates n) Js K (errorVec v ψ))/(I.length:F):=by
 dsimp only
 let S:=On G E
 let N:=annihilator G E
 let L:=elems (fun u=>Supported E u∧sameSyndrome G u r)
 let I:=elems (Representatives S N)
 let f:=fun v=>physicalScore R (allStates n) Js K (errorVec v ψ)
 have hS:Subspace S:=on_subspace G E hG
 have hN:Subspace N:=annihilator_subspace G E
 have hSN:∀x,S x→N x:=on_in_annihilator G E hIso
 have he:sumOn L (fun u=>physicalScore R (allStates n) Js K (errorVec r (errorVec u ψ)))=
    sumOn L (fun u=>f (representative S (add r u))):=by
   apply sumOn_congr
   intro u hu
   have hu':Supported E u∧sameSyndrome G u r:=(mem_elems _ _).mp hu
   obtain ⟨_,z,hz,hv⟩:=corrected_error_equivalent G hG c ψ hCode hUnit E u r hu'.1 hr hu'.2
   have hψ:errorVec r (errorVec u ψ)=(fun ax=>mulC z (errorVec (representative S (add r u)) ψ ax)):=funext hv
   rw[hψ,score_phase _ _ _ _ _ _ hz]
 have hp:=syndrome_residual_perm G E r hr
 have hsum:=sumOn_perm _ _ hp (fun x=>f (representative S x))
 rw[sumOn_map] at hsum
 change sumOn L (fun u=>f (representative S (add r u)))=sumOn (elems N) (fun x=>f (representative S x)) at hsum
 have hNorm:=normalizer_rep_sum S N hS hN hSN f
 have hL:L.length=card N:=by
   have hh:=hp.length_eq
   simpa only[List.length_map,card] using hh
 have hCard:card N=I.length*card S:=(representative_partition S N hS hN hSN).symm
 have hSize:0<card S:=by rw[card_eq_pow_rank _ hS];exact Nat.pow_pos (by decide)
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
#print axioms score_phase
#print axioms score_compression
#print axioms corrected_score_avg
theorem physical_fixed_syndrome_bound {A B J:Type}[DecidableEq B]{n:Nat}
 (R:List A)(M:List B)(Js:List J)(ψ:A×Vec n→F×F)
 (G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)(φ:Bool→Label n→F)(c:Label n→F×F)
 (hDensity:∀im,reducedComponent R im ψ=densityMatrix G fullMask (φ im))
 (hNorm:realInner (cross R (allStates n)) ψ ψ=1)(hImag:imagInner (cross R (allStates n)) ψ ψ=0)
 (hCode:∀a,code G c (fun x=>ψ (a,x)))(hUnit:∀g,G g→absSq (c g)=1)
 (hD:R.length=M.length)(hR:0<R.length)(hM:M.Nodup)
 (U:B→Vec n→F×F)(hU:ComplexOrthonormal (allStates n) M U)
 (E:Mask n)(r:Label n)(hr:Supported E r)
 (v:Label n→A×B→F×F)(hLift:∀i∈logicalClasses G E,liftCode M U (v i)=errorVec i ψ)
 (K:J→A→Vec n→F×F)(hK:physicalTP R (allStates n) Js K):
 let L:=elems (fun u=>Supported E u∧sameSyndrome G u r)
 sumOn L (fun u=>physicalScore R (allStates n) Js K (errorVec r (errorVec u ψ)))/
 ((R.length:F)*(L.length:F)) ≤dyadic (erasedLogicalRank G E):=by
 dsimp only
 let L:=elems (fun u=>Supported E u∧sameSyndrome G u r)
 let I:=logicalClasses G E
 let Kc:=fun j=>compressK (allStates n) U (K j)
 have hAvg:=corrected_score_avg R Js K G hG hIso c ψ hCode hUnit E r hr
 dsimp only at hAvg
 change sumOn L _/(L.length:F)=sumOn I _/(I.length:F) at hAvg
 have hSum:sumOn I (fun i=>physicalScore R (allStates n) Js K (errorVec i ψ))=
   sumOn I (fun i=>physicalScore R M Js Kc (v i)):=by
   apply sumOn_congr
   intro i hi
   rw[←hLift i hi,score_compression]
 rw[hSum] at hAvg
 unfold physicalScore at hAvg
 rw[sumOn_swap I Js] at hAvg
 have hTP:=compression_tp R M (allStates n) Js U hU K hK
 have hb:=actual_fixed_erasure_fidelity R M Js ψ G hG hIso E φ hDensity hNorm hImag
   hD hR hM U hU v hLift Kc hTP
 unfold recoveryFidelity at hb
 change sumOn L _/((R.length:F)*(L.length:F))≤_
 have hRpos:(0:F)<(R.length:F):=cast_pos _ hR
 have hIpos:0<I.length:=by
    change 0<(logicalClasses G E).length
    rw[logicalClasses_length G hG hIso E]
    exact Nat.pow_pos (by decide)
 have hIposF:(0:F)<(I.length:F):=cast_pos _ hIpos
 have hLpos:0<L.length:=by
    have hr':r∈L:=(mem_elems _ _).mpr ⟨hr,fun _ _=>rfl⟩
    exact List.length_pos_of_mem hr'
 have hLposF:(0:F)<(L.length:F):=cast_pos _ hLpos
 have hBoth:sumOn L (fun u=>physicalScore R (allStates n) Js K (errorVec r (errorVec u ψ)))/
    ((R.length:F)*(L.length:F))=
    (sumOn Js (fun j=>sumOn I (fun i=>absSq (krausAmplitudeRe R M (Kc j) (v i),krausAmplitudeIm R M (Kc j) (v i)))))/((R.length:F)*(I.length:F)):=by
      have hDiv (a b c:F)(hb:b≠0)(hc:c≠0):a/(c*b)=(a/b)/c:=by grind
      have he:=congrArg (fun z:F=>z/(R.length:F)) hAvg
      rw[hDiv _ _ _ (by grind : (L.length:F)≠0) (by grind : (R.length:F)≠0),
        hDiv _ _ _ (by grind : (I.length:F)≠0) (by grind : (R.length:F)≠0)]
      exact he
 rw[hBoth]
 exact hb
#print axioms physical_fixed_syndrome_bound
theorem all_physical_errors_bound {A B J:Type}[DecidableEq B]{n:Nat}
 (R:List A)(M:List B)(Js:List J)(ψ:A×Vec n→F×F)
 (G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)(φ:Bool→Label n→F)(c:Label n→F×F)
 (hDensity:∀im,reducedComponent R im ψ=densityMatrix G fullMask (φ im))
 (hNorm:realInner (cross R (allStates n)) ψ ψ=1)(hImag:imagInner (cross R (allStates n)) ψ ψ=0)
 (hCode:∀a,code G c (fun x=>ψ (a,x)))(hUnit:∀g,G g→absSq (c g)=1)
 (hD:R.length=M.length)(hR:0<R.length)(hM:M.Nodup)
 (U:B→Vec n→F×F)(hU:ComplexOrthonormal (allStates n) M U)
 (E:Mask n)(v:Label n→A×B→F×F)(hLift:∀i∈logicalClasses G E,liftCode M U (v i)=errorVec i ψ)
 (K:Label n→J→A→Vec n→F×F)(hK:∀r,physicalTP R (allStates n) Js (K r)):
 let X:=elems (Supported E)
 let f:=fun u=>let r:=representative (annihilator G E) u
    physicalScore R (allStates n) Js (K r) (errorVec r (errorVec u ψ))
 sumOn X f/((R.length:F)*(X.length:F))≤dyadic (erasedLogicalRank G E):=by
 dsimp only
 let S:=annihilator G E
 let N:=Supported E
 let X:=elems N
 let I:=elems (Representatives S N)
 let C:=elems S
 let f:=fun u=>let r:=representative S u
    physicalScore R (allStates n) Js (K r) (errorVec r (errorVec u ψ))
 let t:=dyadic (F:=F) (erasedLogicalRank G E)
 have hS:Subspace S:=annihilator_subspace G E
 have hN:Subspace N:=⟨supported_zero E,fun x y hx hy=>supported_add E x y hx hy⟩
 have hSN:∀x,S x→N x:=fun x hx=>hx.1
 have hp:=normalizer_partition_perm S N hS hN hSN
 have hsum:=sumOn_perm _ _ hp f
 rw[sumOn_map,sum_cross] at hsum
 change sumOn I (fun a=>sumOn C (fun k=>f (add k a)))=sumOn X f at hsum
 have hRpos:(0:F)<(R.length:F):=cast_pos _ hR
 have hCpos:0<C.length:=by
   change 0<card S
   rw[card_eq_pow_rank _ hS];exact Nat.pow_pos (by decide)
 have hCposF:(0:F)<(C.length:F):=cast_pos _ hCpos
 have hRow:∀r∈I,sumOn C (fun k=>f (add k r))≤t*((R.length:F)*(C.length:F)):=by
   intro r hr
   have hRep:Representatives S N r:=(mem_elems _ _).mp hr
   let L:=elems (fun u=>Supported E u∧sameSyndrome G u r)
   let g:=fun u=>physicalScore R (allStates n) Js (K r) (errorVec r (errorVec u ψ))
   have hBound:=physical_fixed_syndrome_bound R M Js ψ G hG hIso φ c hDensity hNorm hImag
      hCode hUnit hD hR hM U hU E r hRep.1 v hLift (K r) (hK r)
   dsimp only at hBound
   change sumOn L g/((R.length:F)*(L.length:F))≤t at hBound
   have hP:=syndrome_residual_perm G E r hRep.1
   have hLen:L.length=C.length:=by simpa only[List.length_map] using hP.length_eq
   have hEq:=sumOn_perm _ _ hP (fun k=>g (add k r))
   rw[sumOn_map] at hEq
   have hleft:sumOn L ((fun k=>g (add k r)) ∘ fun u=>add r u)=sumOn L g:=by
      apply sumOn_congr
      intro u _
      change g (add (add r u) r)=g u
      rw[add_comm r u,add_cancel]
   rw[hleft] at hEq
   have hright:sumOn C (fun k=>g (add k r))=sumOn C (fun k=>f (add k r)):=by
      apply sumOn_congr
      intro k hk
      have hCos:cosetEq S (add k r) r:=by
        unfold cosetEq
        rw[add_cancel]
        exact (mem_elems _ _).mp hk
      have hRepEq:= (representative_eq_iff S hS _ _).mpr hCos
      rw[hRep.2] at hRepEq
      unfold f g
      rw[hRepEq]
   rw[hLen,hEq,hright] at hBound
   have hDen:(0:F)<(R.length:F)*(C.length:F):=OrderedRing.mul_pos hRpos hCposF
   have hh:=OrderedRing.mul_le_mul_of_nonneg_right hBound (by grind : 0≤(R.length:F)*(C.length:F))
   have he:(sumOn C (fun k=>f (add k r))/((R.length:F)*(C.length:F)))*((R.length:F)*(C.length:F))=
     sumOn C (fun k=>f (add k r)):=by grind
   rwa[he] at hh
 have hTotal:=sum_le I _ (fun _=>t*((R.length:F)*(C.length:F))) hRow
 rw[hsum,sumOn_const] at hTotal
 have hCard:X.length=I.length*C.length:=(representative_partition S N hS hN hSN).symm
 have hXpos:0<X.length:=by
   change 0<card N
   rw[card_eq_pow_rank _ hN];exact Nat.pow_pos (by decide)
 have hXposF:(0:F)<(X.length:F):=cast_pos _ hXpos
 have hCast:(X.length:F)=(I.length:F)*(C.length:F):=by rw[hCard,Semiring.natCast_mul]
 have hTot':sumOn X f≤t*((R.length:F)*(X.length:F)):=by
   rw[hCast]
   have he:(I.length:F)*(t*((R.length:F)*(C.length:F)))=t*((R.length:F)*((I.length:F)*(C.length:F))):=by grind
   rwa[he] at hTotal
 have hDen:(0:F)<(R.length:F)*(X.length:F):=OrderedRing.mul_pos hRpos hXposF
 have hInv:=inverse_nonneg _ hDen
 have hh:=OrderedRing.mul_le_mul_of_nonneg_right hTot' hInv
 have he:t*((R.length:F)*(X.length:F))*((R.length:F)*(X.length:F))⁻¹=t:=by grind
 rw[he] at hh
 change sumOn X f/((R.length:F)*(X.length:F))≤t
 rw[Field.div_eq_mul_inv]
 exact hh
#print axioms all_physical_errors_bound
theorem canonical_physical_flagged_bound {B J:Type}[DecidableEq B]{n:Nat}
 (M:List B)(Js:List J)(U:B→Vec n→F×F)(hU:ComplexOrthonormal (allStates n) M U)
 (G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)(φ:Bool→Label n→F)(c:Label n→F×F)
 (hInv:∀u,G u→mulC (φ false u,φ true u) (c u)=(1,0))
 (hUnit:∀g,G g→absSq (c g)=1)
 (γ:F)(hγ:γ*γ=1/(2:F)^(n-rank G))(h2:(2:F)≠0)
 (hDensity:∀im,reducedComponent M im (canonicalBell U γ)=densityMatrix G fullMask (φ im))
 (hUCode:∀b,code G c (U b))
 (hR:M.length=2^(n-rank G))(hM:M.Nodup)
 (bs:List (Block n))(hB:BlocksDisjoint bs)(hCover:blockUnion bs=fullMask)(hr:0<n-rank G)
 (K:List (Mask n×Mask n)→Label n→J→B→Vec n→F×F)
 (hK:∀rs∈allChoices bs,∀r,physicalTP M (allStates n) Js (K rs r)):
 let L:=allChoices bs
 let ψ:=canonicalBell U γ
 let fid:=fun rs=>
   let E:=Eunion rs
   let X:=elems (Supported E)
   sumOn X (fun u=>let r:=representative (annihilator G E) u
       physicalScore M (allStates n) Js (K rs r) (errorVec r (errorVec u ψ)))/((M.length:F)*(X.length:F))
 sumOn L fid/(L.length:F)≤(1+dyadic (2*(n-rank G)))/2:=by
 have hγn:γ*γ*(M.length:F)=1:=by
    rw[hγ,hR,natCast_pow_two]
    have hNZ:=pow_two_nonzero h2 (n-rank G)
    grind
 have hSpan:=canonical_bell_code_spans M U γ G hG hIso φ c hInv hγ h2 hDensity
 have hCode:=canonical_bell_code U γ G c hUCode
 have hNorm:=canonical_bell_norm M U hU γ hγn
 have hImag:=canonical_bell_imag_zero M U γ
 have hPos:0<M.length:=by rw[hR];exact Nat.pow_pos (by decide)
 obtain ⟨v,hv⟩:=all_flags_have_lifts M U G c (canonicalBell U γ) hCode hSpan
 dsimp only
 apply all_flag_fidelity_bound G hG hIso bs hB hCover hr
 intro rs hrs
 exact all_physical_errors_bound M M Js (canonicalBell U γ) G hG hIso φ c hDensity hNorm hImag
    hCode hUnit rfl hPos hM U hU (Eunion rs) (v rs) (hv rs) (K rs) (hK rs hrs)
#print axioms canonical_physical_flagged_bound
end R04PhysicalDecoder
