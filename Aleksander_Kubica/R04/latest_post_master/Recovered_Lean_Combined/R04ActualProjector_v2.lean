import R04CodeRange_v2
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R04ActualProjector
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04ClassicalSecret R04PauliOperator R04FiniteBessel R04ComplexBessel R04PauliBellTrace R04PauliBellOrthogonal R04IsometricRecovery R04CodeRange R04ActualFiniteFidelity R04Multiblock R04FiniteRecovery R04AverageErasure R04DyadicChord R04FiniteFlaggedFidelity
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
local instance : NatCast F := Semiring.natCast
noncomputable def densityPairAction {n:Nat}(G:Label n→Prop)(φ:Bool→Label n→F)
 (s:Vec n→F×F)(x:Vec n):F×F:=
 (densityAction G fullMask (φ false) (fun y=>(s y).1) x-
  densityAction G fullMask (φ true) (fun y=>(s y).2) x,
  densityAction G fullMask (φ false) (fun y=>(s y).2) x+
  densityAction G fullMask (φ true) (fun y=>(s y).1) x)
theorem term_inverse_eigen {n:Nat}(G:Label n→Prop)(φ:Bool→Label n→F)(c:Label n→F×F)
 (s:Vec n→F×F)(hs:code G c s)(hInv:∀u,G u→mulC (φ false u,φ true u) (c u)=(1,0))
 (u:Label n)(hu:G u)(x:Vec n):
 mulC (φ false u,φ true u) (act u s x)=s x:=by
 rw[hs u hu x]
 have h:=hInv u hu
 have h1:=congrArg Prod.fst h
 have h2:=congrArg Prod.snd h
 unfold mulC at h1 h2 ⊢
 apply Prod.ext <;> grind
theorem density_pair_fixed {n:Nat}(G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)
 (φ:Bool→Label n→F)(c:Label n→F×F)(s:Vec n→F×F)(hs:code G c s)
 (hInv:∀u,G u→mulC (φ false u,φ true u) (c u)=(1,0))(h2:(2:F)≠0)(x:Vec n):
 densityPairAction G φ s x=scaleC (1/(2:F)^(n-rank G)) (s x):=by
 have hScale:=density_flat_scale (F:=F) G fullMask hG hIso h2
 unfold entropyBits at hScale
 rw[mask_count_full,rank_on_full] at hScale
 unfold densityPairAction densityAction groupSum scaleC
 apply Prod.ext
 · change (1/(2:F)^maskCount (fullMask (n:=n)))*sumOn _ _-
     (1/(2:F)^maskCount (fullMask (n:=n)))*sumOn _ _=_
   rw[←sumOn_mul_left,←sumOn_mul_left,←sum_sub]
   have he:sumOn (elems (On G fullMask)) (fun u=>
     (1/(2:F)^maskCount (fullMask (n:=n)))*(φ false u*pauliAction u (fun y=>(s y).1) x)-
     (1/(2:F)^maskCount (fullMask (n:=n)))*(φ true u*pauliAction u (fun y=>(s y).2) x))=
     sumOn (elems (On G fullMask)) (fun _=>(1/(2:F)^maskCount (fullMask (n:=n)))*(s x).1):=by
      apply sumOn_congr
      intro u hu
      have hh:=congrArg Prod.fst (term_inverse_eigen G φ c s hs hInv u ((mem_elems _ _).mp hu).1 x)
      change φ false u*pauliAction u (fun y=>(s y).1) x-φ true u*pauliAction u (fun y=>(s y).2) x=(s x).1 at hh
      grind
   rw[he,sumOn_const,mask_count_full]
   unfold card at hScale
   grind
 · change (1/(2:F)^maskCount (fullMask (n:=n)))*sumOn _ _+
     (1/(2:F)^maskCount (fullMask (n:=n)))*sumOn _ _=_
   rw[←sumOn_mul_left,←sumOn_mul_left,←sumOn_add]
   have he:sumOn (elems (On G fullMask)) (fun u=>
     (1/(2:F)^maskCount (fullMask (n:=n)))*(φ false u*pauliAction u (fun y=>(s y).2) x)+
     (1/(2:F)^maskCount (fullMask (n:=n)))*(φ true u*pauliAction u (fun y=>(s y).1) x))=
     sumOn (elems (On G fullMask)) (fun _=>(1/(2:F)^maskCount (fullMask (n:=n)))*(s x).2):=by
      apply sumOn_congr
      intro u hu
      have hh:=congrArg Prod.snd (term_inverse_eigen G φ c s hs hInv u ((mem_elems _ _).mp hu).1 x)
      change φ false u*pauliAction u (fun y=>(s y).2) x+φ true u*pauliAction u (fun y=>(s y).1) x=(s x).2 at hh
      grind
   rw[he,sumOn_const,mask_count_full]
   unfold card at hScale
   grind
#print axioms term_inverse_eigen
#print axioms density_pair_fixed
theorem density_action_canonical_bell {B:Type}{n:Nat}(M:List B)(U:B→Vec n→F×F)(γ:F)
 (G:Label n→Prop)(φ:Bool→Label n→F)
 (hDensity:∀im,reducedComponent M im (fun ax=>scaleC γ (U ax.1 ax.2))=densityMatrix G fullMask (φ im))
 (s:Vec n→F×F)(x:Vec n):
 densityPairAction G φ s x=scaleC (γ*γ)
   (applyU M U (fun b=>(realInner (allStates n) (U b) s,imagInner (allStates n) (U b) s)) x):=by
 unfold densityPairAction scaleC
 apply Prod.ext
 · change densityAction G fullMask (φ false) (fun y=>(s y).1) x-
     densityAction G fullMask (φ true) (fun y=>(s y).2) x=_
   rw[density_matrix_action G fullMask _ _ x (allStates_support x),
      density_matrix_action G fullMask _ _ x (allStates_support x),←hDensity false,←hDensity true]
   unfold reducedComponent
   have hsum1:(sumOn (listSupportedVec (fullMask (n:=n))) (fun y=>
      sumOn M (fun a=>innerTerm false (R04PauliBellOrthogonal.scaleC γ (U a y)) (R04PauliBellOrthogonal.scaleC γ (U a x)))*(s y).1))=
      sumOn M (fun a=>sumOn (allStates n) (fun y=>innerTerm false (R04PauliBellOrthogonal.scaleC γ (U a y)) (R04PauliBellOrthogonal.scaleC γ (U a x))*(s y).1)):=by
        change sumOn (allStates n) _=_
        have he:(fun y=>sumOn M (fun a=>innerTerm false (R04PauliBellOrthogonal.scaleC γ (U a y)) (R04PauliBellOrthogonal.scaleC γ (U a x)))*(s y).1)=
          (fun y=>sumOn M (fun a=>innerTerm false (R04PauliBellOrthogonal.scaleC γ (U a y)) (R04PauliBellOrthogonal.scaleC γ (U a x))*(s y).1)):=by
          funext y
          rw[sumOn_mul_right]
        rw[he,sumOn_swap]
   have hsum2:(sumOn (listSupportedVec (fullMask (n:=n))) (fun y=>
      sumOn M (fun a=>innerTerm true (R04PauliBellOrthogonal.scaleC γ (U a y)) (R04PauliBellOrthogonal.scaleC γ (U a x)))*(s y).2))=
      sumOn M (fun a=>sumOn (allStates n) (fun y=>innerTerm true (R04PauliBellOrthogonal.scaleC γ (U a y)) (R04PauliBellOrthogonal.scaleC γ (U a x))*(s y).2)):=by
        change sumOn (allStates n) _=_
        have he:(fun y=>sumOn M (fun a=>innerTerm true (R04PauliBellOrthogonal.scaleC γ (U a y)) (R04PauliBellOrthogonal.scaleC γ (U a x)))*(s y).2)=
          (fun y=>sumOn M (fun a=>innerTerm true (R04PauliBellOrthogonal.scaleC γ (U a y)) (R04PauliBellOrthogonal.scaleC γ (U a x))*(s y).2)):=by
          funext y
          rw[sumOn_mul_right]
        rw[he,sumOn_swap]
   rw[hsum1,hsum2,←sum_sub]
   unfold applyU
   change sumOn M _=(γ*γ)*sumOn M _
   rw[←sumOn_mul_left]
   apply sumOn_congr
   intro a _
   rw[←sum_sub]
   unfold realInner imagInner
   rw[←sumOn_mul_left,←sumOn_mul_left,←sum_sub,←sumOn_mul_left]
   apply sumOn_congr
   intro y _
   unfold innerTerm R04PauliBellOrthogonal.scaleC
   simp
   grind
 · change densityAction G fullMask (φ false) (fun y=>(s y).2) x+
     densityAction G fullMask (φ true) (fun y=>(s y).1) x=_
   rw[density_matrix_action G fullMask _ _ x (allStates_support x),
      density_matrix_action G fullMask _ _ x (allStates_support x),←hDensity false,←hDensity true]
   unfold reducedComponent
   have hsum1:(sumOn (listSupportedVec (fullMask (n:=n))) (fun y=>
      sumOn M (fun a=>innerTerm false (R04PauliBellOrthogonal.scaleC γ (U a y)) (R04PauliBellOrthogonal.scaleC γ (U a x)))*(s y).2))=
      sumOn M (fun a=>sumOn (allStates n) (fun y=>innerTerm false (R04PauliBellOrthogonal.scaleC γ (U a y)) (R04PauliBellOrthogonal.scaleC γ (U a x))*(s y).2)):=by
        change sumOn (allStates n) _=_
        have he:(fun y=>sumOn M (fun a=>innerTerm false (R04PauliBellOrthogonal.scaleC γ (U a y)) (R04PauliBellOrthogonal.scaleC γ (U a x)))*(s y).2)=
          (fun y=>sumOn M (fun a=>innerTerm false (R04PauliBellOrthogonal.scaleC γ (U a y)) (R04PauliBellOrthogonal.scaleC γ (U a x))*(s y).2)):=by
          funext y
          rw[sumOn_mul_right]
        rw[he,sumOn_swap]
   have hsum2:(sumOn (listSupportedVec (fullMask (n:=n))) (fun y=>
      sumOn M (fun a=>innerTerm true (R04PauliBellOrthogonal.scaleC γ (U a y)) (R04PauliBellOrthogonal.scaleC γ (U a x)))*(s y).1))=
      sumOn M (fun a=>sumOn (allStates n) (fun y=>innerTerm true (R04PauliBellOrthogonal.scaleC γ (U a y)) (R04PauliBellOrthogonal.scaleC γ (U a x))*(s y).1)):=by
        change sumOn (allStates n) _=_
        have he:(fun y=>sumOn M (fun a=>innerTerm true (R04PauliBellOrthogonal.scaleC γ (U a y)) (R04PauliBellOrthogonal.scaleC γ (U a x)))*(s y).1)=
          (fun y=>sumOn M (fun a=>innerTerm true (R04PauliBellOrthogonal.scaleC γ (U a y)) (R04PauliBellOrthogonal.scaleC γ (U a x))*(s y).1)):=by
          funext y
          rw[sumOn_mul_right]
        rw[he,sumOn_swap]
   rw[hsum1,hsum2,←sumOn_add]
   unfold applyU
   change sumOn M _=(γ*γ)*sumOn M _
   rw[←sumOn_mul_left]
   apply sumOn_congr
   intro a _
   rw[←sumOn_add]
   unfold realInner imagInner
   rw[←sumOn_mul_left,←sumOn_mul_left,←sumOn_add,←sumOn_mul_left]
   apply sumOn_congr
   intro y _
   unfold innerTerm R04PauliBellOrthogonal.scaleC
   simp
   grind
#print axioms density_action_canonical_bell
theorem canonical_bell_code_spans {B:Type}{n:Nat}(M:List B)(U:B→Vec n→F×F)(γ:F)
 (G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)(φ:Bool→Label n→F)(c:Label n→F×F)
 (hInv:∀u,G u→mulC (φ false u,φ true u) (c u)=(1,0))
 (hγ:γ*γ=1/(2:F)^(n-rank G))(h2:(2:F)≠0)
 (hDensity:∀im,reducedComponent M im (fun ax=>scaleC γ (U ax.1 ax.2))=densityMatrix G fullMask (φ im)):
 ∀s,code G c s→∃z:B→F×F,applyU M U z=s:=by
 intro s hs
 let z:=fun b=>(realInner (allStates n) (U b) s,imagInner (allStates n) (U b) s)
 refine ⟨z,?_⟩
 funext x
 have h1:=density_pair_fixed G hG hIso φ c s hs hInv h2 x
 have h2':=density_action_canonical_bell M U γ G φ hDensity s x
 rw[hγ,h1] at h2'
 have hNZ:1/(2:F)^(n-rank G)≠0:=by
   have hh:=pow_two_nonzero h2 (n-rank G)
   grind
 have hRe:=congrArg Prod.fst h2'
 have hIm:=congrArg Prod.snd h2'
 change (1/(2:F)^(n-rank G))*(s x).1=(1/(2:F)^(n-rank G))*(applyU M U z x).1 at hRe
 change (1/(2:F)^(n-rank G))*(s x).2=(1/(2:F)^(n-rank G))*(applyU M U z x).2 at hIm
 apply Prod.ext <;> grind
#print axioms canonical_bell_code_spans
def canonicalBell {B:Type}{n:Nat}(U:B→Vec n→F×F)(γ:F)(ax:B×Vec n):F×F:=scaleC γ (U ax.1 ax.2)
theorem canonical_bell_code {B:Type}{n:Nat}(U:B→Vec n→F×F)(γ:F)
 (G:Label n→Prop)(c:Label n→F×F)(hUCode:∀b,code G c (U b)):
 ∀b,code G c (fun x=>canonicalBell U γ (b,x)):=by
 intro b u hu x
 have h:=hUCode b u hu x
 have hRe:=congrArg Prod.fst h
 have hIm:=congrArg Prod.snd h
 unfold act mulC scaleC at hRe hIm
 unfold act canonicalBell mulC scaleC
 apply Prod.ext <;> grind
theorem canonical_bell_norm {B:Type}[DecidableEq B]{n:Nat}
 (M:List B)(U:B→Vec n→F×F)(hU:ComplexOrthonormal (allStates n) M U)
 (γ:F)(hγ:γ*γ*(M.length:F)=1):
 realInner (cross M (allStates n)) (canonicalBell U γ) (canonicalBell U γ)=1:=by
 unfold realInner
 rw[sum_cross]
 have he:sumOn M (fun b=>sumOn (allStates n) (fun y=>
     (canonicalBell U γ (b,y)).1*(canonicalBell U γ (b,y)).1+
     (canonicalBell U γ (b,y)).2*(canonicalBell U γ (b,y)).2))=
     sumOn M (fun _=>γ*γ):=by
   apply sumOn_congr
   intro b hb
   have hNorm:realInner (allStates n) (U b) (U b)=1:=by
     have hh:=(hU b hb b hb).1
     simpa using hh
   have hSum:sumOn (allStates n) (fun y=>
     (canonicalBell U γ (b,y)).1*(canonicalBell U γ (b,y)).1+
     (canonicalBell U γ (b,y)).2*(canonicalBell U γ (b,y)).2)=
     (γ*γ)*realInner (allStates n) (U b) (U b):=by
       unfold realInner
       rw[←sumOn_mul_left]
       apply sumOn_congr
       intro y _
       unfold canonicalBell scaleC
       grind
   rw[hSum,hNorm]
   grind
 rw[he,sumOn_const]
 grind
theorem canonical_bell_imag_zero {B:Type}{n:Nat}(M:List B)(U:B→Vec n→F×F)(γ:F):
 imagInner (cross M (allStates n)) (canonicalBell U γ) (canonicalBell U γ)=0:=by
 unfold imagInner
 have he:(fun a:B×Vec n=>-(canonicalBell U γ a).2*(canonicalBell U γ a).1+
   (canonicalBell U γ a).1*(canonicalBell U γ a).2)=(fun _=>0):=by
     funext a
     grind
 rw[he,sumOn_zero]
theorem canonical_bell_actual_flagged_fidelity {B J:Type}[DecidableEq B]{n:Nat}
 (M:List B)(Js:List J)(U:B→Vec n→F×F)(hU:ComplexOrthonormal (allStates n) M U)
 (G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)(φ:Bool→Label n→F)(c:Label n→F×F)
 (hInv:∀u,G u→mulC (φ false u,φ true u) (c u)=(1,0))
 (γ:F)(hγ:γ*γ=1/(2:F)^(n-rank G))(h2:(2:F)≠0)
 (hDensity:∀im,reducedComponent M im (canonicalBell U γ)=densityMatrix G fullMask (φ im))
 (hUCode:∀b,code G c (U b))
 (hR:M.length=2^(n-rank G))(hM:M.Nodup)
 (bs:List (Block n))(hB:BlocksDisjoint bs)(hCover:blockUnion bs=fullMask)(hr:0<n-rank G)
 (K:List (Mask n×Mask n)→J→B→B→F×F)
 (hTP:∀rs∈allChoices bs,R04FiniteRecovery.tracePreservingDiagonal M M Js (K rs)):
 ∃v:List (Mask n×Mask n)→Label n→B×B→F×F,
 (∀rs,∀i∈logicalClasses G (Eunion rs),liftCode M U (v rs i)=errorVec i (canonicalBell U γ))∧
 (let L:=allChoices bs
 sumOn L (fun rs=>R04FiniteRecovery.recoveryFidelity M M (logicalClasses G (Eunion rs)) Js (v rs) (K rs))/(L.length:F)
 ≤(1+R04DyadicChord.dyadic (2*(n-rank G)))/2):=by
 have hγn:γ*γ*(M.length:F)=1:=by
   rw[hγ,hR,natCast_pow_two]
   have hNZ:=pow_two_nonzero h2 (n-rank G)
   grind
 have hSpan:=canonical_bell_code_spans M U γ G hG hIso φ c hInv hγ h2 hDensity
 exact actual_flagged_fidelity_code_basis M M Js (canonicalBell U γ) G hG hIso φ hDensity
   (canonical_bell_norm M U hU γ hγn) (canonical_bell_imag_zero M U γ)
   rfl hR hM U hU bs hB hCover hr c (canonical_bell_code U γ G c hUCode) hSpan K hTP
#print axioms canonical_bell_code
#print axioms canonical_bell_norm
#print axioms canonical_bell_imag_zero
#print axioms canonical_bell_actual_flagged_fidelity
end R04ActualProjector
