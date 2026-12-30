import R04ActualFiniteFidelity
import R04MeasurementState
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R04CodeRange
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04PauliOperator R04PauliBellOrthogonal R04IsometricRecovery R04MeasurementState R04ErasureRank R04ActualFiniteFidelity R04Syndrome R04SupportRank R04OrthogonalRank R04Multiblock R04EntropyRank R04ClassicalSecret R04AverageErasure R04DyadicChord R04FiniteBessel R04ComplexBessel R04FiniteRecovery R04FiniteFlaggedFidelity R04PauliBellTrace
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
local instance : NatCast F := Semiring.natCast
def mulC (c z:F×F):F×F:=(c.1*z.1-c.2*z.2,c.1*z.2+c.2*z.1)
def act {n:Nat}(p:Label n)(s:Vec n→F×F)(x:Vec n):F×F:=
 scaleC (signF (dotBit p.2 (vxor x p.1))) (s (vxor x p.1))
def eigC {n:Nat}(p:Label n)(c:F×F)(s:Vec n→F×F):Prop:=
 ∀x,act p s x=mulC c (s x)
theorem act_commutes {n:Nat}(p q:Label n)(h:pairing p q=false)(s:Vec n→F×F):
 act p (act q s)=act q (act p s):=by
 funext x
 apply Prod.ext
 · exact pauli_commutes p q h (fun y=>(s y).1) x
 · exact pauli_commutes p q h (fun y=>(s y).2) x
theorem eig_preserved {n:Nat}(p q:Label n)(h:pairing p q=false)(c:F×F)(s:Vec n→F×F)(hs:eigC p c s):
 eigC p c (act q s):=by
 intro x
 rw[act_commutes p q h]
 unfold act
 have h₁:=hs (vxor x q.1)
 unfold act at h₁
 rw[h₁]
 unfold scaleC mulC
 apply Prod.ext <;> grind
def code {n:Nat}(G:Label n→Prop)(c:Label n→F×F)(s:Vec n→F×F):Prop:=
 ∀p,G p→eigC p (c p) s
theorem code_preserved {n:Nat}(G:Label n→Prop)(c:Label n→F×F)(q:Label n)
 (h:∀p,G p→pairing p q=false)(s:Vec n→F×F)(hs:code G c s):
 code G c (act q s):=by
 intro p hp
 exact eig_preserved p q (h p hp) (c p) s (hs p hp)
theorem logical_error_has_lift {A B:Type}{n:Nat}
 (M:List B)(U:B→Vec n→F×F)
 (G:Label n→Prop)(c:Label n→F×F)(E:Mask n)(ψ:A×Vec n→F×F)
 (hCode:∀a,code G c (fun x=>ψ (a,x)))
 (hSpan:∀s,code G c s→∃z:B→F×F,applyU M U z=s):
 ∀i∈logicalClasses G E,∃v:A×B→F×F,liftCode M U v=errorVec i ψ:=by
 classical
 intro i hi
 have hI:Representatives (On G E) (annihilator G E) i:=(mem_elems _ _).mp hi
 have hComm:∀p,G p→pairing p i=false:=by
   intro p hp
   exact hI.1.2 p hp
 have hh:∀a,∃z:B→F×F,applyU M U z=act i (fun x=>ψ (a,x)):=by
   intro a
   exact hSpan _ (code_preserved G c i hComm _ (hCode a))
 let z:=fun a=>Classical.choose (hh a)
 have hz:∀a,applyU M U (z a)=act i (fun x=>ψ (a,x)):=fun a=>Classical.choose_spec (hh a)
 refine ⟨fun ab=>z ab.1 ab.2,?_⟩
 funext ax
 change applyU M U (z ax.1) ax.2=_
 rw[hz ax.1]
 rfl
#print axioms act_commutes
#print axioms eig_preserved
#print axioms code_preserved
#print axioms logical_error_has_lift
theorem all_flags_have_lifts {A B:Type}{n:Nat}
 (M:List B)(U:B→Vec n→F×F)
 (G:Label n→Prop)(c:Label n→F×F)(ψ:A×Vec n→F×F)
 (hCode:∀a,code G c (fun x=>ψ (a,x)))
 (hSpan:∀s,code G c s→∃z:B→F×F,applyU M U z=s):
 ∃v:List (Mask n×Mask n)→Label n→A×B→F×F,
 ∀rs,∀i∈logicalClasses G (Eunion rs),liftCode M U (v rs i)=errorVec i ψ:=by
 classical
 have hh:∀rs i,∃z:A×B→F×F,
   i∈logicalClasses G (Eunion rs)→liftCode M U z=errorVec i ψ:=by
   intro rs i
   by_cases h:i∈logicalClasses G (Eunion rs)
   · obtain ⟨z,hz⟩:=logical_error_has_lift M U G c (Eunion rs) ψ hCode hSpan i h
     exact ⟨z,fun _=>hz⟩
   · exact ⟨fun _=>(0,0),fun k=>False.elim (h k)⟩
 exact ⟨fun rs i=>Classical.choose (hh rs i),fun rs i=>Classical.choose_spec (hh rs i)⟩
#print axioms all_flags_have_lifts
theorem actual_flagged_fidelity_code_basis {A B J:Type}[DecidableEq B]{n:Nat}
 (R:List A)(M:List B)(Js:List J)(ψ:A×Vec n→F×F)
 (G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)(φ:Bool→Label n→F)
 (hDensity:∀im,reducedComponent R im ψ=densityMatrix G fullMask (φ im))
 (hNorm:realInner (cross R (allStates n)) ψ ψ=1)
 (hImag:imagInner (cross R (allStates n)) ψ ψ=0)
 (hD:R.length=M.length)(hR:R.length=2^(n-rank G))(hM:M.Nodup)
 (U:B→Vec n→F×F)(hU:ComplexOrthonormal (allStates n) M U)
 (bs:List (Block n))(hB:BlocksDisjoint bs)(hCover:blockUnion bs=fullMask)(hr:0<n-rank G)
 (c:Label n→F×F)
 (hCode:∀a,code G c (fun x=>ψ (a,x)))
 (hSpan:∀s,code G c s→∃z:B→F×F,applyU M U z=s)
 (K:List (Mask n×Mask n)→J→A→B→F×F)
 (hTP:∀rs∈allChoices bs,R04FiniteRecovery.tracePreservingDiagonal R M Js (K rs)):
 ∃v:List (Mask n×Mask n)→Label n→A×B→F×F,
 (∀rs,∀i∈logicalClasses G (Eunion rs),liftCode M U (v rs i)=errorVec i ψ)∧
 (let L:=allChoices bs
 sumOn L (fun rs=>R04FiniteRecovery.recoveryFidelity R M (logicalClasses G (Eunion rs)) Js (v rs) (K rs))/(L.length:F)
 ≤(1+R04DyadicChord.dyadic (2*(n-rank G)))/2):=by
 obtain ⟨v,hv⟩:=all_flags_have_lifts M U G c ψ hCode hSpan
 refine ⟨v,hv,?_⟩
 exact actual_flagged_stabilizer_fidelity R M Js ψ G hG hIso φ hDensity hNorm hImag hD hR hM U hU bs hB hCover hr v (fun rs _=>hv rs) K hTP
#print axioms actual_flagged_fidelity_code_basis
end R04CodeRange
