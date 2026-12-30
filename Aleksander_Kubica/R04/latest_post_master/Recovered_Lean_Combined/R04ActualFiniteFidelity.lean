import R04IsometricRecovery
import R04FiniteFlaggedFidelity
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R04ActualFiniteFidelity
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04ClassicalSecret R04Multiblock R04Syndrome R04ErasureRank R04AverageErasure R04DyadicChord R04PauliOperator R04FiniteBessel R04ComplexBessel R04FiniteRecovery R04FiniteFlaggedFidelity R04PauliBellTrace R04PauliBellOrthogonal R04IsometricRecovery
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
local instance : NatCast F := Semiring.natCast
noncomputable def logicalClasses {n:Nat}(G:Label n→Prop)(E:Mask n):List (Label n):=
 elems (Representatives (On G E) (annihilator G E))
theorem logicalClasses_length {n:Nat}(G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)(E:Mask n):
 (logicalClasses G E).length=2^erasedLogicalRank G E:=erased_rank_card G E hG hIso
theorem actual_fixed_erasure_fidelity {A B J:Type}[DecidableEq B]{n:Nat}
 (R:List A)(M:List B)(Js:List J)(ψ:A×Vec n→F×F)
 (G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)(E:Mask n)(φ:Bool→Label n→F)
 (hDensity:∀im,reducedComponent R im ψ=densityMatrix G fullMask (φ im))
 (hNorm:realInner (cross R (allStates n)) ψ ψ=1)
 (hImag:imagInner (cross R (allStates n)) ψ ψ=0)
 (hD:R.length=M.length)(hR:0<R.length)(hM:M.Nodup)
 (U:B→Vec n→F×F)(hU:ComplexOrthonormal (allStates n) M U)
 (v:Label n→A×B→F×F)
 (hLift:∀i∈logicalClasses G E,liftCode M U (v i)=errorVec i ψ)
 (K:J→A→B→F×F)(hTP:tracePreservingDiagonal R M Js K):
 recoveryFidelity R M (logicalClasses G E) Js v K≤dyadic (erasedLogicalRank G E):=by
 classical
 let Ixs:=logicalClasses G E
 have hPhys:ComplexOrthonormal (cross R (allStates n)) Ixs (fun u=>errorVec u ψ):=
  logical_error_vectors_orth R ψ G hG E φ hDensity hNorm hImag
 have hV:=compressed_orthonormal R M (allStates n) hM Ixs U hU v (fun u=>errorVec u ψ) hLift hPhys
 have hLen:=logicalClasses_length G hG hIso E
 have hI:0<Ixs.length:=by change 0<(logicalClasses G E).length;rw[hLen];exact Nat.pow_pos (by decide)
 have hN:Ixs.Nodup:=elems_nodup _
 have h:=finite_kraus_bell_bound R M Ixs Js v K hD hR hI hN hV hTP
 rw[dyadic_inverse_card,←hLen]
 exact h
theorem actual_flagged_stabilizer_fidelity {A B J:Type}[DecidableEq B]{n:Nat}
 (R:List A)(M:List B)(Js:List J)(ψ:A×Vec n→F×F)
 (G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)(φ:Bool→Label n→F)
 (hDensity:∀im,reducedComponent R im ψ=densityMatrix G fullMask (φ im))
 (hNorm:realInner (cross R (allStates n)) ψ ψ=1)
 (hImag:imagInner (cross R (allStates n)) ψ ψ=0)
 (hD:R.length=M.length)(hR:R.length=2^(n-rank G))(hM:M.Nodup)
 (U:B→Vec n→F×F)(hU:ComplexOrthonormal (allStates n) M U)
 (bs:List (Block n))(hB:BlocksDisjoint bs)(hCover:blockUnion bs=fullMask)(hr:0<n-rank G)
 (v:List (Mask n×Mask n)→Label n→A×B→F×F)
 (hLift:∀rs∈allChoices bs,∀i∈logicalClasses G (Eunion rs),liftCode M U (v rs i)=errorVec i ψ)
 (K:List (Mask n×Mask n)→J→A→B→F×F)
 (hTP:∀rs∈allChoices bs,tracePreservingDiagonal R M Js (K rs)):
 let L:=allChoices bs
 sumOn L (fun rs=>recoveryFidelity R M (logicalClasses G (Eunion rs)) Js (v rs) (K rs))/(L.length:F)
 ≤(1+dyadic (2*(n-rank G)))/2:=by
 have hPos:0<R.length:=by rw[hR];exact Nat.pow_pos (by decide)
 apply all_flag_fidelity_bound G hG hIso bs hB hCover hr
 intro rs hrs
 exact actual_fixed_erasure_fidelity R M Js ψ G hG hIso (Eunion rs) φ hDensity hNorm hImag
  hD hPos hM U hU (v rs) (hLift rs hrs) (K rs) (hTP rs hrs)
#print axioms logicalClasses_length
#print axioms actual_fixed_erasure_fidelity
#print axioms actual_flagged_stabilizer_fidelity
end R04ActualFiniteFidelity
