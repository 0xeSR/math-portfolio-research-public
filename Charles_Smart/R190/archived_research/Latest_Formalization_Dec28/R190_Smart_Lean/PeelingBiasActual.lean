import PeelingCenteredOscillation
namespace PeelingBiasActual
open Lean.Grind PeelingTaylor PeelingProfiles PeelingResidual PeelingOscillation PeelingCenteredOscillation SandpileWalk SandpileField SmartRealCompactness
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K][DecidableLE K]
theorem correction_bounded (J:RadialIntegral K)(w A h:K→K)
 (hG:J.OK (fun t=>w t*A t))(hP:J.OK (fun t=>w t*A t*h t))
 (hDen:0<J.I (fun t=>w t*A t) 0 1)
 (hPos:∀t,0≤t→t≤1→0≤w t*A t)(hB:Bound01 h 1):
 AbsLE (correction J w A h) 1:=by
 let g:=fun t=>w t*A t
 let D:=J.I g 0 1
 have hD:0<D:=hDen
 have hLow:=J.mono (fun t=>(-1:K)*g t) (fun t=>g t*h t) 0 1 (by grind) (J.scaleOK g _ hG) hP (by
   intro t ht h1
   have h:=OrderedRing.mul_le_mul_of_nonneg_left (hB t ht h1).1 (hPos t ht h1)
   dsimp[g]
   grind)
 have hHigh:=J.mono (fun t=>g t*h t) g 0 1 (by grind) hP hG (by
   intro t ht h1
   have h:=OrderedRing.mul_le_mul_of_nonneg_left (hB t ht h1).2 (hPos t ht h1)
   dsimp[g]
   grind)
 rw[J.scale _ _ _ _ hG] at hLow
 have hB':AbsLE (J.I (fun t=>g t*h t) 0 1) D:=by unfold AbsLE D;grind
 have hInv:=inv_pos _ hD
 have hScaled:=mul_bound D⁻¹ _ _ (by grind) hB'
 have hCan:=Field.mul_inv_cancel (show D≠0 by grind)
 have he:D⁻¹*D=1:=by grind
 rw[he] at hScaled
 have heq:D⁻¹*J.I (fun t=>g t*h t) 0 1=correction J w A h:=by
   unfold correction
   change D⁻¹*J.I (fun t=>g t*h t) 0 1=J.I (fun t=>g t*h t) 0 1/D
   grind
 rw[heq] at hScaled
 exact hScaled
theorem positive_perturbation (f A h:K→K)(a c μ M:K)
 (ha:0<a)(_hμ:0<μ)(hM:0≤M)
 (hf:∀t,0≤t→t≤1→μ≤f t)(hA:Bound01 A M)(hH:Bound01 h 1)(hc:AbsLE c 1)
 (hSmall:2*a*M<μ):
 (∀t,0≤t→t≤1→0<perturb f A h a c t)∧
 ∀t,0≤t→t≤1→AbsLE (perturb f A h a c t-f t) (2*a*M):=by
 have hB:∀t,0≤t→t≤1→AbsLE (a*A t*(h t-c)) (2*a*M):=by
   intro t ht h1
   have h1':=hH t ht h1
   have hD:AbsLE (h t-c) 2:=by unfold AbsLE at *;grind
   have hP:=mul_two_bounds (A t) (h t-c) M 2 hM (by grind) (hA t ht h1) hD
   have h:=mul_bound a _ _ (by grind) hP
   unfold AbsLE at *
   grind
 constructor
 · intro t ht h1
   have h0:=hf t ht h1
   have h:=hB t ht h1
   unfold perturb AbsLE at *
   grind
 · intro t ht h1
   have h:=hB t ht h1
   unfold perturb AbsLE at *
   grind
theorem uniform_bias_from_taylor (J:RadialIntegral K)(old base:K→K)(new lin quad rem:Nat→K→K)(α β a C:K)
 (hα:0<α)(hβ:0<β)(hβ1:β<1)(ha:0<a)(hC:0≤C)
 (hO:J.OK old)(hBase:J.OK base)(hN:∀N,J.OK (new N))(hL:∀N,J.OK (lin N))(hQ:∀N,J.OK (quad N))(hR:∀N,J.OK (rem N))
 (hTaylor:∀N t,0≤t→t≤1→new N t=old t+a*lin N t+a*a*secondConst β*quad N t+rem N t)
 (hRem:∀N t,0≤t→t≤1→AbsLE (rem N t) (C*a*a*a))
 (hLin:TailNull J lin)
 (hQuad:∀e,0<e→Ev (fun N=>∀r,0≤r→r≤1→AbsLE (J.I (quad N) r 1-J.I base r 1/2) e)):
 ∀ε,0<ε→Ev (fun N=>∀r,0≤r→r≤1→
 AbsLE ((α*J.I old r 1-α*J.I (new N) r 1)/(a*a)-biasConst α β*J.I base r 1) (α*C*a+ε)):=by
 intro ε hε
 let A:=α/a
 let B:=α*β*(1-β)/2
 have hAP:0<A:=div_pos _ _ hα ha
 have hBP:0<B:=div_pos _ _ (OrderedRing.mul_pos (OrderedRing.mul_pos hα hβ) (by grind)) (by grind)
 let δ:=ε/(A+B+1)
 have hD:0<δ:=div_pos _ _ hε (by grind)
 have hCan:δ*(A+B+1)=ε:=Field.div_mul_cancel (by grind)
 obtain ⟨L,hLL⟩:=hLin δ hD
 obtain ⟨Q,hQQ⟩:=hQuad δ hD
 refine ⟨max L Q,?_⟩
 intro N hIdx r hr h1
 have hRem':TailBound J (rem N) (C*a*a*a):=bound_tail J _ _ (by
   have h1:=OrderedRing.mul_nonneg hC (show 0≤a by grind)
   have h2:=OrderedRing.mul_nonneg h1 (show 0≤a by grind)
   exact OrderedRing.mul_nonneg h2 (by grind)) (hRem N) (hR N)
 have h:=normalized_bias_bound J old (new N) (lin N) (quad N) base (rem N) α β a r δ δ C hα hβ hβ1 ha hO (hN N) (hL N) (hQ N) hBase (hR N)
   (fun t ht h'=>hTaylor N t (by grind) h') (hLL N (by omega) r hr h1) (hQQ N (by omega) r hr h1) (hRem' r hr h1)
 unfold AbsLE at *
 dsimp[A,B] at hCan
 grind
theorem small_positive_scale (sup:SupExists (K:=K))(μ M α C tol rad:K)
 (hμ:0<μ)(hM:0≤M)(hα:0<α)(hC:0≤C)(hTol:0<tol)(hRad:0<rad):
 ∃L:Nat,0<L∧let a:K:=(n L)⁻¹
 0<a∧a<tol∧2*a*M<μ∧2*a*M<rad∧α*C*a<tol/5:=by
 have hAC:0≤α*C:=OrderedRing.mul_nonneg (by grind) hC
 -- Use independent bounds rather than expanding the product of five factors.
 let d1:=μ/(4*(M+1))
 let d2:=rad/(4*(M+1))
 let d3:=tol/2
 let d4:=tol/(10*(α*C+1))
 have hd1:0<d1:=div_pos _ _ hμ (by grind)
 have hd2:0<d2:=div_pos _ _ hRad (by grind)
 have hd3:0<d3:=div_pos _ _ hTol (by grind)
 have hd4:0<d4:=div_pos _ _ hTol (by grind)
 let D:=if d1≤d2 then d1 else d2
 let E:=if d3≤d4 then d3 else d4
 let G:=if D≤E then D else E
 have hD:0<D∧D≤d1∧D≤d2:=by unfold D;split <;> grind
 have hE:0<E∧E≤d3∧E≤d4:=by unfold E;split <;> grind
 have hG:0<G∧G≤D∧G≤E:=by unfold G;split <;> grind
 obtain ⟨L,hL,hFine⟩:=fine_grid sup G hG.1
 refine ⟨L,hL,?_⟩
 dsimp only
 let a:K:=(n L)⁻¹
 have ha:0<a:=inv_pos _ (n_pos (K:=K) L hL)
 have ha1:a≤d1:=by grind
 have ha2:a≤d2:=by grind
 have ha3:a≤d3:=by grind
 have ha4:a≤d4:=by grind
 have hC1:d1*(4*(M+1))=μ:=Field.div_mul_cancel (by grind)
 have hC2:d2*(4*(M+1))=rad:=Field.div_mul_cancel (by grind)
 have hC3:d3*2=tol:=Field.div_mul_cancel (by grind)
 have hC4:d4*(10*(α*C+1))=tol:=Field.div_mul_cancel (by grind)
 have hP1:=OrderedRing.mul_le_mul_of_nonneg_right ha1 (show 0≤4*(M+1) by grind)
 have hP2:=OrderedRing.mul_le_mul_of_nonneg_right ha2 (show 0≤4*(M+1) by grind)
 have hP3:=OrderedRing.mul_le_mul_of_nonneg_right ha3 (show (0:K)≤2 by grind)
 have hP4:=OrderedRing.mul_le_mul_of_nonneg_right ha4 (show 0≤10*(α*C+1) by grind)
 rw[hC1] at hP1
 rw[hC2] at hP2
 rw[hC3] at hP3
 rw[hC4] at hP4
 have hA:=OrderedRing.mul_nonneg (show 0≤a by grind) hM
 have hB:=OrderedRing.mul_nonneg (show 0≤a by grind) hAC
 change 0<a∧a<tol∧2*a*M<μ∧2*a*M<rad∧α*C*a<tol/5
 grind
#print axioms correction_bounded
#print axioms positive_perturbation
#print axioms uniform_bias_from_taylor
#print axioms small_positive_scale
end PeelingBiasActual

