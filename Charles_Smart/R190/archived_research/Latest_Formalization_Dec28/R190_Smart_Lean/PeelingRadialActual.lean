import PeelingBiasActual
namespace PeelingRadialActual
open Lean.Grind PeelingTaylor PeelingProfiles PeelingResidual PeelingOscillation PeelingCenteredOscillation PeelingBiasActual SandpileWalk SandpileField SmartRealCompactness
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K][DecidableLE K]
def radH (J:RadialIntegral K)(P:PowerLaw K)(v f:K→K)(α β r:K):K:=α*J.I (fun t=>v t*P.pow (f t) β) r 1
def wave (J:RadialIntegral K)(w f A:K→K)(sin:Nat→K→K)(a:K)(N:Nat):K→K:=perturb f A (sin N) a (correction J w A (sin N))
def linCoeff (P:PowerLaw K)(v f A:K→K)(β:K)(t:K):K:=v t*β*P.pow (f t) (β-1)*A t
def quadCoeff (P:PowerLaw K)(v f A:K→K)(β:K)(t:K):K:=v t*P.pow (f t) (β-2)*sq (A t)
def weightedPower (P:PowerLaw K)(v f:K→K)(β:K):K→K:=fun t=>v t*P.pow (f t) β
def linearWave (J:RadialIntegral K)(P:PowerLaw K)(w v f A:K→K)(sin:Nat→K→K)(β:K)(N:Nat)(t:K):K:=
 linCoeff P v f A β t*(sin N t-correction J w A (sin N))
def quadraticWave (J:RadialIntegral K)(P:PowerLaw K)(w v f A:K→K)(sin:Nat→K→K)(β:K)(N:Nat)(t:K):K:=
 quadCoeff P v f A β t*sq (sin N t-correction J w A (sin N))
def taylorRem (J:RadialIntegral K)(P:PowerLaw K)(w v f A:K→K)(sin:Nat→K→K)(β a:K)(N:Nat)(t:K):K:=
 weightedPower P v (wave J w f A sin a N) β t-weightedPower P v f β t-a*linearWave J P w v f A sin β N t-a*a*secondConst β*quadraticWave J P w v f A sin β N t
theorem quad_amp_identity (P:PowerLaw K)(v f A χ:K→K)(β:K)(hf:∀t,0<f t)
 (hA:∀t,A t=P.pow (f t) (1-β/2)*χ t):
 quadCoeff P v f A β=fun t=>v t*sq (χ t):=by
 funext t
 have h:=amp_identity P (f t) β (χ t) (hf t)
 rw[←hA t] at h
 unfold quadCoeff
 grind
theorem remainder_bound (J:RadialIntegral K)(P:PowerLaw K)(w v f A:K→K)(sin:Nat→K→K)(β a M V C:K)
 (ha:0<a)(hM:0≤M)(hV:0≤V)(hC:0≤C)
 (hA:Bound01 A M)(hV':Bound01 v V)(hSin:∀N,Bound01 (sin N) 1)
 (hCorr:∀N,AbsLE (correction J w A (sin N)) 1)
 (hTaylor:∀t y,0≤t→t≤1→AbsLE y (2*a*M)→
   AbsLE (P.pow (f t+y) β-P.pow (f t) β-β*P.pow (f t) (β-1)*y-secondConst β*P.pow (f t) (β-2)*sq y)
      (C*(2*a*M)*(2*a*M)*(2*a*M))):
 ∀N t,0≤t→t≤1→AbsLE (taylorRem J P w v f A sin β a N t) ((V*C*8*M*M*M)*a*a*a):=by
 intro N t ht h1
 let z:=sin N t-correction J w A (sin N)
 let y:=a*A t*z
 have hz:AbsLE z 2:=by
   have h:=hSin N t ht h1
   have h2:=hCorr N
   unfold AbsLE z at *
   grind
 have hP:=mul_two_bounds (A t) z M 2 hM (by grind) (hA t ht h1) hz
 have hB:=mul_bound a _ _ (by grind) hP
 have hy:AbsLE y (2*a*M):=by unfold y AbsLE at *;grind
 have hT:=hTaylor t y ht h1 hy
 have hPos:0≤C*(2*a*M)*(2*a*M)*(2*a*M):=by
   have hP:=OrderedRing.mul_nonneg (show 0≤a by grind) hM
   have hAP:0≤2*a*M:=by grind
   exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hC hAP) hAP) hAP
 have hR:=mul_two_bounds (v t) _ V _ hV hPos (hV' t ht h1) hT
 have hId:taylorRem J P w v f A sin β a N t=
   v t*(P.pow (f t+y) β-P.pow (f t) β-β*P.pow (f t) (β-1)*y-secondConst β*P.pow (f t) (β-2)*sq y):=by
   unfold taylorRem weightedPower wave perturb linearWave quadraticWave linCoeff quadCoeff sq y z
   grind
 rw[hId]
 unfold AbsLE at *
 grind
-- Concrete radial perturbation, with only the one-variable Taylor remainder
-- and ordinary integral domains as analytic inputs.
theorem radial_bias_fixed_amplitude (sup:SupExists (K:=K))(J:RadialIntegral K)(P:PowerLaw K)(w v f A χ:K→K)
 (sin cosTwo:Nat→K→K)(α β a M V C M0 ML MQ:K)
 (hα:0<α)(hβ:0<β)(hβ1:β<1)(ha:0<a)(hM:0≤M)(hV:0≤V)(hC:0≤C)
 (hf:∀t,0<f t)(hAeq:∀t,A t=P.pow (f t) (1-β/2)*χ t)
 (hA:Bound01 A M)(hV':Bound01 v V)
 (hM0:0≤M0)(hML:0≤ML)(hMQ:0≤MQ)
 (hG0:Bound01 (fun t=>w t*A t) M0)(hGL:Bound01 (linCoeff P v f A β) ML)(hGQ:Bound01 (quadCoeff P v f A β) MQ)
 (hUC0:UC01 (fun t=>w t*A t))(hUCL:UC01 (linCoeff P v f A β))(hUCQ:UC01 (quadCoeff P v f A β))
 (hD:0<J.I (fun t=>w t*A t) 0 1)
 (hPos:∀t,0≤t→t≤1→0≤w t*A t)
 (hOK0:J.OK (fun t=>w t*A t))(hOKL:J.OK (linCoeff P v f A β))(hOKQ:J.OK (quadCoeff P v f A β))
 (hSin:∀N,Bound01 (sin N) 1)(hCos:∀N,Bound01 (cosTwo N) 1)
 (hOS:∀N,J.OK (sin N))(hOC:∀N,J.OK (cosTwo N))
 (hNullS:UniformPrimitiveNull J sin)(hNullC:UniformPrimitiveNull J cosTwo)
 (hP0:∀N,J.OK (fun t=>w t*A t*sin N t))
 (hPL:∀N,J.OK (fun t=>linCoeff P v f A β t*sin N t))
 (hPQS:∀N,J.OK (fun t=>quadCoeff P v f A β t*sin N t))
 (hPQC:∀N,J.OK (fun t=>quadCoeff P v f A β t*cosTwo N t))
 (hLC:∀N,J.OK (linearWave J P w v f A sin β N))
 (hQC:∀N,J.OK (quadraticWave J P w v f A sin β N))
 (hTrig:∀N t,0≤t→t≤1→sq (sin N t)=(1-cosTwo N t)/2)
 (hOld:J.OK (weightedPower P v f β))(hNew:∀N,J.OK (weightedPower P v (wave J w f A sin a N) β))
 (hRem:∀N,J.OK (taylorRem J P w v f A sin β a N))
 (hTaylor:∀t y,0≤t→t≤1→AbsLE y (2*a*M)→
   AbsLE (P.pow (f t+y) β-P.pow (f t) β-β*P.pow (f t) (β-1)*y-secondConst β*P.pow (f t) (β-2)*sq y)
      (C*(2*a*M)*(2*a*M)*(2*a*M))):
 ∀ε,0<ε→Ev (fun N=>∀r,0≤r→r≤1→
 AbsLE ((radH J P v f α β r-radH J P v (wave J w f A sin a N) α β r)/(a*a)-profile J v χ α β r)
 (α*(V*C*8*M*M*M)*a+ε)):=by
 let gL:=linCoeff P v f A β
 let gQ:=quadCoeff P v f A β
 have hCentered:=actual_centered_oscillation sup J w A gL gQ sin cosTwo M0 ML MQ hM0 hML hMQ hG0 hGL hGQ hUC0 hUCL hUCQ hD
    hOKL hOKQ hSin hCos hOS hOC hNullS hNullC hP0 hPL hPQS hPQC hLC hQC hTrig
 have hCorr:∀N,AbsLE (correction J w A (sin N)) 1:=fun N=>correction_bounded J w A (sin N) hOK0 (hP0 N) hD hPos (hSin N)
 have hRemBound:=remainder_bound J P w v f A sin β a M V C ha hM hV hC hA hV' hSin hCorr hTaylor
 have hC':0≤V*C*8*M*M*M:=by
   have h1:=OrderedRing.mul_nonneg hV hC
   have h2:=OrderedRing.mul_nonneg h1 (show (0:K)≤8 by grind)
   exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h2 hM) hM) hM
 have hBias:=uniform_bias_from_taylor J (weightedPower P v f β) gQ (fun N=>weightedPower P v (wave J w f A sin a N) β)
    (linearWave J P w v f A sin β) (quadraticWave J P w v f A sin β) (taylorRem J P w v f A sin β a)
    α β a (V*C*8*M*M*M) hα hβ hβ1 ha hC' hOld hOKQ hNew hLC hQC hRem
    (by intro N t ht h1;unfold taylorRem;grind) hRemBound hCentered.2.1 hCentered.2.2
 have hAmp:=quad_amp_identity P v f A χ β hf hAeq
 change gQ=(fun t=>v t*sq (χ t)) at hAmp
 rw[hAmp] at hBias
 exact hBias
#print axioms quad_amp_identity
#print axioms remainder_bound
#print axioms radial_bias_fixed_amplitude
end PeelingRadialActual

