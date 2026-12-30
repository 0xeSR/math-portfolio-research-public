import PeelingOscillation
namespace PeelingCenteredOscillation
open Lean.Grind PeelingTaylor PeelingProfiles PeelingResidual PeelingOscillation SandpileWalk SandpileField SmartRealCompactness
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K][DecidableLE K]
def TailBound (J:RadialIntegral K)(f:K→K)(M:K):Prop:=∀r,0≤r→r≤1→AbsLE (J.I f r 1) M
def TailNull (J:RadialIntegral K)(f:Nat→K→K):Prop:=∀e,0<e→Ev (fun N=>TailBound J (f N) e)
theorem bound_tail (J:RadialIntegral K)(g:K→K)(M:K)(hM:0≤M)(hg:Bound01 g M)(hOK:J.OK g):
 TailBound J g M:=by
 intro r hr h1
 have h:=integral_bound J g r 1 M h1 hOK (fun t hr' ht=>hg t (by grind) ht)
 have hM':=OrderedRing.mul_le_mul_of_nonneg_left (show 1-r≤1 by grind) hM
 unfold AbsLE at *
 grind
theorem bound_product (g h:K→K)(M:K)(hM:0≤M)(hg:Bound01 g M)(hh:Bound01 h 1):
 Bound01 (fun t=>g t*h t) M:=by
 intro t ht h1
 have h:=mul_two_bounds (g t) (h t) M 1 hM (by grind) (hg t ht h1) (hh t ht h1)
 unfold AbsLE at *
 grind
theorem primitive_to_tail (J:RadialIntegral K)(f:Nat→K→K)(h:UniformPrimitiveNull J f):TailNull J f:=by
 intro e he
 obtain ⟨N,hN⟩:=h e he
 exact ⟨N,fun m hm r hr h1=>hN m hm r 1 hr h1 (by grind)⟩
theorem correction_null (J:RadialIntegral K)(w A:K→K)(sin:Nat→K→K)
 (hD:0<J.I (fun t=>w t*A t) 0 1)
 (hNull:UniformPrimitiveNull J (fun N t=>w t*A t*sin N t)):
 Lim (fun N=>correction J w A (sin N)) 0:=by
 intro e he
 let D:=J.I (fun t=>w t*A t) 0 1
 have hPos:0<D:=hD
 have hI:=inv_pos _ hPos
 have hCan:=Field.mul_inv_cancel (show D≠0 by grind)
 obtain ⟨N,hN⟩:=hNull (e*D) (OrderedRing.mul_pos he hPos)
 refine ⟨N,?_⟩
 intro m hm
 have h:=hN m hm 0 1 (by grind) (by grind) (by grind)
 have hM:=mul_bound D⁻¹ _ _ (by grind) h
 have hEq:D⁻¹*(e*D)=e:=by grind
 rw[hEq] at hM
 have hQ:D⁻¹*J.I (fun t=>w t*A t*sin m t) 0 1=correction J w A (sin m)-0:=by
   unfold correction
   change D⁻¹*J.I (fun t=>w t*A t*sin m t) 0 1=J.I (fun t=>w t*A t*sin m t) 0 1/D-0
   grind
 rw[hQ] at hM
 exact hM
theorem centered_linear_null (J:RadialIntegral K)(g:K→K)(sin:Nat→K→K)(c:Nat→K)(M:K)
 (hM:0≤M)(hg:TailBound J g M)(hG:J.OK g)
 (hs:∀N,J.OK (fun t=>g t*sin N t))(hP:∀N,J.OK (fun t=>g t*(sin N t-c N)))
 (hS:TailNull J (fun N t=>g t*sin N t))(hc:Lim c 0):
 TailNull J (fun N t=>g t*(sin N t-c N)):=by
 intro e he
 let δ:=e/(2*(M+1))
 have hδ:0<δ:=div_pos _ _ he (by grind)
 obtain ⟨N,hN⟩:=hS (e/2) (div_pos _ _ he (by grind))
 obtain ⟨C,hC⟩:=hc δ hδ
 refine ⟨max N C,?_⟩
 intro m hm r hr h1
 have hcc:=hC m (by omega)
 have hc':AbsLE (c m) δ:=by unfold AbsLE at *;grind
 have h:=linear_primitive J g (sin m) (c m) r (e/2) M δ hG (hs m) (hP m) (by grind) hM (by grind) hc' (hN m (by omega) r hr h1) (hg r hr h1)
 have hCan:δ*(2*(M+1))=e:=Field.div_mul_cancel (by grind)
 unfold AbsLE at *
 grind
theorem centered_square_null (J:RadialIntegral K)(g:K→K)(sin cosTwo:Nat→K→K)(c:Nat→K)(M:K)
 (hM:0≤M)(hg:TailBound J g M)(hG:J.OK g)
 (hs:∀N,J.OK (fun t=>g t*sin N t))(hCo:∀N,J.OK (fun t=>g t*cosTwo N t))
 (hP:∀N,J.OK (fun t=>g t*sq (sin N t-c N)))
 (hTrig:∀N t,0≤t→t≤1→sq (sin N t)=(1-cosTwo N t)/2)
 (hSB:∀N,TailBound J (fun t=>g t*sin N t) M)
 (hC:TailNull J (fun N t=>g t*cosTwo N t))(hc:Lim c 0):
 ∀e,0<e→Ev (fun N=>∀r,0≤r→r≤1→AbsLE (J.I (fun t=>g t*sq (sin N t-c N)) r 1-J.I g r 1/2) e):=by
 intro e he
 let δ:=e/(6*(e+1)*(M+1))
 have hD:0<6*(e+1)*(M+1):=OrderedRing.mul_pos (by grind) (by grind)
 have hδ:0<δ:=div_pos _ _ he hD
 have hCan:δ*(6*(e+1)*(M+1))=e:=Field.div_mul_cancel (by grind)
 have hMul:=OrderedRing.mul_nonneg (show 0≤e by grind) (show 0≤M by grind)
 have hD1:e≤6*(e+1)*(M+1):=by grind
 have hA:=OrderedRing.mul_le_mul_of_nonneg_right hD1 (show 0≤(6*(e+1)*(M+1))⁻¹ by have h:=inv_pos _ hD;grind)
 have hInv:=Field.mul_inv_cancel (show 6*(e+1)*(M+1)≠0 by grind)
 have hδ1:δ≤1:=by unfold δ;grind
 have hM1:=OrderedRing.mul_nonneg (show 0≤δ by grind) (show 0≤M by grind)
 have hM2:=OrderedRing.mul_nonneg (show 0≤δ*e by exact OrderedRing.mul_nonneg (by grind) (by grind)) (show 0≤M+1 by grind)
 have hM3:=OrderedRing.mul_le_mul_of_nonneg_right hδ1 (show 0≤δ*M by grind)
 obtain ⟨N,hN⟩:=hC e he
 obtain ⟨C,hCC⟩:=hc δ hδ
 refine ⟨max N C,?_⟩
 intro m hm r hr h1
 have hcc:=hCC m (by omega)
 have hc':AbsLE (c m) δ:=by unfold AbsLE at *;grind
 have h:=square_primitive J g (sin m) (cosTwo m) (c m) r e M δ hG (hs m) (hCo m) (hP m)
   (fun t ht ht'=>hTrig m t (by grind) ht') (by grind) hM (by grind) hc'
   (hN m (by omega) r hr h1) (hSB m r hr h1) (hg r hr h1)
 unfold AbsLE at *
 grind
theorem actual_centered_oscillation (sup:SupExists (K:=K))(J:RadialIntegral K)(w A gL gQ:K→K)
 (sin cosTwo:Nat→K→K)(M0 ML MQ:K)
 (hM0:0≤M0)(hML:0≤ML)(hMQ:0≤MQ)
 (hG0:Bound01 (fun t=>w t*A t) M0)(hGL:Bound01 gL ML)(hGQ:Bound01 gQ MQ)
 (hUC0:UC01 (fun t=>w t*A t))(hUCL:UC01 gL)(hUCQ:UC01 gQ)
 (hD:0<J.I (fun t=>w t*A t) 0 1)
 (hOKL:J.OK gL)(hOKQ:J.OK gQ)
 (hSin:∀N,Bound01 (sin N) 1)(hCos:∀N,Bound01 (cosTwo N) 1)
 (hOS:∀N,J.OK (sin N))(hOC:∀N,J.OK (cosTwo N))
 (hNullS:UniformPrimitiveNull J sin)(hNullC:UniformPrimitiveNull J cosTwo)
 (hP0:∀N,J.OK (fun t=>w t*A t*sin N t))
 (hPL:∀N,J.OK (fun t=>gL t*sin N t))
 (hPQS:∀N,J.OK (fun t=>gQ t*sin N t))
 (hPQC:∀N,J.OK (fun t=>gQ t*cosTwo N t))
 (hLC:∀N,J.OK (fun t=>gL t*(sin N t-correction J w A (sin N))))
 (hQC:∀N,J.OK (fun t=>gQ t*sq (sin N t-correction J w A (sin N))))
 (hTrig:∀N t,0≤t→t≤1→sq (sin N t)=(1-cosTwo N t)/2):
 Lim (fun N=>correction J w A (sin N)) 0∧
 TailNull J (fun N t=>gL t*(sin N t-correction J w A (sin N)))∧
 (∀e,0<e→Ev (fun N=>∀r,0≤r→r≤1→AbsLE (J.I (fun t=>gQ t*sq (sin N t-correction J w A (sin N))) r 1-J.I gQ r 1/2) e)):=by
 let c:=fun N=>correction J w A (sin N)
 have h0:=uniform_weighted_null sup J (fun t=>w t*A t) sin M0 hM0 hG0 hUC0 hSin hOS hP0 hNullS
 have hC:=correction_null J w A sin hD h0
 have hL:=uniform_weighted_null sup J gL sin ML hML hGL hUCL hSin hOS hPL hNullS
 have hQ:=uniform_weighted_null sup J gQ cosTwo MQ hMQ hGQ hUCQ hCos hOC hPQC hNullC
 have hTL:=bound_tail J gL ML hML hGL hOKL
 have hTQ:=bound_tail J gQ MQ hMQ hGQ hOKQ
 have hTS:∀N,TailBound J (fun t=>gQ t*sin N t) MQ:=fun N=>bound_tail J _ MQ hMQ (bound_product gQ (sin N) MQ hMQ hGQ (hSin N)) (hPQS N)
 exact ⟨hC,centered_linear_null J gL sin c ML hML hTL hOKL hPL hLC (primitive_to_tail J _ hL) hC,
   centered_square_null J gQ sin cosTwo c MQ hMQ hTQ hOKQ hPQS hPQC hQC hTrig hTS (primitive_to_tail J _ hQ) hC⟩
#print axioms bound_tail
#print axioms bound_product
#print axioms primitive_to_tail
#print axioms correction_null
#print axioms centered_linear_null
#print axioms centered_square_null
#print axioms actual_centered_oscillation
end PeelingCenteredOscillation

