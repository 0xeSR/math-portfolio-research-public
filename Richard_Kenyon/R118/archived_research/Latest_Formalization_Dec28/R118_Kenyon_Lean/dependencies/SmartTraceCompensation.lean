import SmartCommonTrace
import SmartScaling
namespace SmartTraceCompensation
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast

theorem psd_cauchy_general {n:Nat}(A:Matrix (K:=K) n)(hA:PSD A)(p q:V (K:=K) n):
 (bilin A p q)*(bilin A p q)≤bilin A p p*bilin A q q:=by
 have hQ:=hA.2 q
 by_cases hq:0<bilin A q q
 · have h:=psd_projection_bound A hA p q hq
   have hm:=OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤bilin A q q by grind)
   have hc:bilin A q q*(bilin A q q)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have he:bilin A p q*bilin A p q*(bilin A q q)⁻¹*bilin A q q=bilin A p q*bilin A p q:=by grind
   rwa[he] at hm
 · have hz:bilin A q q=0:=by grind
   by_cases h:bilin A p q=0
   · rw[h,hz];grind
   · exfalso
     let s:= -(bilin A p p+1)*(2*bilin A p q)⁻¹
     have hpos:=hA.2 (addV p (scale s q))
     rw[bilin_add_left,bilin_add_right,bilin_add_right,bilin_scale_right,bilin_scale_left,bilin_scale_left,bilin_scale_right] at hpos
     rw[bilin_symm A hA.1 q p,hz] at hpos
     have hc:(2*bilin A p q)*(2*bilin A p q)⁻¹=1:=Field.mul_inv_cancel (by grind)
     have he:bilin A p p+s*bilin A p q+(s*bilin A p q+s*(s*0))= -1:=by unfold s;grind
     rw[he] at hpos
     grind

def eye {n:Nat}:Matrix (K:=K) n:=fun i j=>if i=j then 1 else 0
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem eye_mv {n:Nat}(p:V (K:=K) n):mv eye p=p:=by
 funext i
 unfold mv dot eye
 rw[sum_single _ i (fun j hj=>by rw[if_neg (Ne.symm hj)];grind)]
 rw[if_pos rfl];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilin_eye {n:Nat}(p q:V (K:=K) n):bilin eye p q=dot p q:=by unfold bilin;rw[eye_mv]
theorem eye_psd {n:Nat}:PSD (eye (K:=K) (n:=n)):=by
 constructor
 · intro i j;unfold eye;by_cases h:i=j
   · subst j;simp
   · rw[if_neg h,if_neg (Ne.symm h)]
 · intro u;rw[bilin_eye];exact dot_self_nonneg u

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilin_mat_sub {n:Nat}(A B:Matrix (K:=K) n)(p q:V (K:=K) n):
 bilin (matSub A B) p q=bilin A p q-bilin B p q:=by
 rw[bilin_expansion,bilin_expansion,bilin_expansion]
 unfold matSub
 have h:(fun i:Fin n=>sumV (fun j:Fin n=>p i*(A i j-B i j)*q j))=
     (fun i=>sumV (fun j:Fin n=>p i*A i j*q j)+(-1)*sumV (fun j:Fin n=>p i*B i j*q j)):=by
   funext i
   have hh:(fun j:Fin n=>p i*(A i j-B i j)*q j)=(fun j=>p i*A i j*q j+(-1)*(p i*B i j*q j)):=by funext j;grind
   rw[hh,sum_add,sum_scale]
 rw[h,sum_add,sum_scale];grind

theorem lower_shift_psd {n:Nat}(A:Matrix (K:=K) n)(lam Lam:K)(h:Elliptic lam Lam A):
 PSD (matSub A (matScale lam eye)):=by
 constructor
 · intro i j
   unfold matSub matScale
   rw[h.1 i j,(eye_psd (K:=K) (n:=n)).1 i j]
 · intro p
   rw[bilin_mat_sub]
   change 0≤bilin A p p-bilin (fun i j=>lam*eye i j) p p
   rw[bilin_mat_scale,bilin_eye]
   have h1:=(h.2 p).1
   grind

-- Actual perpendicular trace absorbs both squared cross-vector norms.
theorem perpendicular_trace_bound {n l:Nat}(A:Matrix (K:=K) n)(lam Lam:K)
 (hA:Elliptic lam Lam A)(hl:0≤lam)
 (e:Fin l→V (K:=K) n)(hE:Orthonormal e)(p:V (K:=K) n)
 (hPerp:∀i,dot (e i) p=0):
 sumV (fun i=>bilin A (e i) p*bilin A (e i) p)≤
 (perpTrace A e-(l:K)*lam)*bilin A p p:=by
 let B:=matSub A (matScale lam eye)
 have hB:PSD B:=lower_shift_psd A lam Lam hA
 have hPoint:∀i,bilin A (e i) p*bilin A (e i) p≤(bilin A (e i) (e i)-lam)*bilin A p p:=by
   intro i
   have h:=psd_cauchy_general B hB (e i) p
   unfold B at h
   rw[bilin_mat_sub,bilin_mat_sub,bilin_mat_sub] at h
   change (bilin A (e i) p-bilin (fun i j=>lam*eye i j) (e i) p)*
     (bilin A (e i) p-bilin (fun i j=>lam*eye i j) (e i) p)≤
     (bilin A (e i) (e i)-bilin (fun i j=>lam*eye i j) (e i) (e i))*
     (bilin A p p-bilin (fun i j=>lam*eye i j) p p) at h
   rw[bilin_mat_scale,bilin_mat_scale,bilin_mat_scale,bilin_eye,bilin_eye,bilin_eye,hPerp i,hE i i,if_pos rfl] at h
   have he:0≤bilin A (e i) (e i)-lam:=by
     have hh:=(hA.2 (e i)).1
     rw[hE i i,if_pos rfl] at hh
     grind
   have hn:=OrderedRing.mul_nonneg hl (dot_self_nonneg p)
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left (show bilin A p p-lam*dot p p≤bilin A p p by grind) he
   grind
 have h:=sum_le _ _ hPoint
 have he:(fun i:Fin l=>(bilin A (e i) (e i)-lam)*bilin A p p)=
   (fun i=>bilin A p p*bilin A (e i) (e i)+(-1)*(bilin A p p*lam)):=by funext i;grind
 rw[he,sum_add,sum_scale,sum_constant] at h
 unfold perpTrace
 grind

theorem abs_square_bound (x y:K)(hy:0≤y)(h:x*x≤y*y):SmartTorus.absK x≤y:=by
 unfold SmartTorus.absK
 by_cases hx:0≤x
 · rw[if_pos hx]
   by_cases hh:x≤y
   · exact hh
   · have h1:=OrderedRing.mul_lt_mul_of_pos_right (show y<x by grind) (show 0<x by grind)
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show y≤x by grind) hy
     grind
 · rw[if_neg hx]
   by_cases hh:-x≤y
   · exact hh
   · have h1:=OrderedRing.mul_lt_mul_of_pos_right (show y< -x by grind) (show 0< -x by grind)
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show y≤ -x by grind) hy
     grind
theorem actual_perp_cross_bound {n l:Nat}(A:Matrix (K:=K) n)(e:Fin l→V (K:=K) n)(p q:V (K:=K) n)
 (w1 w2:K)(h1:0≤w1)(h2:0≤w2)
 (hW1:w1*w1=sumV (fun i=>bilin A (e i) p*bilin A (e i) p))
 (hW2:w2*w2=sumV (fun i=>bilin A (e i) q*bilin A (e i) q)):
 SmartTorus.absK (perpCross A e p q)≤w1*w2:=by
 let a:V (K:=K) l:=fun i=>bilin A (e i) p
 let b:V (K:=K) l:=fun i=>bilin A (e i) q
 have h:=psd_cauchy_general eye eye_psd a b
 rw[bilin_eye,bilin_eye,bilin_eye] at h
 have hA:dot a a=w1*w1:=hW1.symm
 have hB:dot b b=w2*w2:=hW2.symm
 rw[hA,hB] at h
 have he:dot a b=perpCross A e p q:=rfl
 rw[he] at h
 have hsq:perpCross A e p q*perpCross A e p q≤(w1*w2)*(w1*w2):=by grind
 exact abs_square_bound _ _ (OrderedRing.mul_nonneg h1 h2) hsq
theorem actual_dual_cross_bound {n:Nat}(x y:V (K:=K) n)(hW:0<gramW x y)(r s:K)
 (hr:0<r)(hs:0<s)(hR:r*r=dot (dualP x y) (dualP x y))(hS:s*s=dot (dualQ x y) (dualQ x y)):
 SmartTorus.absK (dot x y*(gramW x y)⁻¹)≤r*s:=by
 obtain ⟨hp,hq⟩:=dual_norm_exact x y hW
 let d:=gramW x y
 have hG:dot x y*dot x y≤dot x x*dot y y:=by unfold gramW at hW;grind
 have hInv:(d⁻¹)*(d⁻¹)≥0:=square_nonnegative _
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hG hInv
 have hP:r*r=dot y y*d⁻¹:=by rw[hR,hp]
 have hQ:s*s=dot x x*d⁻¹:=by rw[hS,hq]
 have hProd:(r*s)*(r*s)=dot x x*dot y y*(d⁻¹*d⁻¹):=by grind
 have hSq:(dot x y*d⁻¹)*(dot x y*d⁻¹)≤(r*s)*(r*s):=by rw[hProd];grind
 exact abs_square_bound _ _ (OrderedRing.mul_nonneg (by grind) (by grind)) hSq

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dual_perp_orthogonal {n l:Nat}(x y:V (K:=K) n)(e:Fin l→V (K:=K) n)
 (hOrtho:∀i,dot (e i) x=0∧dot (e i) y=0):
 (∀i,dot (e i) (dualP x y)=0)∧∀i,dot (e i) (dualQ x y)=0:=by
 constructor <;> intro i
 · unfold dualP tangent
   rw[dot_add_right,dot_add_right,dot_scale,dot_scale,dot_zero,(hOrtho i).1,(hOrtho i).2]
   grind
 · unfold dualQ tangent
   rw[dot_add_right,dot_add_right,dot_scale,dot_scale,dot_zero,(hOrtho i).1,(hOrtho i).2]
   grind

-- Principal arbitrary-dimensional exponent theorem conditioned solely on
-- the actual limiting viscosity covariance pairs and standard geometry /
-- positive square-root realization, NOT on the scalar equation (5).
theorem actual_dual_exponent_bound {n l:Nat}(x y:V (K:=K) n)(hW:0<gramW x y)
 (e:Fin l→V (K:=K) n)(hE:Orthonormal e)
 (hOrtho:∀i,dot (e i) x=0∧dot (e i) y=0)
 (hSpan:∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u))
 (A:Matrix (K:=K) n)(lam Lam alpha beta r s pR qR w1 w2:K)
 (hl:0<lam)(hL:lam≤Lam)(hA:Elliptic lam Lam A)
 (hr:0<r)(hs:0<s)(hpR:0<pR)(hqR:0<qR)(hw1:0≤w1)(hw2:0≤w2)
 (hr2:r*r=bilin A (dualP x y) (dualP x y))(hs2:s*s=bilin A (dualQ x y) (dualQ x y))
 (hp2:pR*pR=dot (dualP x y) (dualP x y))(hq2:qR*qR=dot (dualQ x y) (dualQ x y))
 (hw12:w1*w1=sumV (fun i=>bilin A (e i) (dualP x y)*bilin A (e i) (dualP x y)))
 (hw22:w2*w2=sumV (fun i=>bilin A (e i) (dualQ x y)*bilin A (e i) (dualQ x y)))
 -- Standard PSD covariance realization and actual limiting CIL pair.
 (hPair:∀t,0<t→∃m:Nat,∃w:V (K:=K) m,∃U Vv:Fin m→V (K:=K) n,
    (∀i j,mean w (fun ω=>U ω i*U ω j)=A i j)∧
    (∀i j,mean w (fun ω=>Vv ω i*Vv ω j)=t*t*A i j)∧
    (∀i j,mean w (fun ω=>U ω i*Vv ω j)=crossMatrix A (dualP x y) (dualQ x y) t r s i j)∧
    mean w (fun ω=>Hess x y (U ω) (Vv ω))≤alpha*(r*r)+t*t*beta*(s*s)):
 0<1+alpha-(l:K)*lam/Lam∧0<1+beta-(l:K)*lam/Lam∧
 1≤(1+alpha-(l:K)*lam/Lam)*(1+beta-(l:K)*lam/Lam):=by
 let p:=dualP x y
 let q:=dualQ x y
 let P:=dot p p
 let Q:=dot q q
 let A1:=bilin A p p
 let A2:=bilin A q q
 let T:=perpTrace A e
 let omega:=perpCross A e p q
 let c:=dot x y*(gramW x y)⁻¹
 have hAP:A1≤Lam*P:=(hA.2 p).2
 have hAQ:A2≤Lam*Q:=(hA.2 q).2
 obtain ⟨hOrthoP,hOrthoQ⟩:=dual_perp_orthogonal x y e hOrtho
 have hT1:=perpendicular_trace_bound A lam Lam hA (by grind) e hE p hOrthoP
 have hT2:=perpendicular_trace_bound A lam Lam hA (by grind) e hE q hOrthoQ
 rw[←hw12] at hT1
 rw[←hw22] at hT2
 have hA1:0<A1:=by change 0<bilin A p p;rw[←hr2];exact OrderedRing.mul_pos hr hr
 have hA2:0<A2:=by change 0<bilin A q q;rw[←hs2];exact OrderedRing.mul_pos hs hs
 have T1:(l:K)*lam+w1*w1/A1≤T:=by
   have hi:0≤A1⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
   have hh:=OrderedRing.mul_le_mul_of_nonneg_right hT1 hi
   have hcan:A1*A1⁻¹=1:=Field.mul_inv_cancel (by grind)
   change w1*w1*A1⁻¹≤(T-(l:K)*lam)*A1*A1⁻¹ at hh
   have he:(T-(l:K)*lam)*A1*A1⁻¹=T-(l:K)*lam:=by grind
   rw[he] at hh
   grind
 have T2:(l:K)*lam+w2*w2/A2≤T:=by
   have hi:0≤A2⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
   have hh:=OrderedRing.mul_le_mul_of_nonneg_right hT2 hi
   have hcan:A2*A2⁻¹=1:=Field.mul_inv_cancel (by grind)
   change w2*w2*A2⁻¹≤(T-(l:K)*lam)*A2*A2⁻¹ at hh
   have he:(T-(l:K)*lam)*A2*A2⁻¹=T-(l:K)*lam:=by grind
   rw[he] at hh
   grind
 have hOmega:SmartTorus.absK omega≤w1*w2:=actual_perp_cross_bound A e p q w1 w2 hw1 hw2 hw12 hw22
 have hC:SmartTorus.absK c≤pR*qR:=actual_dual_cross_bound x y hW pR qR hpR hqR hp2 hq2
 apply SmartScaling.from_five alpha beta lam Lam (l:K) A1 A2 P Q T w1 w2 omega c r s pR qR
      hl hL (by grind) hr hs hpR hqR hr2 hs2 hp2 hq2 hAP hAQ T1 T2 hOmega hC
 intro t ht
 obtain ⟨m,w,U,Vv,hU,hV,hUV,hI⟩:=hPair t ht
 have hh:=five_from_actual_covariance x y hW e hE hSpan A w U Vv t r s alpha beta hr hs hr2 hs2 hU hV hUV hI
 dsimp at hh
 change _≤_ at hh
 have h1:r*r=A1:=hr2
 have h2:s*s=A2:=hs2
 rw[h1,h2] at hh
 change 2*t*r*s+(P+t*t*Q)*T+2*t*c*(omega*(r*s)⁻¹)≤_ at hh
 grind
end SmartTraceCompensation
#print axioms SmartTraceCompensation.psd_cauchy_general
#print axioms SmartTraceCompensation.eye_mv
#print axioms SmartTraceCompensation.bilin_eye
#print axioms SmartTraceCompensation.eye_psd
#print axioms SmartTraceCompensation.bilin_mat_sub
#print axioms SmartTraceCompensation.lower_shift_psd
#print axioms SmartTraceCompensation.perpendicular_trace_bound

#print axioms SmartTraceCompensation.abs_square_bound
#print axioms SmartTraceCompensation.actual_perp_cross_bound
#print axioms SmartTraceCompensation.actual_dual_cross_bound
#print axioms SmartTraceCompensation.dual_perp_orthogonal
#print axioms SmartTraceCompensation.actual_dual_exponent_bound
