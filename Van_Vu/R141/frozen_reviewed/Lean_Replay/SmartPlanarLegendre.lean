import SmartFundamentalLog
namespace SmartPlanarLegendre
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartMatrixLimit SmartCILAssembly SmartRealCompactness SmartWedgeMinimum SmartCILError SmartCompactSequence SmartLogJetCalculus SmartFundamentalLog SmartTraceCompensation
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem exp_zero (log exp:K→K)(hLog:LogData log)(hExp:ExpData log exp):exp 0=1:=by
 have h:=hExp.2.2.2.1 1 (by grind)
 rwa[hLog.1] at h

theorem exp_neg_mul (log exp:K→K)(hLog:LogData log)(hExp:ExpData log exp)(a:K):
 exp (-a)*exp a=1:=by
 rw[←hExp.2.2.2.2.1]
 have he: -a+a=0:=by grind
 rw[he,exp_zero log exp hLog hExp]

theorem phi_scale_neg {n:Nat}(log exp:K→K)(hLog:LogData log)(hExp:ExpData log exp)
 (alpha:K)(Phi:V (K:=K) n→K)(hFund:FundamentalHom log exp alpha Phi)
 (x:V (K:=K) n)(hx:0<dot x x)(t:K)(ht:0<t)(ha:alpha≠0):
 Phi (scale t x)=exp (-alpha*log t)*Phi x:=by
 have h:=hFund.2.2 x hx t ht ha
 have hc:=exp_neg_mul log exp hLog hExp (alpha*log t)
 have he:-(alpha*log t)= -alpha*log t:=by grind
 rw[he] at hc
 calc
   _=(exp (-alpha*log t)*exp (alpha*log t))*Phi (scale t x):=by rw[hc];grind
   _=exp (-alpha*log t)*Phi x:=by rw[show (exp (-alpha*log t)*exp (alpha*log t))*Phi (scale t x)=exp (-alpha*log t)*(exp (alpha*log t)*Phi (scale t x)) by grind,h]

theorem taylor_coeff_unique (ts:Nat→K)(hT:Conv ts 0)(hPos:∀k,0<ts k)
 (a b c d:K)(rs ss:Nat→K)(hR:Conv rs 0)(hS:Conv ss 0)
 (hEq:∀k,ts k*a+(2:K)⁻¹*(ts k*ts k)*b+ts k*ts k*rs k=
   ts k*c+(2:K)⁻¹*(ts k*ts k)*d+ts k*ts k*ss k):a=c∧b=d:=by
 have hStep:∀k,a+(2:K)⁻¹*ts k*b+ts k*rs k=c+(2:K)⁻¹*ts k*d+ts k*ss k:=by
   intro k
   have h:=hEq k
   have hcan:ts k*(ts k)⁻¹=1:=Field.mul_inv_cancel (by have h:=hPos k;grind)
   have he:ts k*(a+(2:K)⁻¹*ts k*b+ts k*rs k)=ts k*(c+(2:K)⁻¹*ts k*d+ts k*ss k):=by grind
   have h1:=congrArg (fun x=> (ts k)⁻¹*x) he
   grind
 have hL:=conv_add _ _ _ _ (conv_add _ _ _ _ (conv_const a)
   (conv_mul _ _ _ _ (conv_mul _ _ _ _ (conv_const ((2:K)⁻¹)) hT) (conv_const b))) (conv_mul _ _ _ _ hT hR)
 have hR':=conv_add _ _ _ _ (conv_add _ _ _ _ (conv_const c)
   (conv_mul _ _ _ _ (conv_mul _ _ _ _ (conv_const ((2:K)⁻¹)) hT) (conv_const d))) (conv_mul _ _ _ _ hT hS)
 have hA:=conv_le _ _ _ _ hL hR' (fun k=>by rw[hStep k];exact Std.le_refl _)
 have hB:=conv_le _ _ _ _ hR' hL (fun k=>by rw[hStep k];exact Std.le_refl _)
 have hac:a=c:=by grind
 have hStep2:∀k,(2:K)⁻¹*b+rs k=(2:K)⁻¹*d+ss k:=by
   intro k
   have h:=hStep k
   rw[hac] at h
   have hcan:ts k*(ts k)⁻¹=1:=Field.mul_inv_cancel (by have h:=hPos k;grind)
   have he:ts k*((2:K)⁻¹*b+rs k)=ts k*((2:K)⁻¹*d+ss k):=by grind
   have h1:=congrArg (fun x=>(ts k)⁻¹*x) he
   grind
 have hL2:=conv_add _ _ _ _ (conv_const ((2:K)⁻¹*b)) hR
 have hR2:=conv_add _ _ _ _ (conv_const ((2:K)⁻¹*d)) hS
 have h1:=conv_le _ _ _ _ hL2 hR2 (fun k=>by rw[hStep2 k];exact Std.le_refl _)
 have h2:=conv_le _ _ _ _ hR2 hL2 (fun k=>by rw[hStep2 k];exact Std.le_refl _)
 have hcan:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 exact ⟨hac,by grind⟩

theorem radial_euler_curvature {n:Nat}(sup:SupExists (K:=K))(log exp:K→K)
 (hLog:LogData log)(hLogT:LogTaylor log)(hExp:ExpData log exp)(alpha:K)
 (Phi:V (K:=K) n→K)(hFund:FundamentalHom log exp alpha Phi)
 (x g:V (K:=K) n)(H:Matrix (K:=K) n)(hx:0<dot x x)(hTaylor:DirectionalTaylor Phi x g H):
 (alpha=0→dot g x= -1∧bilin H x x=1)∧
 (alpha≠0→dot g x= -alpha*Phi x∧bilin H x x=alpha*(alpha+1)*Phi x):=by
 obtain ⟨ts,hPos,hT⟩:=positive_null_from_sup sup
 obtain ⟨r,hR,hRad⟩:=hTaylor x ts hT
 obtain ⟨s,hS,hLogR⟩:=hLogT 1 (by grind) ts hT (fun k=>by have h:=hPos k;grind)
 have hLogEq:∀k,log (1+ts k)=ts k-(2:K)⁻¹*(ts k*ts k)+ts k*ts k*s k:=by
   intro k
   have h:=hLogR k
   rw[hLog.1] at h
   have h1:(1:K)⁻¹=1:=by have h:=Field.mul_inv_cancel (show (1:K)≠0 by grind);grind
   rw[h1] at h
   grind
 have hScale:∀k,addV x (scale (ts k) x)=scale (1+ts k) x:=by intro k;funext i;unfold addV scale;grind
 constructor
 · intro ha
   have hNeg:=conv_neg s 0 hS
   have h0:-(0:K)=0:=by grind
   rw[h0] at hNeg
   apply taylor_coeff_unique ts hT hPos (dot g x) (bilin H x x) (-1) 1 r (fun k=> -s k) hR hNeg
   intro k
   have h1:=hRad k
   rw[hScale,hFund.2.1 x hx (1+ts k) (by have h:=hPos k;grind) ha,hLogEq] at h1
   grind
 · intro ha
   let q:Nat→K:=fun k=>1+ts k*(-(2:K)⁻¹+s k)
   have hQ:Conv q 1:=by
     have hh:=conv_add _ _ _ _ (conv_const 1) (conv_mul _ _ _ _ hT (conv_add _ _ _ _ (conv_const (-(2:K)⁻¹)) hS))
     have he:(1:K)+0*(-(2:K)⁻¹+0)=1:=by grind
     rwa[he] at hh
   have hLQ:∀k,log (1+ts k)=ts k*q k:=by intro k;rw[hLogEq];unfold q;grind
   let es:Nat→K:=fun k=> -alpha*(ts k*q k)
   have hES:Conv es 0:=by
     have h:=conv_mul _ _ _ _ (conv_const (-alpha)) (conv_mul _ _ _ _ hT hQ)
     have he: -alpha*((0:K)*1)=0:=by grind
     rwa[he] at h
   obtain ⟨u,hU,hExpR⟩:=hExp.2.2.2.2.2 0 es hES
   let v:Nat→K:=fun k=>Phi x*(-alpha*s k+(2:K)⁻¹*alpha*alpha*(q k*q k-1)+alpha*alpha*q k*q k*u k)
   have hV:Conv v 0:=by
     have h1:=conv_mul _ _ _ _ (conv_const (-alpha)) hS
     have h2:=conv_mul _ _ _ _ (conv_const ((2:K)⁻¹*alpha*alpha)) (conv_sub _ _ _ _ (conv_mul _ _ _ _ hQ hQ) (conv_const 1))
     have h3:=conv_mul _ _ _ _ (conv_mul _ _ _ _ (conv_mul _ _ _ _ (conv_const (alpha*alpha)) hQ) hQ) hU
     have h:=conv_mul _ _ _ _ (conv_const (Phi x)) (conv_add _ _ _ _ (conv_add _ _ _ _ h1 h2) h3)
     have he:Phi x*(-alpha*0+(2:K)⁻¹*alpha*alpha*(1*1-1)+alpha*alpha*1*1*0)=0:=by grind
     rwa[he] at h
   apply taylor_coeff_unique ts hT hPos (dot g x) (bilin H x x) (-alpha*Phi x) (alpha*(alpha+1)*Phi x) r v hR hV
   intro k
   have h1:=hRad k
   have ht:0<1+ts k:=by have h:=hPos k;grind
   rw[hScale,phi_scale_neg log exp hLog hExp alpha Phi hFund x hx _ ht ha,hLQ] at h1
   have h2:=hExpR k
   have h0:=exp_zero log exp hLog hExp
   rw[h0] at h2
   have he:(0:K)+es k=es k:=by grind
   rw[he] at h2
   change exp (es k)*Phi x= _ at h1
   rw[h2] at h1
   unfold es q at h1
   unfold v q
   grind

theorem small_positive_steps {n:Nat}(sup:SupExists (K:=K))(x u:V (K:=K) n)(hx:0<dot x x):
 ∃ts:Nat→K,(∀k,0<ts k)∧Conv ts 0∧∀k,0<dot (addV x (scale (ts k) u)) (addV x (scale (ts k) u)):=by
 obtain ⟨δ,hδ,_,hBox⟩:=punctured_box x hx 1 (by grind)
 obtain ⟨B,hB,hU⟩:=finite_coordinate_bound u
 let e:=δ*(1+B)⁻¹
 have hInv:0<(1+B)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have he:0<e:=OrderedRing.mul_pos hδ hInv
 have hcan:(1+B)*(1+B)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hEq:(1+B)*e=δ:=by unfold e;grind
 obtain ⟨ts,hPos,hConv⟩:=positive_null_from_sup sup
 obtain ⟨N,hN⟩:=hConv e he
 let rs:Nat→K:=fun k=>ts (k+N)
 have hR:=conv_subseq ts 0 hConv (fun k=>k+N) (by intro i j hij;change i+N<j+N;omega)
 refine ⟨rs,fun k=>hPos (k+N),hR,?_⟩
 intro k
 apply hBox
 intro i
 have hT:=hN (k+N) (by omega)
 have ht:Bound e (ts (k+N)):=by unfold Bound at *;grind
 have hProd:=product_bound e B (ts (k+N)) (u i) (Std.le_of_lt he) hB ht (hU i)
 unfold Bound scale rs at *
 grind

theorem gradient_homogeneity {n:Nat}(sup:SupExists (K:=K))(log exp:K→K)
 (hLog:LogData log)(hExp:ExpData log exp)(alpha:K)
 (Phi:V (K:=K) n→K)(hFund:FundamentalHom log exp alpha Phi)
 (G:V (K:=K) n→V (K:=K) n)(H:V (K:=K) n→Matrix (K:=K) n)
 (hTaylor:∀x,0<dot x x→DirectionalTaylor Phi x (G x) (H x))
 (x:V (K:=K) n)(hx:0<dot x x)(t:K)(ht:0<t):
 G (scale t x)=scale (exp (-(alpha+1)*log t)) (G x):=by
 let c:=exp (-alpha*log t)
 let b:K:=@ite K (alpha=0) (Classical.propDecidable _) (-log t) 0
 have hScale:∀z:V (K:=K) n,0<dot z z→Phi (scale t z)=c*Phi z+b:=by
   intro z hz
   by_cases ha:alpha=0
   · unfold c b;rw[if_pos ha,ha,hFund.2.1 z hz t ht ha]
     have he:-(0:K)*log t=0:=by grind
     rw[he,exp_zero log exp hLog hExp];grind
   · unfold b;rw[if_neg ha,phi_scale_neg log exp hLog hExp alpha Phi hFund z hz t ht ha]
     unfold c;grind
 have hxt:0<dot (scale t x) (scale t x):=by rw[dot_scale_left,dot_scale];exact OrderedRing.mul_pos ht (OrderedRing.mul_pos ht hx)
 have hDot:∀u:V (K:=K) n,t*dot (G (scale t x)) u=c*dot (G x) u:=by
   intro u
   obtain ⟨ts,hPos,hT,hNear⟩:=small_positive_steps sup x u hx
   obtain ⟨r,hR,hOrig⟩:=hTaylor x hx u ts hT
   obtain ⟨s,hS,hScaled⟩:=hTaylor (scale t x) hxt (scale t u) ts hT
   have hMove:∀k,addV (scale t x) (scale (ts k) (scale t u))=scale t (addV x (scale (ts k) u)):=by intro k;funext i;unfold addV scale;grind
   have hSC:=conv_mul _ _ _ _ (conv_const c) hR
   have he:c*(0:K)=0:=by grind
   rw[he] at hSC
   have hEq:∀k,ts k*dot (G (scale t x)) (scale t u)+(2:K)⁻¹*(ts k*ts k)*bilin (H (scale t x)) (scale t u) (scale t u)+ts k*ts k*s k=
     ts k*(c*dot (G x) u)+(2:K)⁻¹*(ts k*ts k)*(c*bilin (H x) u u)+ts k*ts k*(c*r k):=by
     intro k
     have h1:=hScaled k
     rw[hMove,hScale _ (hNear k),hScale x hx,hOrig] at h1
     grind
   have h:=taylor_coeff_unique ts hT hPos _ _ _ _ s (fun k=>c*r k) hS hSC hEq
   have h1:=h.1
   rw[dot_scale] at h1
   exact h1
 have htc:t*t⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hExpNeg:=exp_neg_mul log exp hLog hExp (log t)
 rw[hExp.2.2.2.1 t ht] at hExpNeg
 have hNeg:exp (-log t)=t⁻¹:=by grind
 have hMul:exp (-(alpha+1)*log t)=c*t⁻¹:=by
   rw[show -(alpha+1)*log t= -alpha*log t+ -log t by grind,hExp.2.2.2.2.1,hNeg]
 funext i
 have h:=hDot (basis i)
 rw[dot_basis,dot_basis] at h
 rw[hMul]
 change G (scale t x) i=(c*t⁻¹)*G x i
 have hh:=congrArg (fun v=>t⁻¹*v) h
 have h1:t⁻¹*(t*G (scale t x) i)=G (scale t x) i:=by
   calc
     _=(t*t⁻¹)*G (scale t x) i:=by grind
     _=_:=by rw[htc];grind
 rw[h1] at hh
 exact hh.trans (by grind)

theorem radial_positive_curvature {n:Nat}(sup:SupExists (K:=K))(log exp:K→K)
 (hLog:LogData log)(hLogT:LogTaylor log)(hExp:ExpData log exp)(alpha:K)(ha:0<1+alpha)
 (Phi:V (K:=K) n→K)(hFund:FundamentalHom log exp alpha Phi)
 (x g:V (K:=K) n)(H:Matrix (K:=K) n)(hx:0<dot x x)(hTaylor:DirectionalTaylor Phi x g H):
 dot g x<0∧0<dot g g∧0<bilin H x x:=by
 have h:=radial_euler_curvature sup log exp hLog hLogT hExp alpha Phi hFund x g H hx hTaylor
 have hResult:dot g x<0∧0<bilin H x x:=by
   by_cases hα:alpha=0
   · have hh:=h.1 hα;grind
   · have hh:=h.2 hα
     have hpos:=hFund.1 x hx hα
     have h2:=OrderedRing.mul_pos ha hpos
     grind
 have hg:0<dot g g:=by
   by_cases hh:0<dot g g
   · exact hh
   · exfalso
     have h0:=dot_self_zero g (by grind)
     have h1:=hResult.1
     rw[h0,zero_dot_left] at h1
     grind
 exact ⟨hResult.1,hg,hResult.2⟩

def rot (z:V (K:=K) 2):V (K:=K) 2:=Fin.lastCases (z 0) (fun _=> -z 1)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rot_scale (z:V (K:=K) 2)(t:K):rot (scale t z)=scale t (rot z):=by
 funext i
 refine Fin.lastCases (motive:=fun i=>rot (scale t z) i=scale t (rot z) i) ?_ ?_ i
 · simp only[rot,scale,Fin.lastCases_last]
 · intro i;simp only[rot,scale,Fin.lastCases_castSucc];grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rot_norm (z:V (K:=K) 2):dot (rot z) (rot z)=dot z z:=by
 unfold dot rot
 simp only[sumV,Fin.lastCases_last,Fin.lastCases_castSucc]
 change 0+(-z 1)*(-z 1)+z 0*z 0=0+z 0*z 0+z 1*z 1
 grind

def GradientInverse (G I:V (K:=K) 2→V (K:=K) 2):Prop:=
 (∀z,0<dot z z→0<dot (I z) (I z)∧G (I z)=z)∧
 (∀x y,0<dot x x→0<dot y y→G x=G y→x=y)

def legendreV (Phi:V (K:=K) 2→K)(I:V (K:=K) 2→V (K:=K) 2)(z:V (K:=K) 2):K:=
 dot (rot z) (I (rot z))-Phi (I (rot z))

def betaOf (alpha:K):K:= -alpha/(1+alpha)

theorem legendre_value (sup:SupExists (K:=K))(log exp:K→K)
 (hLog:LogData log)(hLogT:LogTaylor log)(hExp:ExpData log exp)(alpha:K)
 (Phi:V (K:=K) 2→K)(hFund:FundamentalHom log exp alpha Phi)
 (G I:V (K:=K) 2→V (K:=K) 2)(H:V (K:=K) 2→Matrix (K:=K) 2)
 (hTaylor:∀x,0<dot x x→DirectionalTaylor Phi x (G x) (H x))
 (hI:GradientInverse G I)(z:V (K:=K) 2)(hz:0<dot z z):
 (alpha=0→legendreV Phi I z= -1-Phi (I (rot z)))∧
 (alpha≠0→legendreV Phi I z= -(1+alpha)*Phi (I (rot z))):=by
 have hrot:0<dot (rot z) (rot z):=by rwa[rot_norm]
 obtain ⟨hx,hG⟩:=hI.1 (rot z) hrot
 have h:=radial_euler_curvature sup log exp hLog hLogT hExp alpha Phi hFund (I (rot z)) (G (I (rot z))) (H (I (rot z))) hx (hTaylor _ hx)
 unfold legendreV
 rw[←hG]
 constructor
 · intro ha;have hh:=(h.1 ha).1;grind
 · intro ha;have hh:=(h.2 ha).1;grind

theorem inverse_gradient_scale (sup:SupExists (K:=K))(log exp:K→K)
 (hLog:LogData log)(hExp:ExpData log exp)(alpha:K)(ha:0<1+alpha)
 (Phi:V (K:=K) 2→K)(hFund:FundamentalHom log exp alpha Phi)
 (G I:V (K:=K) 2→V (K:=K) 2)(H:V (K:=K) 2→Matrix (K:=K) 2)
 (hTaylor:∀x,0<dot x x→DirectionalTaylor Phi x (G x) (H x))
 (hI:GradientInverse G I)(z:V (K:=K) 2)(hz:0<dot z z)(t:K)(ht:0<t):
 I (scale t z)=scale (exp (-(1+alpha)⁻¹*log t)) (I z):=by
 let s:=exp (-(1+alpha)⁻¹*log t)
 have hs:0<s:=hExp.1 _
 have hsc: (1+alpha)*(1+alpha)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hst:0<dot (scale t z) (scale t z):=by rw[dot_scale_left,dot_scale];exact OrderedRing.mul_pos ht (OrderedRing.mul_pos ht hz)
 obtain ⟨hx,hG⟩:=hI.1 z hz
 obtain ⟨hx',hG'⟩:=hI.1 (scale t z) hst
 have hxs:0<dot (scale s (I z)) (scale s (I z)):=by rw[dot_scale_left,dot_scale];exact OrderedRing.mul_pos hs (OrderedRing.mul_pos hs hx)
 apply hI.2 _ _ hx' hxs
 rw[hG',gradient_homogeneity sup log exp hLog hExp alpha Phi hFund G H hTaylor (I z) hx s hs,hG]
 have he:exp (-(alpha+1)*log s)=t:=by
   unfold s
   rw[hExp.2.2.1]
   have h:-(alpha+1)*(-(1+alpha)⁻¹*log t)=log t:=by grind
   rw[h,hExp.2.2.2.1 t ht]
 rw[he]

theorem legendre_fundamental_hom (sup:SupExists (K:=K))(log exp:K→K)
 (hLog:LogData log)(hLogT:LogTaylor log)(hExp:ExpData log exp)(alpha:K)(ha:0<1+alpha)
 (Phi:V (K:=K) 2→K)(hFund:FundamentalHom log exp alpha Phi)
 (G I:V (K:=K) 2→V (K:=K) 2)(H:V (K:=K) 2→Matrix (K:=K) 2)
 (hTaylor:∀x,0<dot x x→DirectionalTaylor Phi x (G x) (H x))
 (hI:GradientInverse G I):
 FundamentalHom log exp (betaOf alpha) (legendreV Phi I):=by
 let β:=betaOf alpha
 have hcan:(1+alpha)*(1+alpha)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hbeta:β= -alpha*(1+alpha)⁻¹:=by unfold β betaOf;rw[Field.div_eq_mul_inv]
 have hαβ:β=0↔alpha=0:=by rw[hbeta];constructor <;> intro h <;> grind
 have h1:β*( -(1+alpha))=alpha:=by rw[hbeta];grind
 have hVal:=legendre_value sup log exp hLog hLogT hExp alpha Phi hFund G I H hTaylor hI
 constructor
 · intro z hz hb
   have hα:alpha≠0:=by intro h;exact hb (hαβ.mpr h)
   have h:= (hVal z hz).2 hα
   have hrot:0<dot (rot z) (rot z):=by rwa[rot_norm]
   have hx:0<dot (I (rot z)) (I (rot z)):=(hI.1 _ hrot).1
   have hp:=hFund.1 _ hx hα
   rw[h,show β*(-(1+alpha)*Phi (I (rot z)))=(β*(-(1+alpha)))*Phi (I (rot z)) by grind,h1]
   exact hp
 · constructor
   · intro z hz t ht hb
     have hα:=hαβ.mp hb
     have hzt:0<dot (scale t z) (scale t z):=by rw[dot_scale_left,dot_scale];exact OrderedRing.mul_pos ht (OrderedRing.mul_pos ht hz)
     have hrot:0<dot (rot z) (rot z):=by rwa[rot_norm]
     have hx:0<dot (I (rot z)) (I (rot z)):=(hI.1 _ hrot).1
     let s:=exp (-(1+alpha)⁻¹*log t)
     have hs:0<s:=hExp.1 _
     have hIscale:I (rot (scale t z))=scale s (I (rot z)):=by
       rw[rot_scale,inverse_gradient_scale sup log exp hLog hExp alpha ha Phi hFund G I H hTaylor hI _ hrot t ht]
     rw[(hVal (scale t z) hzt).1 hα,(hVal z hz).1 hα,hIscale,hFund.2.1 _ hx s hs hα]
     have hLogS:log s= -log t:=by
       unfold s
       rw[hExp.2.2.1,hα]
       have hOne:(1:K)+0=1:=by grind
       rw[hOne]
       have hInv:(1:K)⁻¹=1:=by have h:=Field.mul_inv_cancel (show (1:K)≠0 by grind);grind
       rw[hInv];grind
     rw[hLogS]
     grind
   · intro z hz t ht hb
     have hα:alpha≠0:=by intro h;exact hb (hαβ.mpr h)
     have hzt:0<dot (scale t z) (scale t z):=by rw[dot_scale_left,dot_scale];exact OrderedRing.mul_pos ht (OrderedRing.mul_pos ht hz)
     have hrot:0<dot (rot z) (rot z):=by rwa[rot_norm]
     have hx:0<dot (I (rot z)) (I (rot z)):=(hI.1 _ hrot).1
     let s:=exp (-(1+alpha)⁻¹*log t)
     have hs:0<s:=hExp.1 _
     have hIscale:I (rot (scale t z))=scale s (I (rot z)):=by
       rw[rot_scale,inverse_gradient_scale sup log exp hLog hExp alpha ha Phi hFund G I H hTaylor hI _ hrot t ht]
     rw[(hVal (scale t z) hzt).2 hα,(hVal z hz).2 hα,hIscale,phi_scale_neg log exp hLog hExp alpha Phi hFund _ hx s hs hα]
     have hLogS:log s= -(1+alpha)⁻¹*log t:=by unfold s;rw[hExp.2.2.1]
     have he:-alpha*log s= -(β*log t):=by rw[hLogS,hbeta];grind
     rw[he]
     have hCancel:=exp_neg_mul log exp hLog hExp (β*log t)
     change exp (β*log t)*(-(1+alpha)*(exp (-(β*log t))*Phi (I (rot z))))=_
     grind

theorem scaling_difference_ratio {n:Nat}(log exp:K→K)(hLog:LogData log)(hExp:ExpData log exp)
 (alpha:K)(f:V (K:=K) n→K)(hF:FundamentalHom log exp alpha f)
 (x:V (K:=K) n)(hx:0<dot x x)(t:K)(ht:0<t):
 f (scale t (scale t x))-f (scale t x)=exp (-alpha*log t)*(f (scale t x)-f x):=by
 have hxt:0<dot (scale t x) (scale t x):=by rw[dot_scale_left,dot_scale];exact OrderedRing.mul_pos ht (OrderedRing.mul_pos ht hx)
 by_cases ha:alpha=0
 · rw[hF.2.1 _ hxt t ht ha,hF.2.1 _ hx t ht ha,ha]
   have he:-(0:K)*log t=0:=by grind
   rw[he,exp_zero log exp hLog hExp];grind
 · rw[phi_scale_neg log exp hLog hExp alpha f hF _ hxt t ht ha]
   have h:=phi_scale_neg log exp hLog hExp alpha f hF x hx t ht ha
   grind

theorem reference_scale_difference_nonzero {n:Nat}(log exp:K→K)(hLog:LogData log)(hExp:ExpData log exp)
 (alpha:K)(f:V (K:=K) n→K)(hF:FundamentalHom log exp alpha f)
 (x:V (K:=K) n)(hx:0<dot x x):
 f (scale (exp 1) x)-f x≠0:=by
 have ht:0<exp 1:=hExp.1 _
 by_cases ha:alpha=0
 · rw[hF.2.1 x hx _ ht ha,hExp.2.2.1];grind
 · rw[phi_scale_neg log exp hLog hExp alpha f hF x hx _ ht ha,hExp.2.2.1]
   have hp:=hF.1 x hx ha
   have hc:f x≠0:=by intro hz;rw[hz] at hp;grind
   have he:exp (-alpha*1)≠1:=by
     intro hh
     have hh2:=congrArg log hh
     rw[hExp.2.2.1,hLog.1] at hh2
     grind
   intro hz
   have hZ:(exp (-alpha*1)-1)*f x=0:=by grind
   have hinv:f x*(f x)⁻¹=1:=Field.mul_inv_cancel hc
   have hR:=congrArg (fun v=>v*(f x)⁻¹) hZ
   grind

theorem affine_exponent_unique {n:Nat}(log exp:K→K)(hLog:LogData log)(hExp:ExpData log exp)
 (alpha beta:K)(f g:V (K:=K) n→K)(hf:FundamentalHom log exp alpha f)(hg:FundamentalHom log exp beta g)
 (c d:K)(hc:0<c)(hAffine:∀x,0<dot x x→g x=c*f x+d)(x:V (K:=K) n)(hx:0<dot x x):alpha=beta:=by
 let t:=exp (1:K)
 have ht:0<t:=hExp.1 _
 have hxt:0<dot (scale t x) (scale t x):=by rw[dot_scale_left,dot_scale];exact OrderedRing.mul_pos ht (OrderedRing.mul_pos ht hx)
 have hxtt:0<dot (scale t (scale t x)) (scale t (scale t x)):=by rw[dot_scale_left,dot_scale];exact OrderedRing.mul_pos ht (OrderedRing.mul_pos ht hxt)
 have h1:=scaling_difference_ratio log exp hLog hExp alpha f hf x hx t ht
 have h2:=scaling_difference_ratio log exp hLog hExp beta g hg x hx t ht
 rw[hAffine _ hxtt,hAffine _ hxt,hAffine _ hx] at h2
 let D:=f (scale t x)-f x
 have hD:D≠0:=reference_scale_difference_nonzero log exp hLog hExp alpha f hf x hx
 have hC:c*D≠0:=by
   intro hz
   have hcan:c*c⁻¹=1:=Field.mul_inv_cancel (by grind)
   have h:=congrArg (fun v=>c⁻¹*v) hz
   grind
 have heq:(exp (-alpha*log t)-exp (-beta*log t))*(c*D)=0:=by unfold D;grind
 have hInv:(c*D)*(c*D)⁻¹=1:=Field.mul_inv_cancel hC
 have he:=congrArg (fun v=>v*(c*D)⁻¹) heq
 have hexp:exp (-alpha*log t)=exp (-beta*log t):=by grind
 have hh:=congrArg log hexp
 rw[hExp.2.2.1 (-alpha*log t),hExp.2.2.1 (-beta*log t)] at hh
 have hl:log t=1:=hExp.2.2.1 _
 rw[hl] at hh
 grind

theorem planar_identity_from_inverse_affine (sup:SupExists (K:=K))(log exp:K→K)
 (hLog:LogData log)(hLogT:LogTaylor log)(hExp:ExpData log exp)(alpha beta:K)(ha:0<1+alpha)
 (Phi Phid:V (K:=K) 2→K)(hFund:FundamentalHom log exp alpha Phi)(hDual:FundamentalHom log exp beta Phid)
 (G I:V (K:=K) 2→V (K:=K) 2)(H:V (K:=K) 2→Matrix (K:=K) 2)
 (hTaylor:∀x,0<dot x x→DirectionalTaylor Phi x (G x) (H x))
 (hI:GradientInverse G I)(c d:K)(hc:0<c)(hAffine:∀x,0<dot x x→Phid x=c*legendreV Phi I x+d):
 beta=betaOf alpha∧(1+alpha)*(1+beta)=1:=by
 have hV:=legendre_fundamental_hom sup log exp hLog hLogT hExp alpha ha Phi hFund G I H hTaylor hI
 let x:V (K:=K) 2:=basis 0
 have hx:0<dot x x:=by unfold x;rw[dot_basis];unfold basis;rw[if_pos rfl];grind
 have he:=affine_exponent_unique log exp hLog hExp (betaOf alpha) beta (legendreV Phi I) Phid hV hDual c d hc hAffine x hx
 refine ⟨he.symm,?_⟩
 rw[←he]
 unfold betaOf
 have hcan:(1+alpha)*(1+alpha)⁻¹=1:=Field.mul_inv_cancel (by grind)
 rw[Field.div_eq_mul_inv]
 grind

theorem psd_trace_positive {n:Nat}(A:Matrix (K:=K) n)(hA:PSD A)(x:V (K:=K) n)(hx:0<bilin A x x):
 0<tr A:=by
 have hD:∀i,0≤A i i:=by intro i;have h:=hA.2 (basis i);rwa[bilin_basis_pair] at h
 by_cases h:0<tr A
 · exact h
 · exfalso
   have h0:∀i,A i i=0:=by
     intro i
     have h1:=sum_ge_each (fun j=>A j j) hD i
     unfold tr at h
     have h2:=hD i
     grind
   have hZ:∀i j,A i j=0:=by
     intro i j
     have h1:=psd_cauchy_general A hA (basis i) (basis j)
     rw[bilin_basis_pair,bilin_basis_pair,bilin_basis_pair,h0 i,h0 j] at h1
     have h2:=square_nonnegative (A i j)
     have he:A i j*A i j=0:=by grind
     grind
   have he:A=(fun _ _=>0):=by funext i j;exact hZ i j
   rw[he,bilin_expansion] at hx
   have hInner:(fun i:Fin n=>sumV (fun j:Fin n=>x i*0*x j))=(fun _=>0):=by
     funext i
     have hh:(fun j:Fin n=>x i*0*x j)=(fun _=>0):=by funext j;grind
     rw[hh,sum_zero]
   rw[hInner,sum_zero] at hx
   grind

theorem nonPSD_from_positive_solution {n:Nat}(F:Matrix (K:=K) n→K)(lam Lam:K)
 (hl:0<lam)(hHom:∀Y:Matrix (K:=K) n,Symmetric Y→∀k:K,0≤k→F (matScale k Y)=k*F Y)
 (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
 (A:Matrix (K:=K) n)(hS:Symmetric A)(hF:F A=0)(x:V (K:=K) n)(hx:0<bilin A x x):
 ¬PSD A:=by
 intro hA
 have hTr:=psd_trace_positive A hA x hx
 have h:= (hH1 A A hS hA).1
 have he:matSub A A=matScale 0 A:=by funext i j;unfold matSub matScale;grind
 rw[he,hHom A hS 0 (by grind),hF] at h
 have hp:=OrderedRing.mul_pos hl hTr
 grind

noncomputable def det2 (A:Matrix (K:=K) 2):K:=A 0 0*A 1 1-A 0 1*A 1 0
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilin2 (A:Matrix (K:=K) 2)(u:V (K:=K) 2):
 bilin A u u=A 0 0*(u 0*u 0)+(A 0 1+A 1 0)*(u 0*u 1)+A 1 1*(u 1*u 1):=by
 rw[bilin_expansion]
 simp only[sumV]
 change (0+(0+u 0*A 0 0*u 0+u 0*A 0 1*u 1))+(0+u 1*A 1 0*u 0+u 1*A 1 1*u 1)=_
 grind

theorem det2_negative {A:Matrix (K:=K) 2}(hS:Symmetric A)
 (x y:V (K:=K) 2)(hx:0<bilin A x x)(hy:bilin A y y<0):det2 A<0:=by
 by_cases hdet:det2 A<0
 · exact hdet
 · exfalso
   let a:=A 0 0
   let b:=A 0 1
   let d:=A 1 1
   have hSym:=hS 0 1
   have hd:0≤a*d-b*b:=by
     unfold det2 at hdet
     rw[←hSym] at hdet
     change ¬a*d-b*b<0 at hdet
     grind
   have form:∀u:V (K:=K) 2,bilin A u u=a*(u 0*u 0)+2*b*(u 0*u 1)+d*(u 1*u 1):=by intro u;rw[bilin2];unfold a b d;grind
   by_cases ha:a=0
   · have hb:b=0:=by
       have h:=square_nonnegative b
       rw[ha] at hd
       have h2:b*b=0:=by grind
       grind
     rw[form x,ha,hb] at hx
     rw[form y,ha,hb] at hy
     by_cases hD:0≤d
     · have h:=OrderedRing.mul_nonneg hD (square_nonnegative (y 1));grind
     · have h:=OrderedRing.mul_nonneg (show 0≤ -d by grind) (square_nonnegative (x 1));grind
   · have hcan:a*a⁻¹=1:=Field.mul_inv_cancel ha
     have hSquare:∀u:V (K:=K) 2,bilin A u u=a*((u 0+b*a⁻¹*u 1)*(u 0+b*a⁻¹*u 1))+(a*d-b*b)*a⁻¹*(u 1*u 1):=by
       intro u;rw[form];grind
     by_cases hp:0<a
     · have hAi:0<a⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hp
       have h1:=OrderedRing.mul_nonneg (Std.le_of_lt hp) (square_nonnegative (y 0+b*a⁻¹*y 1))
       have h2:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hd (Std.le_of_lt hAi)) (square_nonnegative (y 1))
       rw[hSquare y] at hy
       grind
     · have hn:a<0:=by grind
       have hAi:a⁻¹<0:=Field.IsOrdered.inv_neg_iff.mpr hn
       have h1:=OrderedRing.mul_nonneg (show 0≤ -a by grind) (square_nonnegative (x 0+b*a⁻¹*x 1))
       have h2:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hd (show 0≤ -a⁻¹ by grind)) (square_nonnegative (x 1))
       rw[hSquare x] at hx
       grind

theorem planar_solution_det_negative (F:Matrix (K:=K) 2→K)(lam Lam:K)
 (hl:0<lam)(hHom:∀Y:Matrix (K:=K) 2,Symmetric Y→∀k:K,0≤k→F (matScale k Y)=k*F Y)
 (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
 (A:Matrix (K:=K) 2)(hS:Symmetric A)(hF:F A=0)(x:V (K:=K) 2)(hx:0<bilin A x x):det2 A<0:=by
 have hNo:=nonPSD_from_positive_solution F lam Lam hl hHom hH1 A hS hF x hx
 have hEx:∃y:V (K:=K) 2,bilin A y y<0:=by
   by_cases h:∃y:V (K:=K) 2,bilin A y y<0
   · exact h
   · exfalso;apply hNo;refine ⟨hS,?_⟩
     intro y
     by_cases hh:0≤bilin A y y
     · exact hh
     · exfalso;exact h ⟨y,by grind⟩
 obtain ⟨y,hy⟩:=hEx
 exact det2_negative hS x y hx hy

def matMul2 (A B:Matrix (K:=K) 2):Matrix (K:=K) 2:=fun i j=>sumV (fun k=>A i k*B k j)
def trans2 (A:Matrix (K:=K) 2):Matrix (K:=K) 2:=fun i j=>A j i
def mat2 (a b c d:K):Matrix (K:=K) 2:=Fin.lastCases (Fin.lastCases d (fun _=>c)) (fun _=>Fin.lastCases b (fun _=>a))
def JMat:Matrix (K:=K) 2:=mat2 0 (-1) 1 0
def adj2 (A:Matrix (K:=K) 2):Matrix (K:=K) 2:=mat2 (A 1 1) (-A 0 1) (-A 1 0) (A 0 0)
noncomputable def inv2 (A:Matrix (K:=K) 2):Matrix (K:=K) 2:=matScale (det2 A)⁻¹ (adj2 A)
noncomputable def rotatedInv2 (A:Matrix (K:=K) 2):Matrix (K:=K) 2:=matMul2 (matMul2 (trans2 JMat) (inv2 A)) JMat

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem matMul2_apply (A B:Matrix (K:=K) 2)(i j:Fin 2):
 matMul2 A B i j=A i 0*B 0 j+A i 1*B 1 j:=by
 unfold matMul2
 simp only[sumV]
 change 0+A i 0*B 0 j+A i 1*B 1 j=_
 grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rotated_inv2_exact (A:Matrix (K:=K) 2)(hS:Symmetric A):
 rotatedInv2 A=matScale (det2 A)⁻¹ A:=by
 have h:=hS 0 1
 funext i j
 have hFin:∀i:Fin 2,i=0∨i=1:=by
   intro i
   by_cases hi:i.val=0
   · left;apply Fin.ext;exact hi
   · right;apply Fin.ext;have h:=i.isLt;change i.val=1;omega
 rcases hFin i with hi|hi <;> rcases hFin j with hj|hj <;> subst i <;> subst j <;>
   simp only[rotatedInv2,matMul2_apply,trans2,JMat,inv2,adj2,matScale,mat2]
 · change ((0*((det2 A)⁻¹*A 1 1)+1*((det2 A)⁻¹*(-A 1 0)))*0+(0*((det2 A)⁻¹*(-A 0 1))+1*((det2 A)⁻¹*A 0 0))*1)= (det2 A)⁻¹*A 0 0
   grind
 · change ((0*((det2 A)⁻¹*A 1 1)+1*((det2 A)⁻¹*(-A 1 0)))*(-1)+(0*((det2 A)⁻¹*(-A 0 1))+1*((det2 A)⁻¹*A 0 0))*0)= (det2 A)⁻¹*A 0 1
   grind
 · change (((-1)*((det2 A)⁻¹*A 1 1)+0*((det2 A)⁻¹*(-A 1 0)))*0+((-1)*((det2 A)⁻¹*(-A 0 1))+0*((det2 A)⁻¹*A 0 0))*1)= (det2 A)⁻¹*A 1 0
   grind
 · change (((-1)*((det2 A)⁻¹*A 1 1)+0*((det2 A)⁻¹*(-A 1 0)))*(-1)+((-1)*((det2 A)⁻¹*(-A 0 1))+0*((det2 A)⁻¹*A 0 0))*0)= (det2 A)⁻¹*A 1 1
   grind

theorem dual_pde_from_rotated_inverse (F:Matrix (K:=K) 2→K)
 (hHom:∀Y:Matrix (K:=K) 2,Symmetric Y→∀k:K,0≤k→F (matScale k Y)=k*F Y)
 (A:Matrix (K:=K) 2)(hS:Symmetric A)(hDet:det2 A<0)(hF:F A=0):
 dualOp F (rotatedInv2 A)=0:=by
 rw[rotated_inv2_exact A hS]
 unfold dualOp
 have he:matScale (-1) (matScale (det2 A)⁻¹ A)=matScale (-(det2 A)⁻¹) A:=by funext i j;change (-1)*((det2 A)⁻¹*A i j)=(-(det2 A)⁻¹)*A i j;grind
 rw[he,hHom A hS _ (by have h:=Field.IsOrdered.inv_neg_iff.mpr hDet;grind),hF]
 grind

def FundamentalBounds {n:Nat}(f:V (K:=K) n→K):Prop:=
 (∃m:K,∀x,0<dot x x→dot x x≤1→m≤f x)∧
 (∃M:K,∀x,0<dot x x→1≤dot x x→f x≤M)

theorem normalize_point {n:Nat}(sup:SupExists (K:=K))(x:V (K:=K) n)(hx:0<dot x x):
 ∃r:K,∃w:V (K:=K) n,0<r∧dot w w=1∧r*r=dot x x∧x=scale r w:=by
 obtain ⟨r,hr,hr2⟩:=root_positive (roots_from_sup sup) (dot x x) hx
 let w:=scale r⁻¹ x
 have hc:r*r⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hw:dot w w=1:=by unfold w;rw[dot_scale_left,dot_scale,←hr2];grind
 refine ⟨r,w,hr,hw,hr2,?_⟩
 funext i;unfold w scale;grind

theorem normalized_sphere_bounds {n:Nat}(sup:SupExists (K:=K))(f:V (K:=K) n→K)
 (hf:VecCont f (fun v=>dot v v=1)):
 ∃B C:K,0≤B∧0≤C∧∀w,dot w w=1→ -B≤f w∧f w≤C:=by
 obtain ⟨m,hm⟩:=sphere_lower sup f hf
 have hNeg:VecCont (fun w=> -f w) (fun w=>dot w w=1):=by
   intro vs a hVs ha hConv
   exact conv_neg _ _ (hf vs a hVs ha hConv)
 obtain ⟨M,hM⟩:=sphere_lower sup (fun w=> -f w) hNeg
 obtain ⟨B,hB,hmb⟩:=scalar_bound_exists m
 obtain ⟨C,hC,hMc⟩:=scalar_bound_exists M
 refine ⟨B,C,hB,hC,?_⟩
 intro w hw
 have h1:=hm w hw
 have h2:=hM w hw
 unfold Bound at hmb hMc
 grind

theorem fundamental_bounds_from_hom {n:Nat}(sup:SupExists (K:=K))(log exp:K→K)
 (hLog:LogData log)(hExp:ExpData log exp)(alpha:K)(f:V (K:=K) n→K)
 (hFund:FundamentalHom log exp alpha f)(hf:VecCont f (fun v=>dot v v=1)):
 FundamentalBounds f:=by
 obtain ⟨B,C,hB,hC,hBC⟩:=normalized_sphere_bounds sup f hf
 constructor
 · refine ⟨-B,?_⟩
   intro x hx hu
   obtain ⟨r,w,hr,hw,hr2,hxw⟩:=normalize_point sup x hx
   have hR:r≤1:=by
     by_cases h:r≤1
     · exact h
     · exfalso
       have h1:=OrderedRing.mul_pos (show 0<r-1 by grind) (show 0<r+1 by grind)
       grind
   have hLogR:=hLog.2.1 r 1 hr hR
   rw[hLog.1] at hLogR
   have hw0:0<dot w w:=by rw[hw];grind
   have hb: -B≤f w :=(hBC w hw).1
   by_cases ha:alpha=0
   · rw[hxw,hFund.2.1 w hw0 r hr ha];grind
   · rw[hxw,phi_scale_neg log exp hLog hExp alpha f hFund w hw0 r hr ha]
     have hpos:=hFund.1 w hw0 ha
     have hMul:0<exp (-alpha*log r):=hExp.1 _
     by_cases hp:0<alpha
     · have hfPos:0<f w:=by
         by_cases hh:0<f w
         · exact hh
         · exfalso;have h1:=OrderedRing.mul_nonneg (Std.le_of_lt hp) (show 0≤ -f w by grind);grind
       have h1:=OrderedRing.mul_pos hMul hfPos
       grind
     · have hn:alpha<0:=by grind
       have hfNeg:f w<0:=by
         by_cases hh:f w<0
         · exact hh
         · exfalso;have h1:=OrderedRing.mul_nonneg (show 0≤ -alpha by grind) (show 0≤f w by grind);grind
       have h1:=OrderedRing.mul_nonneg (show 0≤ -alpha by grind) (show 0≤ -log r by grind)
       have h2:=hExp.2.1 (-alpha*log r) 0 (by grind)
       rw[exp_zero log exp hLog hExp] at h2
       have h3:=OrderedRing.mul_le_mul_of_nonneg_right h2 (show 0≤ -f w by grind)
       grind
 · refine ⟨C,?_⟩
   intro x hx hl
   obtain ⟨r,w,hr,hw,hr2,hxw⟩:=normalize_point sup x hx
   have hR:1≤r:=by
     by_cases h:1≤r
     · exact h
     · exfalso
       have h1:=OrderedRing.mul_pos (show 0<1-r by grind) (show 0<1+r by grind)
       grind
   have hLogR:=hLog.2.1 1 r (by grind) hR
   rw[hLog.1] at hLogR
   have hw0:0<dot w w:=by rw[hw];grind
   have hb:= (hBC w hw).2
   by_cases ha:alpha=0
   · rw[hxw,hFund.2.1 w hw0 r hr ha];grind
   · rw[hxw,phi_scale_neg log exp hLog hExp alpha f hFund w hw0 r hr ha]
     have hpos:=hFund.1 w hw0 ha
     have hMul:0<exp (-alpha*log r):=hExp.1 _
     by_cases hp:0<alpha
     · have hfPos:0<f w:=by
         by_cases hh:0<f w
         · exact hh
         · exfalso;have h1:=OrderedRing.mul_nonneg (Std.le_of_lt hp) (show 0≤ -f w by grind);grind
       have h1:=OrderedRing.mul_nonneg (Std.le_of_lt hp) hLogR
       have h2:=hExp.2.1 (-alpha*log r) 0 (by grind)
       rw[exp_zero log exp hLog hExp] at h2
       have h3:=OrderedRing.mul_le_mul_of_nonneg_right h2 (Std.le_of_lt hfPos)
       grind
     · have hn:alpha<0:=by grind
       have hfNeg:f w<0:=by
         by_cases hh:f w<0
         · exact hh
         · exfalso;have h1:=OrderedRing.mul_nonneg (show 0≤ -alpha by grind) (show 0≤f w by grind);grind
       have h1:=OrderedRing.mul_pos hMul (show 0< -f w by grind)
       grind

theorem affine_nonlog_constant_zero {n:Nat}(log exp:K→K)(hLog:LogData log)(hExp:ExpData log exp)
 (alpha:K)(ha:alpha≠0)(f g:V (K:=K) n→K)(hf:FundamentalHom log exp alpha f)(hg:FundamentalHom log exp alpha g)
 (c d:K)(hAffine:∀x,0<dot x x→g x=c*f x+d)(x:V (K:=K) n)(hx:0<dot x x):d=0:=by
 let t:=exp (1:K)
 have ht:0<t:=hExp.1 _
 have hxt:0<dot (scale t x) (scale t x):=by rw[dot_scale_left,dot_scale];exact OrderedRing.mul_pos ht (OrderedRing.mul_pos ht hx)
 have h1:=phi_scale_neg log exp hLog hExp alpha f hf x hx t ht ha
 have h2:=phi_scale_neg log exp hLog hExp alpha g hg x hx t ht ha
 rw[hAffine _ hxt,hAffine _ hx,h1] at h2
 have he:exp (-alpha*log t)≠1:=by
   intro h
   have hh:=congrArg log h
   rw[hExp.2.2.1 (-alpha*log t),hLog.1] at hh
   have ht1:log t=1:=hExp.2.2.1 _
   rw[ht1] at hh
   grind
 have hD:(1-exp (-alpha*log t))*d=0:=by grind
 have hc:(1-exp (-alpha*log t))*(1-exp (-alpha*log t))⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h:=congrArg (fun v=>(1-exp (-alpha*log t))⁻¹*v) hD
 grind

-- Actual planar analytic interfaces (global gradient inverse, inverse-Hessian
-- rule and ASS uniqueness) are no longer conflated with elementary algebra.
theorem planar_legendre_from_classical_inverse (sup:SupExists (K:=K))(log exp:K→K)
 (hLog:LogData log)(hLogT:LogTaylor log)(hExp:ExpData log exp)(alpha beta:K)(ha:0<1+alpha)
 (Phi Phid:V (K:=K) 2→K)(hFund:FundamentalHom log exp alpha Phi)(hDual:FundamentalHom log exp beta Phid)
 (F:Matrix (K:=K) 2→K)(lam Lam:K)(hl:0<lam)
 (hHom:∀Y:Matrix (K:=K) 2,Symmetric Y→∀k:K,0≤k→F (matScale k Y)=k*F Y)
 (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
 (G I:V (K:=K) 2→V (K:=K) 2)(H HV:V (K:=K) 2→Matrix (K:=K) 2)
 (hTaylor:∀x,0<dot x x→DirectionalTaylor Phi x (G x) (H x))
 (hHessSym:∀x,0<dot x x→Symmetric (H x))
 (hPhiPDE:∀x,0<dot x x→F (H x)=0)
 (hI:GradientInverse G I)
 (hVCont:VecCont (legendreV Phi I) (fun v=>dot v v=1))
 (hVSecond:∀z,0<dot z z→HV z=rotatedInv2 (H (I (rot z))))
 -- Source uniqueness applies to the actual smooth Legendre function once
 -- the checked normalization and near/far bounds and dual PDE are supplied.
 (hASS:0<1+betaOf alpha→FundamentalHom log exp (betaOf alpha) (legendreV Phi I)→
    FundamentalBounds (legendreV Phi I)→
    (∀z,0<dot z z→dualOp F (HV z)=0)→
    ∃c d:K,0<c∧∀z,0<dot z z→Phid z=c*legendreV Phi I z+d):
 beta=betaOf alpha∧(1+alpha)*(1+beta)=1∧
 ∃c d:K,0<c∧(∀z,0<dot z z→Phid z=c*legendreV Phi I z+d)∧(alpha≠0→d=0):=by
 let γ:=betaOf alpha
 have hcan:(1+alpha)*(1+alpha)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hi:0<(1+alpha)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr ha
 have hγ:0<1+γ:=by unfold γ betaOf;rw[Field.div_eq_mul_inv];grind
 have hV:=legendre_fundamental_hom sup log exp hLog hLogT hExp alpha ha Phi hFund G I H hTaylor hI
 have hBounds:=fundamental_bounds_from_hom sup log exp hLog hExp γ (legendreV Phi I) hV hVCont
 have hPDE:∀z,0<dot z z→dualOp F (HV z)=0:=by
   intro z hz
   have hrot:0<dot (rot z) (rot z):=by rwa[rot_norm]
   let x:=I (rot z)
   have hx:0<dot x x:=(hI.1 _ hrot).1
   have hRad:=radial_positive_curvature sup log exp hLog hLogT hExp alpha ha Phi hFund x (G x) (H x) hx (hTaylor x hx)
   have hdet:=planar_solution_det_negative F lam Lam hl hHom hH1 (H x) (hHessSym x hx) (hPhiPDE x hx) x hRad.2.2
   rw[hVSecond z hz]
   exact dual_pde_from_rotated_inverse F hHom (H x) (hHessSym x hx) hdet (hPhiPDE x hx)
 obtain ⟨c,d,hc,hAffine⟩:=hASS hγ hV hBounds hPDE
 have hId:=planar_identity_from_inverse_affine sup log exp hLog hLogT hExp alpha beta ha Phi Phid hFund hDual G I H hTaylor hI c d hc hAffine
 refine ⟨hId.1,hId.2,c,d,hc,hAffine,?_⟩
 intro hα
 have hβ:γ≠0:=by unfold γ betaOf;rw[Field.div_eq_mul_inv];intro h;grind
 have hD:FundamentalHom log exp γ Phid:=by unfold γ;rw[←hId.1];exact hDual
 let x:V (K:=K) 2:=basis 0
 have hx:0<dot x x:=by unfold x;rw[dot_basis];unfold basis;rw[if_pos rfl];grind
 exact affine_nonlog_constant_zero log exp hLog hExp γ (by exact hβ) (legendreV Phi I) Phid hV hD c d hAffine x hx

end SmartPlanarLegendre
#print axioms SmartPlanarLegendre.exp_zero
#print axioms SmartPlanarLegendre.exp_neg_mul
#print axioms SmartPlanarLegendre.phi_scale_neg
#print axioms SmartPlanarLegendre.taylor_coeff_unique
#print axioms SmartPlanarLegendre.radial_euler_curvature

#print axioms SmartPlanarLegendre.small_positive_steps
#print axioms SmartPlanarLegendre.gradient_homogeneity

#print axioms SmartPlanarLegendre.radial_positive_curvature
#print axioms SmartPlanarLegendre.rot_scale
#print axioms SmartPlanarLegendre.rot_norm
#print axioms SmartPlanarLegendre.legendre_value
#print axioms SmartPlanarLegendre.inverse_gradient_scale
#print axioms SmartPlanarLegendre.legendre_fundamental_hom

#print axioms SmartPlanarLegendre.scaling_difference_ratio
#print axioms SmartPlanarLegendre.reference_scale_difference_nonzero
#print axioms SmartPlanarLegendre.affine_exponent_unique
#print axioms SmartPlanarLegendre.planar_identity_from_inverse_affine

#print axioms SmartPlanarLegendre.psd_trace_positive
#print axioms SmartPlanarLegendre.nonPSD_from_positive_solution
#print axioms SmartPlanarLegendre.bilin2
#print axioms SmartPlanarLegendre.det2_negative
#print axioms SmartPlanarLegendre.planar_solution_det_negative

#print axioms SmartPlanarLegendre.matMul2_apply
#print axioms SmartPlanarLegendre.rotated_inv2_exact
#print axioms SmartPlanarLegendre.dual_pde_from_rotated_inverse

#print axioms SmartPlanarLegendre.normalize_point
#print axioms SmartPlanarLegendre.normalized_sphere_bounds
#print axioms SmartPlanarLegendre.fundamental_bounds_from_hom

#print axioms SmartPlanarLegendre.affine_nonlog_constant_zero
#print axioms SmartPlanarLegendre.planar_legendre_from_classical_inverse
