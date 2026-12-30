import SmartLogJetCalculus
namespace SmartFundamentalLog
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartMatrixLimit SmartCILAssembly SmartRealCompactness SmartWedgeMinimum SmartCILError SmartCompactSequence SmartLogJetCalculus SmartLiftedTouch SmartSymmetricCommonTrace
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def ExpData (log exp:K→K):Prop:=
 (∀a,0<exp a)∧(∀a b,a≤b→exp a≤exp b)∧
 (∀a,log (exp a)=a)∧(∀a,0<a→exp (log a)=a)∧
 (∀a b,exp (a+b)=exp a*exp b)∧
 (∀a,ScalarTaylor exp a (exp a) (exp a))

noncomputable def psi (exp:K→K)(alpha a:K):K:=@ite K (alpha=0) (Classical.propDecidable _) (-a) (alpha⁻¹*exp (-alpha*a))
noncomputable def logarithmic {n:Nat}(log:K→K)(alpha:K)(phi:V (K:=K) n→K)(x:V (K:=K) n):K:=
 @ite K (alpha=0) (Classical.propDecidable _) (-phi x) (-alpha⁻¹*log (alpha*phi x))

-- Source ASS homogeneity written with t^alpha = exp(alpha log t).
def FundamentalHom {n:Nat}(log exp:K→K)(alpha:K)(phi:V (K:=K) n→K):Prop:=
 (∀x,0<dot x x→alpha≠0→0<alpha*phi x)∧
 (∀x,0<dot x x→∀t,0<t→alpha=0→phi (scale t x)=phi x-log t)∧
 (∀x,0<dot x x→∀t,0<t→alpha≠0→exp (alpha*log t)*phi (scale t x)=phi x)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem psi_zero (exp:K→K)(alpha a:K)(h:alpha=0):psi exp alpha a= -a:=by
 unfold psi
 rw[if_pos h]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem psi_nonzero (exp:K→K)(alpha a:K)(h:alpha≠0):psi exp alpha a=alpha⁻¹*exp (-alpha*a):=by
 unfold psi
 simp [h]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem log_zero {n:Nat}(log:K→K)(alpha:K)(phi:V (K:=K) n→K)(x:V (K:=K) n)(h:alpha=0):
 logarithmic log alpha phi x= -phi x:=by unfold logarithmic;simp [h]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem log_nonzero {n:Nat}(log:K→K)(alpha:K)(phi:V (K:=K) n→K)(x:V (K:=K) n)(h:alpha≠0):
 logarithmic log alpha phi x= -alpha⁻¹*log (alpha*phi x):=by unfold logarithmic;simp [h]

theorem psi_data (log exp:K→K)(hExp:ExpData log exp)(alpha:K):PsiData (psi exp alpha) alpha:=by
 by_cases h:alpha=0
 · constructor
   · intro a b hab;rw[psi_zero _ _ _ h,psi_zero _ _ _ h];grind
   · intro a
     refine ⟨1,by grind,?_⟩
     intro ds hD
     refine ⟨fun _=>0,conv_const 0,?_⟩
     intro k
     rw[psi_zero _ _ _ h,psi_zero _ _ _ h,h]
     grind
 · have hcan:alpha*alpha⁻¹=1:=Field.mul_inv_cancel h
   constructor
   · intro a b hab
     rw[psi_nonzero _ _ _ h,psi_nonzero _ _ _ h]
     by_cases ha:0<alpha
     · have hαi:=Field.IsOrdered.inv_pos_iff.mpr ha
       have h1:=OrderedRing.mul_le_mul_of_nonneg_left hab (Std.le_of_lt ha)
       have h2:=hExp.2.1 (-alpha*b) (-alpha*a) (by grind)
       exact OrderedRing.mul_le_mul_of_nonneg_left h2 (Std.le_of_lt hαi)
     · have hα:alpha<0:=by grind
       have hαi:alpha⁻¹<0:=Field.IsOrdered.inv_neg_iff.mpr hα
       have h1:=OrderedRing.mul_le_mul_of_nonneg_left hab (show 0≤ -alpha by grind)
       have h2:=hExp.2.1 (-alpha*a) (-alpha*b) h1
       have h3:=OrderedRing.mul_le_mul_of_nonneg_left h2 (show 0≤ -alpha⁻¹ by grind)
       grind
   · intro a
     let c:=exp (-alpha*a)
     have hc:0<c:=hExp.1 _
     refine ⟨c,hc,?_⟩
     intro ds hDS
     let es:Nat→K:=fun k=> -alpha*ds k
     have hES:Conv es 0:=by
       have h1:=conv_mul _ _ _ _ (conv_const (-alpha)) hDS
       have he:-alpha*(0:K)=0:=by grind
       rwa[he] at h1
     obtain ⟨r,hR,hT⟩:=hExp.2.2.2.2.2 (-alpha*a) es hES
     let rs:Nat→K:=fun k=>alpha*r k
     have hRS:Conv rs 0:=by
       have h1:=conv_mul _ _ _ _ (conv_const alpha) hR
       have he:alpha*(0:K)=0:=by grind
       rwa[he] at h1
     refine ⟨rs,hRS,?_⟩
     intro k
     rw[psi_nonzero _ _ _ h,psi_nonzero _ _ _ h]
     have he:-alpha*(a+ds k)= -alpha*a+es k:=by unfold es;grind
     rw[he,hT]
     unfold c es rs
     grind

theorem phi_log_rep {n:Nat}(log exp:K→K)(hExp:ExpData log exp)(alpha:K)(phi:V (K:=K) n→K)
 (hFund:FundamentalHom log exp alpha phi)(x:V (K:=K) n)(hx:0<dot x x):
 phi x=psi exp alpha (logarithmic log alpha phi x):=by
 by_cases h:alpha=0
 · rw[psi_zero _ _ _ h,log_zero _ _ _ _ h];grind
 · have hcan:alpha*alpha⁻¹=1:=Field.mul_inv_cancel h
   rw[psi_nonzero _ _ _ h,log_nonzero _ _ _ _ h]
   have he:-alpha*(-alpha⁻¹*log (alpha*phi x))=log (alpha*phi x):=by grind
   rw[he,hExp.2.2.2.1 _ (hFund.1 x hx h)]
   grind

theorem logarithmic_hom {n:Nat}(log exp:K→K)(hLog:LogData log)(hExp:ExpData log exp)(alpha:K)
 (phi:V (K:=K) n→K)(hFund:FundamentalHom log exp alpha phi):
 LogHom (logarithmic log alpha phi) log:=by
 intro x hx t ht
 by_cases h:alpha=0
 · rw[log_zero _ _ _ _ h,log_zero _ _ _ _ h,hFund.2.1 x hx t ht h];grind
 · have hcan:alpha*alpha⁻¹=1:=Field.mul_inv_cancel h
   have hxt:0<dot (scale t x) (scale t x):=by
     rw[dot_scale_left,dot_scale];exact OrderedRing.mul_pos ht (OrderedRing.mul_pos ht hx)
   have hf:=hFund.2.2 x hx t ht h
   have he:exp (alpha*log t)*(alpha*phi (scale t x))=alpha*phi x:=by grind
   have hl:=hLog.2.2.2.2 (exp (alpha*log t)) (alpha*phi (scale t x)) (hExp.1 _) (hFund.1 _ hxt h)
   rw[hExp.2.2.1,he] at hl
   rw[log_nonzero _ _ _ _ h,log_nonzero _ _ _ _ h]
   grind

theorem logarithmic_cont {n:Nat}(log exp:K→K)(hLog:LogData log)(alpha:K)(phi:V (K:=K) n→K)
 (hFund:FundamentalHom log exp alpha phi)(hPhi:VecCont phi (fun v=>dot v v=1)):
 VecCont (logarithmic log alpha phi) (fun v=>dot v v=1):=by
 intro vs a hV ha hConv
 have hp:=hPhi vs a hV ha hConv
 by_cases h:alpha=0
 · have he:(fun k=>logarithmic log alpha phi (vs k))=(fun k=> -phi (vs k)):=by funext k;exact log_zero _ _ _ _ h
   rw[he,log_zero _ _ _ _ h]
   exact conv_neg _ _ hp
 · have he:(fun k=>logarithmic log alpha phi (vs k))=(fun k=> -alpha⁻¹*log (alpha*phi (vs k))):=by funext k;exact log_nonzero _ _ _ _ h
   rw[he,log_nonzero _ _ _ _ h]
   have hc:=conv_mul _ _ _ _ (conv_const alpha) hp
   have hD:∀k,0<alpha*phi (vs k):=fun k=>hFund.1 _ (by rw[hV];grind) h
   have hA:0<alpha*phi a:=hFund.1 _ (by rw[ha];grind) h
   exact conv_mul _ _ _ _ (conv_const (-alpha⁻¹)) (hLog.2.2.2.1 _ _ hD hA hc)

local instance:NatCast K:=Semiring.natCast
theorem punctured_box {n:Nat}(x:V (K:=K) n)(hx:0<dot x x)(r:K)(hr:0<r):
 ∃d:K,0<d∧d≤r∧∀h:V (K:=K) n,(∀i,Bound d (h i))→0<dot (addV x h) (addV x h):=by
 have hEx:∃i,x i≠0:=by
   by_cases hh:∃i,x i≠0
   · exact hh
   · exfalso
     have h0:x=zeroV:=by
       funext i
       by_cases hz:x i=0
       · exact hz
       · exfalso;exact hh ⟨i,hz⟩
     rw[h0,zero_dot_left] at hx
     grind
 obtain ⟨i,hi⟩:=hEx
 let a:K:=@ite K (0<x i) (Classical.propDecidable _) (x i) (-x i)
 have ha:0<a:=by unfold a;split <;> grind
 obtain ⟨d,hd,hdr,hda⟩:=positive_small r a hr ha
 let e:=d*(2:K)⁻¹
 have hInv:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have he:0<e:=OrderedRing.mul_pos hd hInv
 have hcan:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h2:2*e=d:=by unfold e;grind
 refine ⟨e,he,by grind,?_⟩
 intro h hh
 by_cases hz:0<dot (addV x h) (addV x h)
 · exact hz
 · exfalso
   have hZ:=dot_self_zero (addV x h) (by grind)
   have hZi:=congrFun hZ i
   have hB:=hh i
   unfold addV zeroV at hZi
   unfold Bound at hB
   unfold a at hda
   split at hda <;> grind

theorem upper_operator_punctured_congr {n:Nat}(F:Matrix (K:=K) n→K)(f g:V (K:=K) n→K)
 (Smooth:(V (K:=K) n→K)→Prop)(hEq:∀x,0<dot x x→f x=g x)(hUpper:UpperOperator F f Smooth):
 UpperOperator F g Smooth:=by
 intro x p X φ hx hX hφ hTouch hTaylor
 apply hUpper x p X φ hx hX hφ _ hTaylor
 obtain ⟨h0,r,hr,hB⟩:=hTouch
 obtain ⟨d,hd,hdr,hP⟩:=punctured_box x hx r hr
 refine ⟨by rw[hEq x hx];exact h0,d,hd,?_⟩
 intro h hh
 rw[hEq _ (hP h hh)]
 apply hB h
 intro i
 have hi:=hh i
 unfold Bound at *
 grind

-- Actual ASS normalization data imply the logarithmic functions and scalar
-- compositions used by the preceding fully checked finite algebra chain.
theorem source_scaling_exponents {l:Nat}(sup:SupExists (K:=K))
 (Phi Phid:V (K:=K) (l+2)→K)(log exp:K→K)(hLog:LogData log)(hExp:ExpData log exp)
 (alpha beta:K)(hPhiH:FundamentalHom log exp alpha Phi)(hPhidH:FundamentalHom log exp beta Phid)
 (hPhi:VecCont Phi (fun v=>dot v v=1))(hPhid:VecCont Phid (fun v=>dot v v=1))
 (F:Matrix (K:=K) (l+2)→K)(lam Lam:K)(hl:0<lam)(hLe:lam≤Lam)
 (hHom:∀Y:Matrix (K:=K) (l+2),Symmetric Y→∀k:K,0≤k→F (matScale k Y)=k*F Y)
 (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
 (Smooth:(V (K:=K) (l+2)→K)→Prop)
 (hSmoothψ:∀φ,Smooth φ→Smooth (fun z=>psi exp alpha (φ z)))
 (hSmoothχ:∀φ,Smooth φ→Smooth (fun z=>psi exp beta (φ z)))
 (hVisc:UpperOperator F Phi Smooth)(hDualVisc:UpperOperator (dualOp F) Phid Smooth)
 (hCIL:let L:=logarithmic log alpha Phi;let M:=logarithmic log beta Phid;
    ∀x y:V (K:=K) (l+2),0<gramW x y→
    (∀u v,0<gramW u v→wedgeEnergy L M log x y≤wedgeEnergy L M log u v)→
    ∀eps:K,0<eps→∃X Y:Matrix (K:=K) (l+2),
    closedLowerJet L Smooth (dualP x y) X∧closedLowerJet M Smooth (dualQ x y) Y∧
    ∀(e:Fin l→V (K:=K) (l+2)),Orthonormal e→
    (∀i,dot (e i) x=0∧dot (e i) y=0)→
    (∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u))→
      ∀u v,Hess x y u v≤bilin X u u+bilin Y v v+
         eps*blockError (wedgeD x y e) (wedgeE x y e) (wedgeF x y e) (wedgeG x y e) u v):
 0<1+alpha-(l:K)*lam/Lam∧0<1+beta-(l:K)*lam/Lam∧
 1≤(1+alpha-(l:K)*lam/Lam)*(1+beta-(l:K)*lam/Lam):=by
 let L:=logarithmic log alpha Phi
 let M:=logarithmic log beta Phid
 have hL:=logarithmic_cont log exp hLog alpha Phi hPhiH hPhi
 have hM:=logarithmic_cont log exp hLog beta Phid hPhidH hPhid
 have hHL:=logarithmic_hom log exp hLog hExp alpha Phi hPhiH
 have hHM:=logarithmic_hom log exp hLog hExp beta Phid hPhidH
 have hV:=upper_operator_punctured_congr F Phi (fun z=>psi exp alpha (L z)) Smooth
   (phi_log_rep log exp hExp alpha Phi hPhiH) hVisc
 have hVD:=upper_operator_punctured_congr (dualOp F) Phid (fun z=>psi exp beta (M z)) Smooth
   (phi_log_rep log exp hExp beta Phid hPhidH) hDualVisc
 exact exponents_from_actual_viscosity_jets sup L M log hLog hL hM hHL hHM F lam Lam alpha beta hl hLe hHom hH1
   Smooth (psi exp alpha) (psi exp beta) (psi_data log exp hExp alpha) (psi_data log exp hExp beta)
   hSmoothψ hSmoothχ hV hVD hCIL

end SmartFundamentalLog
#print axioms SmartFundamentalLog.psi_zero
#print axioms SmartFundamentalLog.psi_nonzero
#print axioms SmartFundamentalLog.log_zero
#print axioms SmartFundamentalLog.log_nonzero
#print axioms SmartFundamentalLog.psi_data
#print axioms SmartFundamentalLog.phi_log_rep
#print axioms SmartFundamentalLog.logarithmic_hom
#print axioms SmartFundamentalLog.logarithmic_cont

#print axioms SmartFundamentalLog.punctured_box
#print axioms SmartFundamentalLog.upper_operator_punctured_congr
#print axioms SmartFundamentalLog.source_scaling_exponents
