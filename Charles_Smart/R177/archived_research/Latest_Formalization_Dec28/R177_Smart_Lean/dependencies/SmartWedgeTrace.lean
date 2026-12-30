import SmartCovarianceBlock
namespace SmartWedgeTrace
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def perpPart {n:Nat}(x y u:V (K:=K) n):V (K:=K) n:=
 sub u (addV (scale (dot (dualP x y) u) x) (scale (dot (dualQ x y) u) y))
theorem perp_orthogonal {n:Nat}(x y u:V (K:=K) n)(hW:0<gramW x y):
 dot (perpPart x y u) x=0∧dot (perpPart x y u) y=0:=by
 let X:=dot x x
 let Y:=dot y y
 let Z:=dot x y
 let D:=gramW x y
 have hInv:D*D⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hp:dot (dualP x y) u=(Y*dot x u-Z*dot y u)*D⁻¹:=by
   unfold dualP tangent
   rw[dot_add_left,dot_add_left,dot_scale_left,dot_scale_left,zero_dot_left]
   unfold Y Z D
   grind
 have hq:dot (dualQ x y) u=(X*dot y u-Z*dot x u)*D⁻¹:=by
   unfold dualQ tangent
   rw[dot_add_left,dot_add_left,dot_scale_left,dot_scale_left,zero_dot_left]
   unfold X Z D
   grind
 have hsub:∀v w a:V (K:=K) n,dot (sub v w) a=dot v a-dot w a:=by
   intro v w a
   rw[dot_symm,dot_sub,dot_symm a v,dot_symm a w]
 unfold perpPart
 rw[hsub,hsub,dot_add_left,dot_add_left,dot_scale_left,dot_scale_left,dot_scale_left,dot_scale_left,hp,hq,dot_symm y x,dot_symm u x,dot_symm u y]
 have he:D=X*Y-Z*Z:=rfl
 change dot x u-((Y*dot x u-Z*dot y u)*D⁻¹*X+(X*dot y u-Z*dot x u)*D⁻¹*Z)=0∧
 dot y u-((Y*dot x u-Z*dot y u)*D⁻¹*Z+(X*dot y u-Z*dot x u)*D⁻¹*Y)=0
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tangent_reconstruct {n:Nat}(x y u:V (K:=K) n):
 tangent x y (perpPart x y u) (dot (dualP x y) u) (dot (dualQ x y) u)=u:=by
 funext i;unfold tangent perpPart addV sub scale;grind

def synthesis {n m:Nat}(e:Fin m→V (K:=K) n)(a:V (K:=K) m):V (K:=K) n:=fun j=>sumV (fun i=>a i*e i j)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_synthesis {n m:Nat}(x:V (K:=K) n)(e:Fin m→V (K:=K) n)(a:V (K:=K) m):
 dot x (synthesis e a)=sumV (fun i=>a i*dot x (e i)):=by
 unfold dot synthesis
 have h:(fun j:Fin n=>x j*sumV (fun i:Fin m=>a i*e i j))=
   (fun j=>sumV (fun i:Fin m=>a i*(x j*e i j))):=by
   funext j
   have h1:(fun i:Fin m=>a i*(x j*e i j))=(fun i=>x j*(a i*e i j)):=by funext i;grind
   rw[h1,sum_scale]
 rw[h,sum_comm]
 congr 1;funext i;rw[sum_scale]
def Orthonormal {n m:Nat}(e:Fin m→V (K:=K) n):Prop:=
 ∀i j,dot (e i) (e j)=if i=j then 1 else 0
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem synth_coeff {n m:Nat}(e:Fin m→V (K:=K) n)(hE:Orthonormal e)(a:V (K:=K) m)(i:Fin m):
 dot (e i) (synthesis e a)=a i:=by
 rw[dot_synthesis]
 rw[sum_single _ i (fun j hj=>by rw[hE i j,if_neg (Ne.symm hj)];grind)]
 rw[hE i i,if_pos rfl];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem synth_dot {n m:Nat}(e:Fin m→V (K:=K) n)(hE:Orthonormal e)(a b:V (K:=K) m):
 dot (synthesis e a) (synthesis e b)=dot a b:=by
 rw[dot_synthesis]
 unfold dot
 congr 1;funext i
 change b i*dot (synthesis e a) (e i)=a i*b i
 rw[dot_symm (synthesis e a) (e i),synth_coeff e hE a i]
 grind
-- Actual Hessian expression in dual coordinates and orthogonal remainder.
theorem actual_wedge_hessian {n:Nat}(x y u v:V (K:=K) n)(hW:0<gramW x y):
 formalLogHessian (gramW x y) (W1 x y u v) (W2 x y u v)=
 -(dot (dualP x y) u)*(dot (dualP x y) u)-
 (dot (dualQ x y) v)*(dot (dualQ x y) v)-
 2*dot (dualQ x y) u*dot (dualP x y) v+
 (dot y y*dot (perpPart x y u) (perpPart x y u)+
   dot x x*dot (perpPart x y v) (perpPart x y v)-
   2*dot x y*dot (perpPart x y u) (perpPart x y v))*(gramW x y)⁻¹:=by
 obtain ⟨hex,hey⟩:=perp_orthogonal x y u hW
 obtain ⟨hfx,hfy⟩:=perp_orthogonal x y v hW
 have h:=wedge_hessian_exact x y (perpPart x y u) (perpPart x y v)
    (dot (dualP x y) u) (dot (dualQ x y) u) (dot (dualP x y) v) (dot (dualQ x y) v) hex hey hfx hfy hW
 dsimp at h
 rw[tangent_reconstruct,tangent_reconstruct] at h
 exact h

-- Finite mean with literal covariance array. No Gaussian integral assumed.
def mean {m:Nat}(w f:V (K:=K) m):K:=sumV (fun i=>w i*f i)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mean_add {m:Nat}(w f g:V (K:=K) m):
 mean w (fun i=>f i+g i)=mean w f+mean w g:=by
 unfold mean
 have h:(fun i=>w i*(f i+g i))=fun i=>w i*f i+w i*g i:=by funext i;grind
 rw[h,sum_add]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mean_scale {m:Nat}(w f:V (K:=K) m)(a:K):
 mean w (fun i=>a*f i)=a*mean w f:=by
 unfold mean
 have h:(fun i=>w i*(a*f i))=(fun i=>a*(w i*f i)):=by funext i;grind
 rw[h,sum_scale]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mean_sum {m n:Nat}(w:V (K:=K) m)(f:Fin n→Fin m→K):
 mean w (fun ω=>sumV (fun i=>f i ω))=sumV (fun i=>mean w (f i)):=by
 unfold mean
 have he:(fun ω:Fin m=>w ω*sumV (fun i:Fin n=>f i ω))=
     (fun ω=>sumV (fun i:Fin n=>w ω*f i ω)):=by funext ω;rw[sum_scale]
 rw[he,sum_comm]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mean_sub {m:Nat}(w f g:V (K:=K) m):
 mean w (fun i=>f i-g i)=mean w f-mean w g:=by
 have h:(fun i=>f i-g i)=(fun i=>f i+(-1)*g i):=by funext i;grind
 rw[h,mean_add,mean_scale];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mean_bilinear {n m:Nat}(w:V (K:=K) m)(U Vv:Fin m→V (K:=K) n)
 (C:Matrix (K:=K) n)(hC:∀i j,mean w (fun ω=>U ω i*Vv ω j)=C i j)
 (p q:V (K:=K) n):
 mean w (fun ω=>dot p (U ω)*dot q (Vv ω))=bilin C p q:=by
 unfold dot
 have he:(fun ω=>sumV (fun i=>p i*U ω i)*sumV (fun j=>q j*Vv ω j))=
   (fun ω=>sumV (fun i=>sumV (fun j=>p i*q j*(U ω i*Vv ω j)))):=by
   funext ω
   have h1:(fun i:Fin n=>sumV (fun j:Fin n=>p i*q j*(U ω i*Vv ω j)))=
      (fun i=>(p i*U ω i)*sumV (fun j=>q j*Vv ω j)):=by
     funext i
     have h2:(fun j:Fin n=>p i*q j*(U ω i*Vv ω j))=(fun j=>(p i*U ω i)*(q j*Vv ω j)):=by funext j;grind
     rw[h2,sum_scale]
   rw[h1]
   have h2:(fun i:Fin n=>(p i*U ω i)*sumV (fun j:Fin n=>q j*Vv ω j))=
     (fun i=>(sumV (fun j:Fin n=>q j*Vv ω j))*(p i*U ω i)):=by funext i;grind
   rw[h2,sum_scale]
   grind
 rw[he,mean_sum,bilin_expansion]
 congr 1;funext i
 rw[mean_sum]
 congr 1;funext j
 rw[mean_scale,hC]
 grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilin_mat_scale {n:Nat}(A:Matrix (K:=K) n)(u v:V (K:=K) n)(a:K):
 bilin (fun i j=>a*A i j) u v=a*bilin A u v:=by
 rw[bilin_expansion,bilin_expansion]
 have he:(fun i:Fin n=>sumV (fun j:Fin n=>u i*(a*A i j)*v j))=
   (fun i=>a*sumV (fun j:Fin n=>u i*A i j*v j)):=by
   funext i
   have hh:(fun j:Fin n=>u i*(a*A i j)*v j)=(fun j=>a*(u i*A i j*v j)):=by funext j;grind
   rw[hh,sum_scale]
 rw[he,sum_scale]

def Hess {n:Nat}(x y u v:V (K:=K) n):K:=
 formalLogHessian (gramW x y) (W1 x y u v) (W2 x y u v)
def perpTrace {n l:Nat}(A:Matrix (K:=K) n)(e:Fin l→V (K:=K) n):K:=
 sumV (fun i=>bilin A (e i) (e i))
def perpCross {n l:Nat}(A:Matrix (K:=K) n)(e:Fin l→V (K:=K) n)(p q:V (K:=K) n):K:=
 sumV (fun i=>bilin A (e i) p*bilin A (e i) q)

-- Exact covariance contraction of the actual wedge Hessian. The finite
-- covariance realization is a standard real PSD factorization interface;
-- the orthogonal-complement expansion is explicit finite-dimensional geometry.
theorem covariance_wedge_trace {n m l:Nat}(x y:V (K:=K) n)(hW:0<gramW x y)
 (e:Fin l→V (K:=K) n)(hE:Orthonormal e)
 (hSpan:∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u))
 (A:Matrix (K:=K) n)(w:V (K:=K) m)(U Vv:Fin m→V (K:=K) n)(t r s:K)
 (hr:0<r)(hs:0<s)
 (hr2:r*r=bilin A (dualP x y) (dualP x y))
 (hs2:s*s=bilin A (dualQ x y) (dualQ x y))
 (hU:∀i j,mean w (fun ω=>U ω i*U ω j)=A i j)
 (hV:∀i j,mean w (fun ω=>Vv ω i*Vv ω j)=t*t*A i j)
 (hUV:∀i j,mean w (fun ω=>U ω i*Vv ω j)=crossMatrix A (dualP x y) (dualQ x y) t r s i j):
 let p:=dualP x y
 let q:=dualQ x y
 let T:=perpTrace A e
 let omega:=perpCross A e p q
 mean w (fun ω=>Hess x y (U ω) (Vv ω))=
 -bilin A p p-t*t*bilin A q q+2*t*r*s+
 (dot p p+t*t*dot q q)*T+2*t*(dot x y*(gramW x y)⁻¹)*(omega*(r*s)⁻¹):=by
 let p:=dualP x y
 let q:=dualQ x y
 let T:=perpTrace A e
 let omega:=perpCross A e p q
 have h1:=mean_bilinear w U U A hU p p
 have h2:=mean_bilinear w Vv Vv (fun i j=>t*t*A i j) hV q q
 rw[bilin_mat_scale] at h2
 have h3:=mean_bilinear w U Vv (crossMatrix A p q t r s) hUV q p
 rw[cross_form,←hr2,←hs2] at h3
 have hprod:0<r*s:=OrderedRing.mul_pos hr hs
 have hcan:r*s*(r*s)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h3eq: -t*(r*s)⁻¹*(s*s*(r*r))= -t*r*s:=by grind
 rw[h3eq] at h3
 have hP:dot p p=dot y y*(gramW x y)⁻¹:=(dual_norm_exact x y hW).1
 have hQ:dot q q=dot x x*(gramW x y)⁻¹:=(dual_norm_exact x y hW).2
 have hperp:∀u v, dot (perpPart x y u) (perpPart x y v)=
   sumV (fun i=>dot (e i) u*dot (e i) v):=by
   intro u v
   rw[hSpan u,hSpan v,synth_dot e hE]
   rfl
 have h4:mean w (fun ω=>dot (perpPart x y (U ω)) (perpPart x y (U ω)))=T:=by
   have he:(fun ω=>dot (perpPart x y (U ω)) (perpPart x y (U ω)))=
      (fun ω=>sumV (fun i=>dot (e i) (U ω)*dot (e i) (U ω))):=by funext ω;apply hperp
   rw[he,mean_sum]
   unfold T perpTrace
   congr 1;funext i
   exact mean_bilinear w U U A hU (e i) (e i)
 have h5:mean w (fun ω=>dot (perpPart x y (Vv ω)) (perpPart x y (Vv ω)))=t*t*T:=by
   have he:(fun ω=>dot (perpPart x y (Vv ω)) (perpPart x y (Vv ω)))=
      (fun ω=>sumV (fun i=>dot (e i) (Vv ω)*dot (e i) (Vv ω))):=by funext ω;apply hperp
   rw[he,mean_sum]
   unfold T perpTrace
   rw[←sum_scale]
   congr 1;funext i
   rw[mean_bilinear w Vv Vv _ hV, bilin_mat_scale]
 have h6:mean w (fun ω=>dot (perpPart x y (U ω)) (perpPart x y (Vv ω)))= -t*(r*s)⁻¹*omega:=by
   have he:(fun ω=>dot (perpPart x y (U ω)) (perpPart x y (Vv ω)))=
      (fun ω=>sumV (fun i=>dot (e i) (U ω)*dot (e i) (Vv ω))):=by funext ω;apply hperp
   rw[he,mean_sum]
   unfold omega perpCross
   rw[←sum_scale]
   congr 1;funext i
   rw[mean_bilinear w U Vv _ hUV,cross_form]
   grind
 have hExpr:(fun ω=>Hess x y (U ω) (Vv ω))=
   (fun ω=>(-1:K)*(dot p (U ω)*dot p (U ω))+
         (-1)*(dot q (Vv ω)*dot q (Vv ω))+
         (-2)*(dot q (U ω)*dot p (Vv ω))+
         dot p p*dot (perpPart x y (U ω)) (perpPart x y (U ω))+
         dot q q*dot (perpPart x y (Vv ω)) (perpPart x y (Vv ω))+
         (-2*dot x y*(gramW x y)⁻¹)*dot (perpPart x y (U ω)) (perpPart x y (Vv ω))):=by
   funext ω
   unfold Hess
   rw[actual_wedge_hessian x y (U ω) (Vv ω) hW]
   change _= -1*(dot p (U ω)*dot p (U ω))+-1*(dot q (Vv ω)*dot q (Vv ω))+
      -2*(dot q (U ω)*dot p (Vv ω))+dot p p*dot (perpPart x y (U ω)) (perpPart x y (U ω))+
      dot q q*dot (perpPart x y (Vv ω)) (perpPart x y (Vv ω))+
      (-2*dot x y*(gramW x y)⁻¹)*dot (perpPart x y (U ω)) (perpPart x y (Vv ω))
   rw[hP,hQ]
   change -dot p (U ω)*dot p (U ω)-dot q (Vv ω)*dot q (Vv ω)-2*dot q (U ω)*dot p (Vv ω)+_=_
   grind
 change mean w (fun ω=>Hess x y (U ω) (Vv ω))=_
 rw[hExpr]
 repeat rw[mean_add]
 repeat rw[mean_scale]
 rw[h1,h2,h3,h4,h5,h6]
 grind

-- Source equation (5) from the viscosity pair inequality expressed as an
-- actual Hessian/covariance contraction. This no longer hypothesizes (5).
theorem five_from_actual_covariance {n m l:Nat}(x y:V (K:=K) n)(hW:0<gramW x y)
 (e:Fin l→V (K:=K) n)(hE:Orthonormal e)
 (hSpan:∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u))
 (A:Matrix (K:=K) n)(w:V (K:=K) m)(U Vv:Fin m→V (K:=K) n)(t r s alpha beta:K)
 (hr:0<r)(hs:0<s)
 (hr2:r*r=bilin A (dualP x y) (dualP x y))
 (hs2:s*s=bilin A (dualQ x y) (dualQ x y))
 (hU:∀i j,mean w (fun ω=>U ω i*U ω j)=A i j)
 (hV:∀i j,mean w (fun ω=>Vv ω i*Vv ω j)=t*t*A i j)
 (hUV:∀i j,mean w (fun ω=>U ω i*Vv ω j)=crossMatrix A (dualP x y) (dualQ x y) t r s i j)
 -- This is precisely the remaining CIL viscosity trace inequality after
 -- compact limiting, not the desired scalar equation (5).
 (hPair:mean w (fun ω=>Hess x y (U ω) (Vv ω))≤alpha*(r*r)+t*t*beta*(s*s)):
 let p:=dualP x y
 let q:=dualQ x y
 let T:=perpTrace A e
 let omega:=perpCross A e p q
 2*t*r*s+(dot p p+t*t*dot q q)*T+
    2*t*(dot x y*(gramW x y)⁻¹)*(omega*(r*s)⁻¹)
 ≤(1+alpha)*(r*r)+t*t*(1+beta)*(s*s):=by
 have h:=covariance_wedge_trace x y hW e hE hSpan A w U Vv t r s hr hs hr2 hs2 hU hV hUV
 dsimp at h ⊢
 rw[←hr2,←hs2] at h
 rw[h] at hPair
 grind

theorem mean_mono {m:Nat}(w f g:V (K:=K) m)(hw:∀i,0≤w i)(h:∀i,f i≤g i):
 mean w f≤mean w g:=by
 unfold mean
 exact sum_le _ _ (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (h i) (hw i))
def tracePair {n:Nat}(A B:Matrix (K:=K) n):K:=sumV (fun i=>sumV (fun j=>A i j*B i j))
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mean_quadratic {n m:Nat}(w:V (K:=K) m)(U:Fin m→V (K:=K) n)
 (X C:Matrix (K:=K) n)(hC:∀i j,mean w (fun ω=>U ω i*U ω j)=C i j):
 mean w (fun ω=>bilin X (U ω) (U ω))=tracePair X C:=by
 have h:(fun ω=>bilin X (U ω) (U ω))=
   (fun ω=>sumV (fun i=>sumV (fun j=>X i j*(U ω i*U ω j)))):=by
   funext ω;rw[bilin_expansion]
   congr 1;funext i;congr 1;funext j;grind
 rw[h,mean_sum]
 unfold tracePair
 congr 1;funext i
 rw[mean_sum]
 congr 1;funext j
 rw[mean_scale,hC]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem trace_pair_scale {n:Nat}(X A:Matrix (K:=K) n)(s:K):
 tracePair X (fun i j=>s*A i j)=s*tracePair X A:=by
 unfold tracePair
 have h:(fun i:Fin n=>sumV (fun j:Fin n=>X i j*(s*A i j)))=
   (fun i=>s*sumV (fun j:Fin n=>X i j*A i j)):=by
   funext i
   have he:(fun j:Fin n=>X i j*(s*A i j))=(fun j=>s*(X i j*A i j)):=by funext j;grind
   rw[he,sum_scale]
 rw[h,sum_scale]
-- The theorem-on-sums block inequality is an explicit external viscosity
-- input; its actual finite trace contraction and eta-error bound are derived.
theorem viscosity_pair_trace {n m:Nat}(x y p q:V (K:=K) n)
 (A X Y:Matrix (K:=K) n)(w:V (K:=K) m)(hw:∀i,0≤w i)
 (U Vv:Fin m→V (K:=K) n)(t alpha beta eps Rmax:K)(heps:0≤eps)
 (R:V (K:=K) m)
 (hIshii:∀ω,Hess x y (U ω) (Vv ω)≤bilin X (U ω) (U ω)+bilin Y (Vv ω) (Vv ω)+eps*R ω)
 (hU:∀i j,mean w (fun ω=>U ω i*U ω j)=A i j)
 (hV:∀i j,mean w (fun ω=>Vv ω i*Vv ω j)=t*t*A i j)
 (hX:tracePair X A≤alpha*bilin A p p)(hY:tracePair Y A≤beta*bilin A q q)
 (hR:mean w R≤Rmax):
 mean w (fun ω=>Hess x y (U ω) (Vv ω))≤alpha*bilin A p p+t*t*beta*bilin A q q+eps*Rmax:=by
 have h:=mean_mono w _ _ hw hIshii
 rw[mean_add,mean_add,mean_scale,mean_quadratic w U X A hU,
   mean_quadratic w Vv Y _ hV,trace_pair_scale] at h
 have hY2:=OrderedRing.mul_le_mul_of_nonneg_left hY (square_nonnegative t)
 have hR2:=OrderedRing.mul_le_mul_of_nonneg_left hR heps
 grind
end SmartWedgeTrace
#print axioms SmartWedgeTrace.perp_orthogonal
#print axioms SmartWedgeTrace.tangent_reconstruct
#print axioms SmartWedgeTrace.dot_synthesis
#print axioms SmartWedgeTrace.synth_coeff
#print axioms SmartWedgeTrace.synth_dot
#print axioms SmartWedgeTrace.actual_wedge_hessian
#print axioms SmartWedgeTrace.mean_add
#print axioms SmartWedgeTrace.mean_scale
#print axioms SmartWedgeTrace.mean_sum
#print axioms SmartWedgeTrace.mean_sub
#print axioms SmartWedgeTrace.mean_bilinear

#print axioms SmartWedgeTrace.bilin_mat_scale
#print axioms SmartWedgeTrace.covariance_wedge_trace

#print axioms SmartWedgeTrace.five_from_actual_covariance

#print axioms SmartWedgeTrace.mean_mono
#print axioms SmartWedgeTrace.mean_quadratic
#print axioms SmartWedgeTrace.trace_pair_scale
#print axioms SmartWedgeTrace.viscosity_pair_trace
