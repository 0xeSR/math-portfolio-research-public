import SmartTraceCompensation
namespace SmartMatrixLimit
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartTraceCompensation
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def Conv (f:Nat→K)(a:K):Prop:=∀ε,0<ε→∃N:Nat,∀i,N≤i→Bound ε (f i-a)

theorem conv_const (a:K):Conv (fun _=>a) a:=by
 intro eps he;exact ⟨0,fun _ _=>by unfold Bound;grind⟩

theorem conv_add (f g:Nat→K)(a b:K)(hf:Conv f a)(hg:Conv g b):Conv (fun i=>f i+g i) (a+b):=by
 intro eps he
 let d:=eps*(2:K)⁻¹
 have hi:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hd:0<d:=OrderedRing.mul_pos he hi
 obtain ⟨N,hN⟩:=hf d hd
 obtain ⟨M,hM⟩:=hg d hd
 refine ⟨max N M,?_⟩
 intro i hi
 have h1:=hN i (by omega)
 have h2:=hM i (by omega)
 have hcan:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hd2:2*d=eps:=by unfold d;grind
 unfold Bound at *
 grind

theorem conv_neg (f:Nat→K)(a:K)(hf:Conv f a):Conv (fun i=> -f i) (-a):=by
 intro eps he;obtain ⟨N,hN⟩:=hf eps he
 exact ⟨N,fun i hi=>by have h:=hN i hi;unfold Bound at *;grind⟩

theorem conv_sub (f g:Nat→K)(a b:K)(hf:Conv f a)(hg:Conv g b):Conv (fun i=>f i-g i) (a-b):=by
 have h:=conv_add f (fun i=> -g i) a (-b) hf (conv_neg g b hg)
 change Conv (fun i=>f i-g i) (a-b)
 have he:(fun i=>f i-g i)=(fun i=>f i+ -g i):=by funext i;grind
 rw[he,show a-b=a+ -b by grind]
 exact h

theorem conv_mul (f g:Nat→K)(a b:K)(hf:Conv f a)(hg:Conv g b):Conv (fun i=>f i*g i) (a*b):=by
 obtain ⟨A,hA,ha⟩:=scalar_bound_exists a
 obtain ⟨B,hB,hb⟩:=scalar_bound_exists b
 intro eps he
 let d:=eps*(1+eps+A+B+1)⁻¹
 have hpos:0<1+eps+A+B+1:=by grind
 have hi:0<(1+eps+A+B+1)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hpos
 have hd:0<d:=OrderedRing.mul_pos he hi
 have hcan:(1+eps+A+B+1)*(1+eps+A+B+1)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hdeq:(1+eps+A+B+1)*d=eps:=by unfold d;grind
 have hd1:d≤1:=by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show eps≤1+eps+A+B+1 by grind) (show 0≤(1+eps+A+B+1)⁻¹ by grind)
   unfold d;grind
 obtain ⟨N,hN⟩:=hf d hd
 obtain ⟨M,hM⟩:=hg d hd
 refine ⟨max N M,?_⟩
 intro i hi
 have h1:=hN i (by omega)
 have h2:=hM i (by omega)
 have hgb:Bound (B+1) (g i):=by unfold Bound at *;grind
 have h3:=product_bound d (B+1) (f i-a) (g i) (by grind) (by grind) h1 hgb
 have h4:=product_bound A d a (g i-b) hA (by grind) ha h2
 have hbound:d*(B+1)+A*d≤eps:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right (show B+1+A≤1+eps+A+B+1 by grind) (show 0≤d by grind)
   grind
 unfold Bound at *
 grind

theorem conv_sum {n:Nat}(f:Fin n→Nat→K)(a:V (K:=K) n)(h:∀i,Conv (f i) (a i)):
 Conv (fun k=>sumV (fun i=>f i k)) (sumV a):=by
 induction n with
 |zero=>exact conv_const 0
 |succ n ih=>
   change Conv (fun k=>sumV (fun i:Fin n=>f i.castSucc k)+f (Fin.last n) k)
     (sumV (fun i:Fin n=>a i.castSucc)+a (Fin.last n))
   exact conv_add _ _ _ _ (ih _ _ (fun i=>h i.castSucc)) (h (Fin.last n))

theorem conv_bilin {n:Nat}(As:Nat→Matrix (K:=K) n)(A:Matrix (K:=K) n)(p q:V (K:=K) n)
 (h:∀i j,Conv (fun k=>As k i j) (A i j)):Conv (fun k=>bilin (As k) p q) (bilin A p q):=by
 have he:(fun k=>bilin (As k) p q)=(fun k=>sumV (fun i=>sumV (fun j=>p i*As k i j*q j))):=by funext k;rw[bilin_expansion]
 rw[he,bilin_expansion]
 exact conv_sum _ _ (fun i=>conv_sum _ _ (fun j=>conv_mul _ _ _ _ (conv_mul _ _ _ _ (conv_const _) (h i j)) (conv_const _)))

theorem conv_le (f g:Nat→K)(a b:K)(hf:Conv f a)(hg:Conv g b)(h:∀i,f i≤g i):a≤b:=by
 apply order_from_close
 intro eps he
 let d:=eps*(2:K)⁻¹
 have hd:0<d:=OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr (by grind))
 obtain ⟨N,hN⟩:=hf d hd
 obtain ⟨M,hM⟩:=hg d hd
 have h1:=hN (max N M) (by omega)
 have h2:=hM (max N M) (by omega)
 have h3:=h (max N M)
 have hc:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hd2:2*d=eps:=by unfold d;grind
 unfold Bound at *
 grind

def contraction {n l:Nat}(x y:V (K:=K) n)(e:Fin l→V (K:=K) n)(A B C:Matrix (K:=K) n):K:=
 let p:=dualP x y
 let q:=dualQ x y
 (-bilin A p p-bilin B q q-2*bilin C q p+
 dot p p*perpTrace A e+dot q q*perpTrace B e-
 2*dot x y*(gramW x y)⁻¹*perpTrace C e)

theorem covariance_contraction {n m l:Nat}(x y:V (K:=K) n)(hW:0<gramW x y)
 (e:Fin l→V (K:=K) n)(hE:Orthonormal e)
 (hSpan:∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u))
 (A B C:Matrix (K:=K) n)(w:V (K:=K) m)(U Vv:Fin m→V (K:=K) n)
 (hU:∀i j,mean w (fun ω=>U ω i*U ω j)=A i j)
 (hV:∀i j,mean w (fun ω=>Vv ω i*Vv ω j)=B i j)
 (hUV:∀i j,mean w (fun ω=>U ω i*Vv ω j)=C i j):
 mean w (fun ω=>Hess x y (U ω) (Vv ω))=contraction x y e A B C:=by
 let p:=dualP x y
 let q:=dualQ x y
 have h1:=mean_bilinear w U U A hU p p
 have h2:=mean_bilinear w Vv Vv B hV q q
 have h3:=mean_bilinear w U Vv C hUV q p
 have hP:dot p p=dot y y*(gramW x y)⁻¹:=(dual_norm_exact x y hW).1
 have hQ:dot q q=dot x x*(gramW x y)⁻¹:=(dual_norm_exact x y hW).2
 have hperp:∀u v, dot (perpPart x y u) (perpPart x y v)=
   sumV (fun i=>dot (e i) u*dot (e i) v):=by
   intro u v
   rw[hSpan u,hSpan v,synth_dot e hE]
   rfl
 have h4:mean w (fun ω=>dot (perpPart x y (U ω)) (perpPart x y (U ω)))=perpTrace A e:=by
   have he:(fun ω=>dot (perpPart x y (U ω)) (perpPart x y (U ω)))=
      (fun ω=>sumV (fun i=>dot (e i) (U ω)*dot (e i) (U ω))):=by funext ω;apply hperp
   rw[he,mean_sum]
   unfold perpTrace
   congr 1;funext i
   exact mean_bilinear w U U A hU (e i) (e i)
 have h5:mean w (fun ω=>dot (perpPart x y (Vv ω)) (perpPart x y (Vv ω)))=perpTrace B e:=by
   have he:(fun ω=>dot (perpPart x y (Vv ω)) (perpPart x y (Vv ω)))=
      (fun ω=>sumV (fun i=>dot (e i) (Vv ω)*dot (e i) (Vv ω))):=by funext ω;apply hperp
   rw[he,mean_sum]
   unfold perpTrace
   congr 1;funext i
   exact mean_bilinear w Vv Vv B hV (e i) (e i)
 have h6:mean w (fun ω=>dot (perpPart x y (U ω)) (perpPart x y (Vv ω)))=perpTrace C e:=by
   have he:(fun ω=>dot (perpPart x y (U ω)) (perpPart x y (Vv ω)))=
      (fun ω=>sumV (fun i=>dot (e i) (U ω)*dot (e i) (Vv ω))):=by funext ω;apply hperp
   rw[he,mean_sum]
   unfold perpTrace
   congr 1;funext i
   exact mean_bilinear w U Vv C hUV (e i) (e i)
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
   change -dot p (U ω)*dot p (U ω)-dot q (Vv ω)*dot q (Vv ω)-2*dot q (U ω)*dot p (Vv ω)+_ = _
   grind
 change mean w (fun ω=>Hess x y (U ω) (Vv ω))=_
 rw[hExpr]
 repeat rw[mean_add]
 repeat rw[mean_scale]
 rw[h1,h2,h3,h4,h5,h6]
 unfold contraction
 grind

theorem conv_perpTrace {n l:Nat}(As:Nat→Matrix (K:=K) n)(A:Matrix (K:=K) n)(e:Fin l→V (K:=K) n)
 (h:∀i j,Conv (fun k=>As k i j) (A i j)): Conv (fun k=>perpTrace (As k) e) (perpTrace A e):=by
 unfold perpTrace
 exact conv_sum _ _ (fun i=>conv_bilin As A (e i) (e i) h)

theorem conv_contraction {n l:Nat}(x y:V (K:=K) n)(e:Fin l→V (K:=K) n)
 (As Bs Cs:Nat→Matrix (K:=K) n)(A B C:Matrix (K:=K) n)
 (hA:∀i j,Conv (fun k=>As k i j) (A i j))
 (hB:∀i j,Conv (fun k=>Bs k i j) (B i j))
 (hC:∀i j,Conv (fun k=>Cs k i j) (C i j)):
 Conv (fun k=>contraction x y e (As k) (Bs k) (Cs k)) (contraction x y e A B C):=by
 let p:=dualP x y
 let q:=dualQ x y
 have h1:=conv_neg _ _ (conv_bilin As A p p hA)
 have h2:=conv_sub _ _ _ _ h1 (conv_bilin Bs B q q hB)
 have h3:=conv_sub _ _ _ _ h2 (conv_mul _ _ _ _ (conv_const 2) (conv_bilin Cs C q p hC))
 have h4:=conv_add _ _ _ _ h3 (conv_mul _ _ _ _ (conv_const (dot p p)) (conv_perpTrace As A e hA))
 have h5:=conv_add _ _ _ _ h4 (conv_mul _ _ _ _ (conv_const (dot q q)) (conv_perpTrace Bs B e hB))
 have h6:=conv_sub _ _ _ _ h5 (conv_mul _ _ _ _ (conv_const (2*dot x y*(gramW x y)⁻¹)) (conv_perpTrace Cs C e hC))
 exact h6

theorem conv_sqrt_positive (f:Nat→K)(a:K)(ha:0<a)(hf0:∀i,0≤f i)
 (h:Conv (fun i=>f i*f i) (a*a)):Conv f a:=by
 intro eps he
 have hd:0<eps*a:=OrderedRing.mul_pos he ha
 obtain ⟨N,hN⟩:=h (eps*a) hd
 refine ⟨N,?_⟩
 intro i hi
 have h1:=hN i hi
 have h2:=hf0 i
 unfold Bound at *
 constructor
 · by_cases hn:-eps≤f i-a
   · exact hn
   · exfalso
     have ht:eps<a-f i:=by grind
     have hp:=OrderedRing.mul_lt_mul_of_pos_right ht ha
     have hl:=OrderedRing.mul_nonneg (show 0≤a-f i by grind) h2
     grind
 · by_cases hn:f i-a≤eps
   · exact hn
   · exfalso
     have ht:eps<f i-a:=by grind
     have hp:=OrderedRing.mul_lt_mul_of_pos_right ht ha
     have hl:=OrderedRing.mul_nonneg (show 0≤f i-a by grind) h2
     grind

theorem conv_inv_positive (f:Nat→K)(a:K)(ha:0<a)(hf:Conv f a):
 Conv (fun i=>(f i)⁻¹) a⁻¹:=by
 intro eps he
 let C:=2*a⁻¹*a⁻¹
 have hai:0<a⁻¹:=Field.IsOrdered.inv_pos_iff.mpr ha
 have hC:0<C:=by unfold C;exact OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) hai) hai
 -- choose a small positive tolerance bounded by both a/2 and eps/C
 let b:=eps*a*(2+eps*a+C*a+eps*2)⁻¹
 have hden:0<2+eps*a+C*a+eps*2:=by
   have h1:=OrderedRing.mul_pos he ha
   have h2:=OrderedRing.mul_pos hC ha
   have h3:=OrderedRing.mul_pos he (show (0:K)<2 by grind)
   grind
 have hbi:0<(2+eps*a+C*a+eps*2)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hden
 have hb:0<b:=OrderedRing.mul_pos (OrderedRing.mul_pos he ha) hbi
 have hcan:(2+eps*a+C*a+eps*2)*(2+eps*a+C*a+eps*2)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hbeq:(2+eps*a+C*a+eps*2)*b=eps*a:=by unfold b;grind
 have hba:2*b≤a:=by
   have haeps:2*eps≤2+eps*a+C*a+eps*2:=by
     have h1:=OrderedRing.mul_nonneg (show 0≤eps by grind) (show 0≤a by grind)
     have h2:=OrderedRing.mul_nonneg (show 0≤C by grind) (show 0≤a by grind)
     grind
   have h3:=OrderedRing.mul_le_mul_of_nonneg_right haeps (show 0≤b by grind)
   by_cases hn:2*b≤a
   · exact hn
   · exfalso
     have h5:=OrderedRing.mul_lt_mul_of_pos_left (show a<2*b by grind) he
     grind
 have hbc:C*b≤eps:=by
   have hc: C*a≤2+eps*a+C*a+eps*2:=by
     have h1:=OrderedRing.mul_nonneg (show 0≤eps by grind) (show 0≤a by grind)
     have h2:=OrderedRing.mul_nonneg (show 0≤eps by grind) (show (0:K)≤2 by grind)
     grind
   have hh:=OrderedRing.mul_le_mul_of_nonneg_right hc (show 0≤b by grind)
   by_cases hn:C*b≤eps
   · exact hn
   · exfalso
     have h5:=OrderedRing.mul_lt_mul_of_pos_right (show eps<C*b by grind) ha
     grind
 obtain ⟨N,hN⟩:=hf b hb
 refine ⟨N,?_⟩
 intro i hi
 have hnear:=hN i hi
 have hfi:0<f i:=by unfold Bound at hnear;grind
 have hfiI:0<(f i)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hfi
 have haC:a*a⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hfC:f i*(f i)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h2f:a≤2*f i:=by unfold Bound at hnear;grind
 have hcomp:=OrderedRing.mul_le_mul_of_nonneg_right h2f (show 0≤(f i)⁻¹*a⁻¹ by exact OrderedRing.mul_nonneg (by grind) (by grind))
 have hcomp1:a*((f i)⁻¹*a⁻¹)=(f i)⁻¹:=by
   calc
     _=(a*a⁻¹)*(f i)⁻¹:=by grind
     _=_:=by rw[haC];grind
 have hcomp2:2*f i*((f i)⁻¹*a⁻¹)=2*a⁻¹:=by
   calc
     _=2*(f i*(f i)⁻¹)*a⁻¹:=by grind
     _=_:=by rw[hfC];grind
 have hfinv:(f i)⁻¹≤2*a⁻¹:=by rwa[hcomp1,hcomp2] at hcomp
 have hProd:=product_bound (2*a⁻¹) a⁻¹ (f i)⁻¹ a⁻¹ (by grind) (by grind)
      (by unfold Bound;grind) (by unfold Bound;grind)
 have hProd':Bound C ((f i)⁻¹*a⁻¹):=by exact hProd
 have hdiff:=product_bound b C (f i-a) ((f i)⁻¹*a⁻¹) (by grind) (by grind) hnear hProd'
 have herr:(f i-a)*((f i)⁻¹*a⁻¹)=a⁻¹-(f i)⁻¹:=by grind
 rw[herr] at hdiff
 unfold Bound at *
 grind

theorem conv_mv {n:Nat}(As:Nat→Matrix (K:=K) n)(A:Matrix (K:=K) n)(p:V (K:=K) n)
 (h:∀i j,Conv (fun k=>As k i j) (A i j))(i:Fin n):
 Conv (fun k=>mv (As k) p i) (mv A p i):=by
 unfold mv dot
 exact conv_sum _ _ (fun j=>conv_mul _ _ _ _ (h i j) (conv_const _))

theorem conv_crossMatrix {n:Nat}(As:Nat→Matrix (K:=K) n)(A:Matrix (K:=K) n)(p q:V (K:=K) n)
 (t r s:K)(rs ss:Nat→K)(hr:0<r)(hs:0<s)(hA:∀i j,Conv (fun k=>As k i j) (A i j))
 (hR:Conv rs r)(hS:Conv ss s)(i j:Fin n):
 Conv (fun k=>crossMatrix (As k) p q t (rs k) (ss k) i j) (crossMatrix A p q t r s i j):=by
 unfold crossMatrix
 have h1:=conv_inv_positive (fun k=>rs k*ss k) (r*s) (OrderedRing.mul_pos hr hs) (conv_mul _ _ _ _ hR hS)
 have h2:=conv_mul _ _ _ _ (conv_const (-t)) h1
 have h3:=conv_mul _ _ _ _ (conv_mv As A q hA i) (conv_mv As A p hA j)
 exact conv_mul _ _ _ _ h2 h3

theorem conv_matrix_elliptic {n:Nat}(As:Nat→Matrix (K:=K) n)(A:Matrix (K:=K) n)(lam Lam:K)
 (hA:∀i j,Conv (fun k=>As k i j) (A i j))(hE:∀k,Elliptic lam Lam (As k)):
 Elliptic lam Lam A:=by
 constructor
 · intro i j
   have hs:∀k,As k i j≤As k j i:=by intro k;rw[(hE k).1 i j];exact Std.le_refl _
   have ht:∀k,As k j i≤As k i j:=by intro k;rw[(hE k).1 j i];exact Std.le_refl _
   have h1:=conv_le _ _ _ _ (hA i j) (hA j i) hs
   have h2:=conv_le _ _ _ _ (hA j i) (hA i j) ht
   grind
 · intro u
   constructor
   · exact conv_le _ _ _ _ (conv_const (lam*dot u u)) (conv_bilin As A u u hA) (fun k=>(hE k).2 u |>.1)
   · exact conv_le _ _ _ _ (conv_bilin As A u u hA) (conv_const (Lam*dot u u)) (fun k=>(hE k).2 u |>.2)

-- Exact sequential contraction from the finite theorem-on-sums block interface.
-- The convergent elliptic subsequence is a real compactness input; all
-- subsequent covariance movement, roots, inverse, trace, and limit order are proved.
theorem limiting_viscosity_pair {n l:Nat}(x y:V (K:=K) n)(hW:0<gramW x y)
 (e:Fin l→V (K:=K) n)(hE:Orthonormal e)
 (hSpan:∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u))
 (As:Nat→Matrix (K:=K) n)(A:Matrix (K:=K) n)
 (hA:∀i j,Conv (fun k=>As k i j) (A i j))
 (t alpha beta r s:K)(hr:0<r)(hs:0<s)
 (rseq sseq eps:Nat→K)(hR0:∀k,0≤rseq k)(hS0:∀k,0≤sseq k)
 (hr2:r*r=bilin A (dualP x y) (dualP x y))(hs2:s*s=bilin A (dualQ x y) (dualQ x y))
 (hR2:∀k,rseq k*rseq k=bilin (As k) (dualP x y) (dualP x y))
 (hS2:∀k,sseq k*sseq k=bilin (As k) (dualQ x y) (dualQ x y))
 (hEps:Conv eps 0)(hEps0:∀k,0≤eps k)(Rmax:K)
 (hApprox:∀k,∃m:Nat,∃w:V (K:=K) m,∃U Vv:Fin m→V (K:=K) n,
    ∃X Y:Matrix (K:=K) n,∃R:V (K:=K) m,
    (∀ω,0≤w ω)∧
    (∀ω,Hess x y (U ω) (Vv ω)≤bilin X (U ω) (U ω)+bilin Y (Vv ω) (Vv ω)+eps k*R ω)∧
    (∀i j,mean w (fun ω=>U ω i*U ω j)=As k i j)∧
    (∀i j,mean w (fun ω=>Vv ω i*Vv ω j)=t*t*As k i j)∧
    (∀i j,mean w (fun ω=>U ω i*Vv ω j)=crossMatrix (As k) (dualP x y) (dualQ x y) t (rseq k) (sseq k) i j)∧
    tracePair X (As k)≤alpha*bilin (As k) (dualP x y) (dualP x y)∧
    tracePair Y (As k)≤beta*bilin (As k) (dualQ x y) (dualQ x y)∧mean w R≤Rmax):
 contraction x y e A (fun i j=>t*t*A i j) (crossMatrix A (dualP x y) (dualQ x y) t r s)
 ≤alpha*(r*r)+t*t*beta*(s*s):=by
 let p:=dualP x y
 let q:=dualQ x y
 let Bs:Nat→Matrix (K:=K) n:=fun k i j=>t*t*As k i j
 let Cs:Nat→Matrix (K:=K) n:=fun k=>crossMatrix (As k) p q t (rseq k) (sseq k)
 have hRconv:Conv (fun k=>rseq k*rseq k) (r*r):=by
   have he:(fun k=>rseq k*rseq k)=(fun k=>bilin (As k) p p):=by funext k;exact hR2 k
   rw[he,hr2];exact conv_bilin As A p p hA
 have hSconv:Conv (fun k=>sseq k*sseq k) (s*s):=by
   have he:(fun k=>sseq k*sseq k)=(fun k=>bilin (As k) q q):=by funext k;exact hS2 k
   rw[he,hs2];exact conv_bilin As A q q hA
 have hRc:=conv_sqrt_positive rseq r hr hR0 hRconv
 have hSc:=conv_sqrt_positive sseq s hs hS0 hSconv
 have hB:∀i j,Conv (fun k=>Bs k i j) (t*t*A i j):=fun i j=>conv_mul _ _ _ _ (conv_const (t*t)) (hA i j)
 have hC:∀i j,Conv (fun k=>Cs k i j) (crossMatrix A p q t r s i j):=fun i j=>conv_crossMatrix As A p q t r s rseq sseq hr hs hA hRc hSc i j
 have hL:=conv_contraction x y e As Bs Cs A (fun i j=>t*t*A i j) (crossMatrix A p q t r s) hA hB hC
 have hD1:=conv_mul _ _ _ _ (conv_const alpha) (conv_bilin As A p p hA)
 have hD2:=conv_mul _ _ _ _ (conv_const (t*t*beta)) (conv_bilin As A q q hA)
 have hD3:=conv_mul _ _ _ _ hEps (conv_const Rmax)
 have hD:=conv_add _ _ _ _ (conv_add _ _ _ _ hD1 hD2) hD3
 have hineq:∀k,contraction x y e (As k) (Bs k) (Cs k)≤
    alpha*bilin (As k) p p+t*t*beta*bilin (As k) q q+eps k*Rmax:=by
   intro k
   obtain ⟨m,w,U,Vv,X,Y,R,hw,hIshii,hU,hV,hUV,hX,hY,hR⟩:=hApprox k
   have h:=viscosity_pair_trace x y p q (As k) X Y w hw U Vv t alpha beta (eps k) Rmax (hEps0 k) R hIshii hU hV hX hY hR
   have hc:=covariance_contraction x y hW e hE hSpan (As k) (Bs k) (Cs k) w U Vv hU hV hUV
   rwa[hc] at h
 have h:=conv_le _ _ _ _ hL hD hineq
 rw[←hr2,←hs2] at h
 exact Std.le_trans h (by grind)


end SmartMatrixLimit
#print axioms SmartMatrixLimit.conv_const
#print axioms SmartMatrixLimit.conv_add
#print axioms SmartMatrixLimit.conv_neg
#print axioms SmartMatrixLimit.conv_sub
#print axioms SmartMatrixLimit.conv_mul
#print axioms SmartMatrixLimit.conv_sum
#print axioms SmartMatrixLimit.conv_bilin
#print axioms SmartMatrixLimit.conv_le

#print axioms SmartMatrixLimit.covariance_contraction
#print axioms SmartMatrixLimit.conv_perpTrace
#print axioms SmartMatrixLimit.conv_contraction

#print axioms SmartMatrixLimit.conv_sqrt_positive
#print axioms SmartMatrixLimit.conv_inv_positive

#print axioms SmartMatrixLimit.conv_mv
#print axioms SmartMatrixLimit.conv_crossMatrix
#print axioms SmartMatrixLimit.conv_matrix_elliptic
#print axioms SmartMatrixLimit.limiting_viscosity_pair
