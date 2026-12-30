import SmartWedgeMinimum
namespace SmartLogJetCalculus
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartMatrixLimit SmartCILAssembly SmartRealCompactness SmartWedgeMinimum SmartCILError SmartCompactSequence SmartSymmetricCommonTrace SmartSpectralSelector
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

-- Exact scalar Taylor fact with a vanishing, factorized quadratic remainder.
def ScalarTaylor (f:K→K)(a b c:K):Prop:=
 ∀ds:Nat→K,Conv ds 0→∃rs:Nat→K,Conv rs 0∧∀k,
 f (a+ds k)=f a+b*ds k+(2:K)⁻¹*c*(ds k*ds k)+ds k*ds k*rs k

def LogTaylor (log:K→K):Prop:=
 ∀a:K,0<a→∀ds:Nat→K,Conv ds 0→(∀k,0<a+ds k)→∃rs:Nat→K,Conv rs 0∧∀k,
 log (a+ds k)=log a+a⁻¹*ds k-(2:K)⁻¹*(a⁻¹*a⁻¹)*(ds k*ds k)+ds k*ds k*rs k

theorem gradient_wedge {n:Nat}(x y u v:V (K:=K) n)(hW:0<gramW x y):
 (2:K)⁻¹*(gramW x y)⁻¹*W1 x y u v=dot (dualP x y) u+dot (dualQ x y) v:=by
 obtain ⟨h1,h2⟩:=perp_orthogonal x y u hW
 obtain ⟨h3,h4⟩:=perp_orthogonal x y v hW
 have h:=wedge_coefficients x y (perpPart x y u) (perpPart x y v)
    (dot (dualP x y) u) (dot (dualQ x y) u) (dot (dualP x y) v) (dot (dualQ x y) v) h1 h2 h3 h4
 dsimp at h
 rw[tangent_reconstruct,tangent_reconstruct] at h
 rw[h.1]
 have hcan:gramW x y*(gramW x y)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have htwo:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 grind

theorem log_wedge_directional_taylor {n:Nat}(log:K→K)(hLog:LogTaylor log)
 (x y u v:V (K:=K) n)(hW:0<gramW x y)(ts:Nat→K)(hT:Conv ts 0)
 (hPositive:∀k,0<gramW (addV x (scale (ts k) u)) (addV y (scale (ts k) v))):
 ∃rs:Nat→K,Conv rs 0∧∀k,
 (2:K)⁻¹*log (gramW (addV x (scale (ts k) u)) (addV y (scale (ts k) v)))=
 (2:K)⁻¹*log (gramW x y)+ts k*(dot (dualP x y) u+dot (dualQ x y) v)+
 (2:K)⁻¹*(ts k*ts k)*Hess x y u v+ts k*ts k*rs k:=by
 let a:=gramW x y
 let b:=W1 x y u v
 let c:=W2 x y u v
 let d:=W3 x y u v
 let e:=W4 u v
 let q:Nat→K:=fun k=>b+ts k*c+ts k*ts k*d+ts k*ts k*ts k*e
 let ds:Nat→K:=fun k=>ts k*q k
 have hQ:Conv q b:=by
   have h1:=conv_mul _ _ _ _ hT (conv_const c)
   have h2:=conv_mul _ _ _ _ (conv_mul _ _ _ _ hT hT) (conv_const d)
   have h3:=conv_mul _ _ _ _ (conv_mul _ _ _ _ (conv_mul _ _ _ _ hT hT) hT) (conv_const e)
   have h:=conv_add _ _ _ _ (conv_add _ _ _ _ (conv_add _ _ _ _ (conv_const b) h1) h2) h3
   have he:b+0*c+0*0*d+0*0*0*e=b:=by grind
   rwa[he] at h
 have hDS:Conv ds 0:=by
   have h:=conv_mul _ _ _ _ hT hQ
   have he:(0:K)*b=0:=by grind
   rwa[he] at h
 have hG:∀k,gramW (addV x (scale (ts k) u)) (addV y (scale (ts k) v))=a+ds k:=by
   intro k
   rw[gramW_polynomial]
   unfold a ds q b c d e
   grind
 obtain ⟨r,hR,hTaylor⟩:=hLog a hW ds hDS (fun k=>by rw[←hG];exact hPositive k)
 let rs:Nat→K:=fun k=>
    (2:K)⁻¹*a⁻¹*(ts k*d+ts k*ts k*e)
    -(2:K)⁻¹*(2:K)⁻¹*(a⁻¹*a⁻¹)*(q k*q k-b*b)
    +(2:K)⁻¹*(q k*q k*r k)
 have hRS:Conv rs 0:=by
   have h1:=conv_mul _ _ _ _ (conv_const ((2:K)⁻¹*a⁻¹))
      (conv_add _ _ _ _ (conv_mul _ _ _ _ hT (conv_const d)) (conv_mul _ _ _ _ (conv_mul _ _ _ _ hT hT) (conv_const e)))
   have h2:=conv_mul _ _ _ _ (conv_const ((2:K)⁻¹*(2:K)⁻¹*(a⁻¹*a⁻¹)))
      (conv_sub _ _ _ _ (conv_mul _ _ _ _ hQ hQ) (conv_const (b*b)))
   have h3:=conv_mul _ _ _ _ (conv_const ((2:K)⁻¹)) (conv_mul _ _ _ _ (conv_mul _ _ _ _ hQ hQ) hR)
   have h:=conv_add _ _ _ _ (conv_sub _ _ _ _ h1 h2) h3
   have he:((2:K)⁻¹*a⁻¹)*(0*d+0*0*e)-(2:K)⁻¹*(2:K)⁻¹*(a⁻¹*a⁻¹)*(b*b-b*b)+(2:K)⁻¹*(b*b*0)=0:=by grind
   rwa[he] at h
 refine ⟨rs,hRS,?_⟩
 intro k
 rw[hG,hTaylor]
 have hp:=gradient_wedge x y u v hW
 change (2:K)⁻¹*a⁻¹*b=dot (dualP x y) u+dot (dualQ x y) v at hp
 rw[←hp]
 unfold rs ds q Hess formalLogHessian
 change _=(2:K)⁻¹*log a+ts k*((2:K)⁻¹*a⁻¹*b)+(2:K)⁻¹*(ts k*ts k)*(c*a⁻¹-(2:K)⁻¹*(b*b)*(a⁻¹*a⁻¹))+ts k*ts k*_
 grind

def DirectionalTaylor {n:Nat}(f:V (K:=K) n→K)(x p:V (K:=K) n)(X:Matrix (K:=K) n):Prop:=
 ∀u:V (K:=K) n,∀ts:Nat→K,Conv ts 0→∃rs:Nat→K,Conv rs 0∧∀k,
 f (addV x (scale (ts k) u))=f x+ts k*dot p u+(2:K)⁻¹*(ts k*ts k)*bilin X u u+ts k*ts k*rs k

theorem scalar_comp_directional {n:Nat}(ψ:K→K)(f:V (K:=K) n→K)(x p:V (K:=K) n)(X:Matrix (K:=K) n)
 (b c:K)(hF:DirectionalTaylor f x p X)(hΨ:ScalarTaylor ψ (f x) b c):
 DirectionalTaylor (fun z=>ψ (f z)) x (scale b p) (matAdd (matScale b X) (matScale c (outer p p))):=by
 intro u ts hT
 obtain ⟨r,hR,hTaylor⟩:=hF u ts hT
 let a:=f x
 let l:=dot p u
 let q:=bilin X u u
 let zs:Nat→K:=fun k=>l+ts k*((2:K)⁻¹*q+r k)
 let ds:Nat→K:=fun k=>ts k*zs k
 have hZ:Conv zs l:=by
   have h1:=conv_add _ _ _ _ (conv_const l) (conv_mul _ _ _ _ hT (conv_add _ _ _ _ (conv_const ((2:K)⁻¹*q)) hR))
   have he:l+0*((2:K)⁻¹*q+0)=l:=by grind
   rwa[he] at h1
 have hDS:Conv ds 0:=by
   have h:=conv_mul _ _ _ _ hT hZ
   have he:(0:K)*l=0:=by grind
   rwa[he] at h
 have hEq:∀k,f (addV x (scale (ts k) u))=a+ds k:=by
   intro k;rw[hTaylor];unfold a ds zs l q;grind
 obtain ⟨s,hS,hψ⟩:=hΨ ds hDS
 let rem:Nat→K:=fun k=>b*r k+(2:K)⁻¹*c*(zs k*zs k-l*l)+zs k*zs k*s k
 have hRem:Conv rem 0:=by
   have h1:=conv_mul _ _ _ _ (conv_const b) hR
   have h2:=conv_mul _ _ _ _ (conv_const ((2:K)⁻¹*c)) (conv_sub _ _ _ _ (conv_mul _ _ _ _ hZ hZ) (conv_const (l*l)))
   have h3:=conv_mul _ _ _ _ (conv_mul _ _ _ _ hZ hZ) hS
   have h:=conv_add _ _ _ _ (conv_add _ _ _ _ h1 h2) h3
   have he:b*0+(2:K)⁻¹*c*(l*l-l*l)+l*l*0=0:=by grind
   rwa[he] at h
 refine ⟨rem,hRem,?_⟩
 intro k
 change ψ (f (addV x (scale (ts k) u)))=_
 rw[hEq,hψ,dot_scale_left,matrix_add_form]
 change _=ψ (f x)+ts k*(b*dot p u)+(2:K)⁻¹*(ts k*ts k)*
   (bilin (fun i j=>b*X i j) u u+bilin (fun i j=>c*outer p p i j) u u)+ts k*ts k*rem k
 rw[bilin_mat_scale,bilin_mat_scale,outer_form]
 unfold ds rem zs l q
 grind

def TouchBelow {n:Nat}(f φ:V (K:=K) n→K)(x:V (K:=K) n):Prop:=
 φ x=f x∧∃r:K,0<r∧∀h:V (K:=K) n,(∀i,Bound r (h i))→φ (addV x h)≤f (addV x h)
def TouchAbove {n:Nat}(f φ:V (K:=K) n→K)(x:V (K:=K) n):Prop:=
 φ x=f x∧∃r:K,0<r∧∀h:V (K:=K) n,(∀i,Bound r (h i))→f (addV x h)≤φ (addV x h)

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scalar_decreasing_touch {n:Nat}(ψ:K→K)(hψ:∀a b,a≤b→ψ b≤ψ a)
 (f φ:V (K:=K) n→K)(x:V (K:=K) n)(h:TouchBelow f φ x):
 TouchAbove (fun z=>ψ (f z)) (fun z=>ψ (φ z)) x:=by
 obtain ⟨h0,r,hr,hTouch⟩:=h
 exact ⟨congrArg ψ h0,r,hr,fun h hh=>hψ _ _ (hTouch h hh)⟩

def PsiData (ψ:K→K)(alpha:K):Prop:=
 (∀a b,a≤b→ψ b≤ψ a)∧∀a:K,∃c:K,0<c∧ScalarTaylor ψ a (-c) (alpha*c)

def UpperOperator {n:Nat}(F:Matrix (K:=K) n→K)(f:V (K:=K) n→K)(Smooth:(V (K:=K) n→K)→Prop):Prop:=
 ∀x p X φ,0<dot x x→Symmetric X→Smooth φ→TouchAbove f φ x→DirectionalTaylor φ x p X→F X≤0

def GenuineLowerJet {n:Nat}(f:V (K:=K) n→K)(Smooth:(V (K:=K) n→K)→Prop)
 (x p:V (K:=K) n)(X:Matrix (K:=K) n):Prop:=
 Symmetric X∧∃φ,Smooth φ∧TouchBelow f φ x∧DirectionalTaylor φ x p X

def closedLowerJet {n:Nat}(f:V (K:=K) n→K)(Smooth:(V (K:=K) n→K)→Prop)
 (p:V (K:=K) n)(X:Matrix (K:=K) n):Prop:=
 Symmetric X∧∃xs ps:Nat→V (K:=K) n,∃Xs:Nat→Matrix (K:=K) n,
 (∀k,0<dot (xs k) (xs k))∧(∀k,GenuineLowerJet f Smooth (xs k) (ps k) (Xs k))∧
 (∀i,Conv (fun k=>ps k i) (p i))∧(∀i j,Conv (fun k=>Xs k i j) (X i j))

def opShift {n:Nat}(X:Matrix (K:=K) n)(p:V (K:=K) n)(alpha:K):Matrix (K:=K) n:=
 matScale (-1) (matSub X (matScale alpha (outer p p)))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem opShift_sym {n:Nat}(X:Matrix (K:=K) n)(p:V (K:=K) n)(alpha:K)(hX:Symmetric X):
 Symmetric (opShift X p alpha):=matScale_sym _ _ (matSub_sym X _ hX (matScale_sym _ _ (outer_symm p)))

theorem actual_shifted_operator {n:Nat}(F:Matrix (K:=K) n→K)(L:V (K:=K) n→K)
 (Smooth:(V (K:=K) n→K)→Prop)(ψ:K→K)(alpha:K)(hΨ:PsiData ψ alpha)
 (hSmooth:∀φ,Smooth φ→Smooth (fun z=>ψ (φ z)))
 (hHom:∀Y:Matrix (K:=K) n,Symmetric Y→∀k:K,0≤k→F (matScale k Y)=k*F Y)
 (hVisc:UpperOperator F (fun z=>ψ (L z)) Smooth)
 (x p:V (K:=K) n)(X:Matrix (K:=K) n)(hx:0<dot x x)
 (hJet:GenuineLowerJet L Smooth x p X):
 F (opShift X p alpha)≤0:=by
 obtain ⟨hX,φ,hφ,hTouch,hTaylor⟩:=hJet
 obtain ⟨c,hc,hΨT⟩:=hΨ.2 (φ x)
 have hTest:=scalar_comp_directional ψ φ x p X (-c) (alpha*c) hTaylor hΨT
 have hTouch':=scalar_decreasing_touch ψ hΨ.1 L φ x hTouch
 have he:matAdd (matScale (-c) X) (matScale (alpha*c) (outer p p))=matScale c (opShift X p alpha):=by
   funext i j;change -c*X i j+(alpha*c)*(p i*p j)=c*((-1)*(X i j-alpha*(p i*p j)));grind
 rw[he] at hTest
 have hSym:=opShift_sym X p alpha hX
 have hF:=hVisc x (scale (-c) p) (matScale c (opShift X p alpha)) (fun z=>ψ (φ z)) hx
    (matScale_sym _ _ hSym) (hSmooth φ hφ) hTouch' hTest
 rw[hHom _ hSym c (Std.le_of_lt hc)] at hF
 by_cases hh:F (opShift X p alpha)≤0
 · exact hh
 · exfalso
   have h:=OrderedRing.mul_pos hc (show 0<F (opShift X p alpha) by grind)
   grind

def OperatorCont {n:Nat}(F:Matrix (K:=K) n→K):Prop:=
 ∀Xs:Nat→Matrix (K:=K) n,∀X:Matrix (K:=K) n,Symmetric X→(∀k,Symmetric (Xs k))→
 (∀i j,Conv (fun k=>Xs k i j) (X i j))→Conv (fun k=>F (Xs k)) (F X)

theorem conv_shift {n:Nat}(Xs:Nat→Matrix (K:=K) n)(X:Matrix (K:=K) n)
 (ps:Nat→V (K:=K) n)(p:V (K:=K) n)(alpha:K)
 (hX:∀i j,Conv (fun k=>Xs k i j) (X i j))(hp:∀i,Conv (fun k=>ps k i) (p i))(i j:Fin n):
 Conv (fun k=>opShift (Xs k) (ps k) alpha i j) (opShift X p alpha i j):=by
 unfold opShift matScale matSub outer
 exact conv_mul _ _ _ _ (conv_const (-1)) (conv_sub _ _ _ _ (hX i j)
    (conv_mul _ _ _ _ (conv_const alpha) (conv_mul _ _ _ _ (hp i) (hp j))))

theorem closed_shifted_operator {n:Nat}(F:Matrix (K:=K) n→K)(L:V (K:=K) n→K)
 (Smooth:(V (K:=K) n→K)→Prop)(ψ:K→K)(alpha:K)(hΨ:PsiData ψ alpha)
 (hSmooth:∀φ,Smooth φ→Smooth (fun z=>ψ (φ z)))
 (hHom:∀Y:Matrix (K:=K) n,Symmetric Y→∀k:K,0≤k→F (matScale k Y)=k*F Y)
 (hVisc:UpperOperator F (fun z=>ψ (L z)) Smooth)(hCont:OperatorCont F)
 (p:V (K:=K) n)(X:Matrix (K:=K) n)(hJet:closedLowerJet L Smooth p X):
 F (opShift X p alpha)≤0:=by
 obtain ⟨hX,xs,ps,Xs,hxs,hJets,hp,hXs⟩:=hJet
 have hF:∀k,F (opShift (Xs k) (ps k) alpha)≤0:=fun k=>actual_shifted_operator F L Smooth ψ alpha hΨ hSmooth hHom hVisc (xs k) (ps k) (Xs k) (hxs k) (hJets k)
 have hc:=hCont (fun k=>opShift (Xs k) (ps k) alpha) (opShift X p alpha) (opShift_sym X p alpha hX)
    (fun k=>opShift_sym (Xs k) (ps k) alpha (hJets k).1) (conv_shift Xs X ps p alpha hXs hp)
 exact conv_le _ _ _ _ hc (conv_const 0) hF

local instance:NatCast K:=Semiring.natCast

theorem trace_entry_bound {n:Nat}(X A:Matrix (K:=K) n)(d M:K)(hd:0≤d)(hM:0≤M)
 (hX:∀i j,Bound d (X i j))(hA:∀i j,Bound M (A i j)):
 Bound ((n:K)*((n:K)*(d*M))) (tracePair X A):=by
 have h:=fun i j=>product_bound d M (X i j) (A i j) hd hM (hX i j) (hA i j)
 have hu:=sum_le (fun i=>sumV (fun j=>X i j*A i j)) (fun _:Fin n=>sumV (fun _:Fin n=>d*M))
    (fun i=>sum_le _ _ (fun j=>(h i j).2))
 have hl:=sum_le (fun _:Fin n=>sumV (fun _:Fin n=> -(d*M))) (fun i=>sumV (fun j=>X i j*A i j))
    (fun i=>sum_le _ _ (fun j=>(h i j).1))
 rw[sum_constant,sum_constant] at hu hl
 unfold Bound tracePair
 exact ⟨by grind,hu⟩

theorem operator_entry_lipschitz {n:Nat}(sup:SupExists (K:=K))(F:Matrix (K:=K) n→K)(lam Lam:K)
 (hl:0<lam)(hLe:lam≤Lam)
 (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
 (X Y:Matrix (K:=K) n)(hX:Symmetric X)(hY:Symmetric Y)(d:K)(hd:0≤d)
 (hNear:∀i j,Bound d (X i j-Y i j)):
 Bound ((n:K)*((n:K)*(d*Lam))) (F X-F Y):=by
 let roots:=roots_from_sup sup
 let ray:=rayleigh_max_from_scalar sup (scalar_bw_from_sup sup) (positive_null_from_sup sup)
 have hSpec:∀N:Matrix (K:=K) n,Symmetric N→∃P Q A,PSD P∧PSD Q∧N=matSub P Q∧Elliptic lam Lam A∧tracePair N A=lam*tr P-Lam*tr Q:=
   fun N hN=>symmetric_spectral_selector N hN roots ray lam Lam hLe
 have hP:=symmetric_pucci F lam Lam hH1 hSpec
 obtain ⟨A,hA,hTr⟩:=hP X (matSub X Y) hX (matSub_sym X Y hX hY)
 obtain ⟨B,hB,hTr'⟩:=hP Y (matSub Y X) hY (matSub_sym Y X hY hX)
 have he:matSub X (matSub X Y)=Y:=by funext i j;unfold matSub;grind
 have he':matSub Y (matSub Y X)=X:=by funext i j;unfold matSub;grind
 rw[he] at hTr
 rw[he'] at hTr'
 have hNear':∀i j,Bound d (Y i j-X i j):=by intro i j;have h:=hNear i j;unfold Bound at *;grind
 have h1:=trace_entry_bound (matSub X Y) A d Lam hd (by grind) hNear (elliptic_entries lam Lam hl hLe A hA)
 have h2:=trace_entry_bound (matSub Y X) B d Lam hd (by grind) hNear' (elliptic_entries lam Lam hl hLe B hB)
 unfold Bound at *
 grind

theorem operator_cont_from_H1 {n:Nat}(sup:SupExists (K:=K))(F:Matrix (K:=K) n→K)(lam Lam:K)
 (hl:0<lam)(hLe:lam≤Lam)
 (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N):
 OperatorCont F:=by
 intro Xs X hX hXs hNear
 intro eps he
 let C:K:=(n:K)*((n:K)*Lam)
 have hN:=nat_nonnegative (K:=K) n
 have hC:0≤C:=OrderedRing.mul_nonneg hN (OrderedRing.mul_nonneg hN (by grind))
 let d:=eps*(1+C)⁻¹
 have hi:0<(1+C)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hd:0<d:=OrderedRing.mul_pos he hi
 have hc:(1+C)*(1+C)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hde:(1+C)*d=eps:=by unfold d;grind
 obtain ⟨N,hN⟩:=conv_uniform_matrix (fun i j k=>Xs k i j) X hNear d hd
 refine ⟨N,?_⟩
 intro k hk
 have h:=operator_entry_lipschitz sup F lam Lam hl hLe hH1 (Xs k) X (hXs k) hX d (by grind) (hN k hk)
 have heq:(n:K)*((n:K)*(d*Lam))=C*d:=by unfold C;grind
 rw[heq] at h
 unfold Bound at *
 grind

def dualOp {n:Nat}(F:Matrix (K:=K) n→K):Matrix (K:=K) n→K:=fun X=> -F (matScale (-1) X)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dual_hom {n:Nat}(F:Matrix (K:=K) n→K)
 (hHom:∀Y:Matrix (K:=K) n,Symmetric Y→∀k:K,0≤k→F (matScale k Y)=k*F Y):
 ∀Y:Matrix (K:=K) n,Symmetric Y→∀k:K,0≤k→dualOp F (matScale k Y)=k*dualOp F Y:=by
 intro Y hY k hk
 unfold dualOp
 have he:matScale (-1) (matScale k Y)=matScale k (matScale (-1) Y):=by funext i j;change (-1)*(k*Y i j)=k*((-1)*Y i j);grind
 rw[he,hHom _ (matScale_sym _ _ hY) k hk]
 grind

theorem dual_H1 {n:Nat}(F:Matrix (K:=K) n→K)(lam Lam:K)
 (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N):
 ∀M N,Symmetric M→PSD N→lam*tr N≤dualOp F (matSub M N)-dualOp F M∧dualOp F (matSub M N)-dualOp F M≤Lam*tr N:=by
 intro M N hM hN
 let T:=matScale (-1) (matSub M N)
 have hT:Symmetric T:=matScale_sym _ _ (matSub_sym M N hM hN.1)
 have he:matSub T N=matScale (-1) M:=by funext i j;change (-1)*(M i j-N i j)-N i j=(-1)*M i j;grind
 have h:=hH1 T N hT hN
 rw[he] at h
 unfold T at h
 unfold dualOp
 grind

theorem dual_shift_to_F {n:Nat}(F:Matrix (K:=K) n→K)(X:Matrix (K:=K) n)(p:V (K:=K) n)(alpha:K)
 (h:dualOp F (opShift X p alpha)≤0):0≤F (matSub X (matScale alpha (outer p p))):=by
 unfold dualOp opShift at h
 have he:matScale (-1) (matScale (-1) (matSub X (matScale alpha (outer p p))))=matSub X (matScale alpha (outer p p)):=by
   funext i j;change (-1)*((-1)*(X i j-alpha*(p i*p j)))=X i j-alpha*(p i*p j);grind
 rw[he] at h
 grind

-- Source theorem 1 after the actual CIL theorem-on-sums in projected closed
-- lower jets. The scalar log/psi regularity and actual PDE test realization
-- are explicit standard interfaces, not claimed imported Mathlib proofs.
theorem exponents_from_actual_viscosity_jets {l:Nat}(sup:SupExists (K:=K))
 (L M:V (K:=K) (l+2)→K)(log:K→K)(hLog:LogData log)
 (hL:VecCont L (fun v=>dot v v=1))(hM:VecCont M (fun v=>dot v v=1))
 (hHomL:LogHom L log)(hHomM:LogHom M log)
 (F:Matrix (K:=K) (l+2)→K)(lam Lam alpha beta:K)(hl:0<lam)(hLe:lam≤Lam)
 (hHom:∀Y:Matrix (K:=K) (l+2),Symmetric Y→∀k:K,0≤k→F (matScale k Y)=k*F Y)
 (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
 (Smooth:(V (K:=K) (l+2)→K)→Prop)(ψ χ:K→K)
 (hΨ:PsiData ψ alpha)(hΧ:PsiData χ beta)
 (hSmoothψ:∀φ,Smooth φ→Smooth (fun z=>ψ (φ z)))
 (hSmoothχ:∀φ,Smooth φ→Smooth (fun z=>χ (φ z)))
 (hVisc:UpperOperator F (fun z=>ψ (L z)) Smooth)
 (hDualVisc:UpperOperator (dualOp F) (fun z=>χ (M z)) Smooth)
 (hCIL:∀x y:V (K:=K) (l+2),0<gramW x y→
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
 apply actual_exponents_from_global_minimum_jets sup L M log hLog hL hM hHomL hHomM F lam Lam alpha beta hl hLe hHom hH1
 intro x y hW hMin eps he
 obtain ⟨X,Y,hJX,hJY,hBlock⟩:=hCIL x y hW hMin eps he
 have hCont:=operator_cont_from_H1 sup F lam Lam hl hLe hH1
 have hDualHom:=dual_hom F hHom
 have hDualH1:=dual_H1 F lam Lam hH1
 have hDualCont:=operator_cont_from_H1 sup (dualOp F) lam Lam hl hLe hDualH1
 have hX:=closed_shifted_operator F L Smooth ψ alpha hΨ hSmoothψ hHom hVisc hCont (dualP x y) X hJX
 have hY:=closed_shifted_operator (dualOp F) M Smooth χ beta hΧ hSmoothχ hDualHom hDualVisc hDualCont (dualQ x y) Y hJY
 exact ⟨X,Y,hJX.1,hJY.1,hX,dual_shift_to_F F Y (dualQ x y) beta hY,hBlock⟩

end SmartLogJetCalculus
#print axioms SmartLogJetCalculus.gradient_wedge
#print axioms SmartLogJetCalculus.log_wedge_directional_taylor

#print axioms SmartLogJetCalculus.scalar_comp_directional
#print axioms SmartLogJetCalculus.scalar_decreasing_touch

#print axioms SmartLogJetCalculus.opShift_sym
#print axioms SmartLogJetCalculus.actual_shifted_operator
#print axioms SmartLogJetCalculus.conv_shift
#print axioms SmartLogJetCalculus.closed_shifted_operator

#print axioms SmartLogJetCalculus.trace_entry_bound
#print axioms SmartLogJetCalculus.operator_entry_lipschitz
#print axioms SmartLogJetCalculus.operator_cont_from_H1

#print axioms SmartLogJetCalculus.dual_hom
#print axioms SmartLogJetCalculus.dual_H1
#print axioms SmartLogJetCalculus.dual_shift_to_F
#print axioms SmartLogJetCalculus.exponents_from_actual_viscosity_jets
