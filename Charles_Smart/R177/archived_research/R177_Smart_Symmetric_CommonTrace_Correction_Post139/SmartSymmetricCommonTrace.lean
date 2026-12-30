import SmartCovarianceRealization
namespace SmartSymmetricCommonTrace
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartLiftedTouch SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem matAdd_sym {n:Nat}(X Y:Matrix (K:=K) n)(hx:Symmetric X)(hy:Symmetric Y):Symmetric (matAdd X Y):=by
 intro i j;unfold matAdd;rw[hx i j,hy i j]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem matScale_sym {n:Nat}(X:Matrix (K:=K) n)(a:K)(hx:Symmetric X):Symmetric (matScale a X):=by
 intro i j;unfold matScale;rw[hx i j]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem matSub_sym {n:Nat}(X Y:Matrix (K:=K) n)(hx:Symmetric X)(hy:Symmetric Y):Symmetric (matSub X Y):=by
 intro i j;unfold matSub;rw[hx i j,hy i j]
theorem symmetric_trace_slopes {n:Nat}(F:Matrix (K:=K) n→K)(E:Matrix (K:=K) n→Prop)
 (X Y:Matrix (K:=K) n)(hx:Symmetric X)(hy:Symmetric Y)
 (hX:F (matScale (-1) X)≤0)(hY:0≤F Y)
 (hHom:∀k,0≤k→F (matScale k Y)=k*F Y)
 -- Pucci bound from positive/negative spectral parts and (H1).
 (hEllip:∀M N,Symmetric M→Symmetric N→∃A,E A∧tracePair N A≤F (matSub M N)-F M):
 ∀k,0≤k→∃A,E A∧tracePair X A+k*tracePair Y A≤0:=by
 intro k hk
 let N:=matAdd X (matScale k Y)
 obtain ⟨A,hA,hTrace⟩:=hEllip (matScale k Y) N (matScale_sym Y k hy) (matAdd_sym X _ hx (matScale_sym Y k hy))
 have he:matSub (matScale k Y) N=matScale (-1) X:=by
   funext i j;unfold matSub N matAdd matScale;grind
 rw[he,hHom k hk] at hTrace
 unfold N at hTrace
 rw[trace_add,trace_scale_left] at hTrace
 have h0:=OrderedRing.mul_nonneg hk hY
 exact ⟨A,hA,by grind⟩

theorem symmetric_pucci {n:Nat}(F:Matrix (K:=K) n→K)(lam Lam:K)
 (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
 (hSpectral:∀N:Matrix (K:=K) n,Symmetric N→∃P Q A,PSD P∧PSD Q∧N=matSub P Q∧Elliptic lam Lam A∧
    tracePair N A=lam*tr P-Lam*tr Q):
 ∀M N,Symmetric M→Symmetric N→∃A,Elliptic lam Lam A∧tracePair N A≤F (matSub M N)-F M:=by
 intro M N hM hNsym
 obtain ⟨P,Q,A,hP,hQ,hN,hA,hTr⟩:=hSpectral N hNsym
 let T:=matSub M N
 have h1:matSub T Q=matSub M P:=by
   funext i j;unfold T matSub
   have hh:=congrFun (congrFun hN i) j
   unfold matSub at hh
   grind
 have h2:=(hH1 M P hM hP).1
 have h3:=(hH1 T Q (matSub_sym M N hM hNsym) hQ).2
 rw[h1] at h3
 refine ⟨A,hA,?_⟩
 change _≤F T-F M
 -- Tactic context already uses the desired T expression.
 grind

-- Common elliptic a for the two viscosity jets. The only compactness input
-- is an attained minimum of distance to the negative trace orthant.
theorem symmetric_common_matrix {n:Nat}(F:Matrix (K:=K) n→K)(X Y:Matrix (K:=K) n)(hXS:Symmetric X)(hYS:Symmetric Y)(lam Lam M:K)
 (hM:0≤M)(hBound:∀A,Elliptic lam Lam A→ -M≤tracePair X A)
 (hMin:∃A,Elliptic lam Lam A∧∀B,Elliptic lam Lam B→
    distNegative (tracePair X A) (tracePair Y A)≤distNegative (tracePair X B) (tracePair Y B))
 (hX:F (matScale (-1) X)≤0)(hY:0≤F Y)
 (hHom:∀k,0≤k→F (matScale k Y)=k*F Y)
 (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
 (hSpectral:∀N:Matrix (K:=K) n,Symmetric N→∃P Q A,PSD P∧PSD Q∧N=matSub P Q∧Elliptic lam Lam A∧
    tracePair N A=lam*tr P-Lam*tr Q):
 ∃A,Elliptic lam Lam A∧tracePair X A≤0∧tracePair Y A≤0:=by
 let S:K→K→Prop:=fun x y=>∃A,Elliptic lam Lam A∧tracePair X A=x∧tracePair Y A=y
 have hc:ConvexTrace S:=trace_image_convex _ X Y (elliptic_convex lam Lam)
 have hb:∀x y,S x y→ -M≤x:=by
   intro x y hs
   obtain ⟨A,hA,h1,_⟩:=hs
   rw[←h1];exact hBound A hA
 obtain ⟨A0,hA0,hmin⟩:=hMin
 have hm:∃x0 y0,S x0 y0∧∀x y,S x y→distNegative x0 y0≤distNegative x y:=by
   refine ⟨tracePair X A0,tracePair Y A0,⟨A0,hA0,rfl,rfl⟩,?_⟩
   intro x y hs
   obtain ⟨A,hA,h1,h2⟩:=hs
   rw[←h1,←h2]
   exact hmin A hA
 have hS:∀k,0≤k→∃x y,S x y∧x+k*y≤0:=by
   intro k hk
   obtain ⟨A,hA,hineq⟩:=symmetric_trace_slopes F _ X Y hXS hYS hX hY hHom (symmetric_pucci F lam Lam hH1 hSpectral) k hk
   exact ⟨tracePair X A,tracePair Y A,⟨A,hA,rfl,rfl⟩,hineq⟩
 obtain ⟨x,y,hxy,hx,hy⟩:=simultaneous_nonpositive S hc M hM hb hm hS
 obtain ⟨A,hA,h1,h2⟩:=hxy
 exact ⟨A,hA,by rw[h1];exact hx,by rw[h2];exact hy⟩

theorem symmetric_common_matrix_from_compact {n:Nat}(F:Matrix (K:=K) n→K)(X Y:Matrix (K:=K) n)(hXS:Symmetric X)(hYS:Symmetric Y)(lam Lam:K)
 (hl:0<lam)(hL:lam≤Lam)
 (hCompact:CompactTraceMin (K:=K) n)
 (hX:F (matScale (-1) X)≤0)(hY:0≤F Y)
 (hHom:∀k,0≤k→F (matScale k Y)=k*F Y)
 (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
 (hSpectral:∀N:Matrix (K:=K) n,Symmetric N→∃P Q A,PSD P∧PSD Q∧N=matSub P Q∧Elliptic lam Lam A∧
    tracePair N A=lam*tr P-Lam*tr Q):
 ∃A,Elliptic lam Lam A∧tracePair X A≤0∧tracePair Y A≤0:=by
 obtain ⟨P,Q,A,hP,hQ,hN,hA,hTr⟩:=hSpectral X hXS
 let E:=fun A:Matrix (K:=K) n=>Elliptic lam Lam A
 have hne:∃A,E A:=⟨A,hA⟩
 have hBound:∃B,0≤B∧∀A,E A→∀i j,Bound B (A i j):=⟨Lam,by grind,fun A hA=>elliptic_entries lam Lam hl hL A hA⟩
 have hMin:=hCompact E X Y hne hBound (elliptic_closed lam Lam)
 obtain ⟨M,hM,hLower⟩:=trace_lower_elliptic X lam Lam hl hL
 exact symmetric_common_matrix F X Y hXS hYS lam Lam M hM hLower hMin hX hY hHom hH1 hSpectral
end SmartSymmetricCommonTrace
#print axioms SmartSymmetricCommonTrace.matAdd_sym
#print axioms SmartSymmetricCommonTrace.matScale_sym
#print axioms SmartSymmetricCommonTrace.matSub_sym
#print axioms SmartSymmetricCommonTrace.symmetric_trace_slopes
#print axioms SmartSymmetricCommonTrace.symmetric_pucci
#print axioms SmartSymmetricCommonTrace.symmetric_common_matrix
#print axioms SmartSymmetricCommonTrace.symmetric_common_matrix_from_compact
