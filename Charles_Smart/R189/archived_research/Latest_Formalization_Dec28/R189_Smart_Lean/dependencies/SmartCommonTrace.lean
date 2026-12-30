import SmartWedgeTrace
namespace SmartCommonTrace
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartLiftedTouch SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def posPart (x:K):K:=@ite K (0≤x) (Classical.propDecidable _) x 0
theorem pos_nonneg (x:K):0≤posPart x:=by unfold posPart;split <;> grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pos_sq_self (x:K):posPart x*x=posPart x*posPart x:=by
 unfold posPart;split <;> grind
theorem pos_zero_iff (x:K):posPart x=0↔x≤0:=by
 unfold posPart;split <;> grind
-- Exact one-sided quadratic envelope for the squared distance to (-∞,0].
theorem pos_sq_upper (x d:K):
 posPart (x+d)*posPart (x+d)≤posPart x*posPart x+2*posPart x*d+d*d:=by
 unfold posPart
 by_cases hx:0≤x <;> by_cases hxd:0≤x+d
 · rw[if_pos hx,if_pos hxd];grind
 · rw[if_pos hx,if_neg hxd]
   have hh:=square_nonnegative (x+d);grind
 · rw[if_neg hx,if_pos hxd]
   have hd:0≤d:=by grind
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left (show x+d≤d by grind) hxd
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right (show x+d≤d by grind) hd
   grind
 · rw[if_neg hx,if_neg hxd]
   have hh:=square_nonnegative d;grind
noncomputable def distNegative (x y:K):K:=posPart x*posPart x+posPart y*posPart y
def ConvexTrace (S:K→K→Prop):Prop:=
 ∀x y a b t,0≤t→t≤1→S x y→S a b→S (t*x+(1-t)*a) (t*y+(1-t)*b)

-- Elementary common-matrix minimax substitute. A compact trace image has
-- an attained nearest point to the closed negative orthant. No minimax
-- theorem, strict separation, or slope existence hidden in the proof.
theorem simultaneous_nonpositive (S:K→K→Prop)(hConv:ConvexTrace S)
 (M:K)(hM:0≤M)(hLower:∀x y,S x y→ -M≤x)
 (hMin:∃x0 y0,S x0 y0∧∀x y,S x y→distNegative x0 y0≤distNegative x y)
 (hSlope:∀k,0≤k→∃x y,S x y∧x+k*y≤0):
 ∃x y,S x y∧x≤0∧y≤0:=by
 obtain ⟨x0,y0,hS0,hmin⟩:=hMin
 by_cases hzero:x0≤0∧y0≤0
 · exact ⟨x0,y0,hS0,hzero⟩
 · exfalso
   let u:=posPart x0
   let v:=posPart y0
   have hu:0≤u:=pos_nonneg x0
   have hv:0≤v:=pos_nonneg y0
   have hbad:0<u∨0<v:=by
     by_cases hu0:0<u
     · exact Or.inl hu0
     · right
       by_cases hv0:0<v
       · exact hv0
       · have huZ:u=0:=by grind
         have hvZ:v=0:=by grind
         have hx: x0≤0:=(pos_zero_iff x0).1 huZ
         have hy: y0≤0:=(pos_zero_iff y0).1 hvZ
         exact False.elim (hzero ⟨hx,hy⟩)
   have hdot:∀x y,S x y→u*u+v*v≤u*x+v*y:=by
     intro x y hxy
     let dx:=x-x0
     let dy:=y-y0
     have hLine:∀t,0<t→t≤1→
       (-2*(u*dx+v*dy))*t≤(0:K)*t+(dx*dx+dy*dy)*t*t:=by
       intro t ht ht1
       have hNew:=hConv x y x0 y0 t (by grind) ht1 hxy hS0
       have hmin2:=hmin _ _ hNew
       have h1:=pos_sq_upper x0 (t*dx)
       have h2:=pos_sq_upper y0 (t*dy)
       have he1:x0+t*dx=t*x+(1-t)*x0:=by unfold dx;grind
       have he2:y0+t*dy=t*y+(1-t)*y0:=by unfold dy;grind
       rw[he1] at h1;rw[he2] at h2
       unfold distNegative at hmin2
       change _≤u*u+2*u*(t*dx)+(t*dx)*(t*dx) at h1
       change _≤v*v+2*v*(t*dy)+(t*dy)*(t*dy) at h2
       change u*u+v*v≤_ at hmin2
       grind
     have hs:=slope_from_quadratic (-2*(u*dx+v*dy)) 0 (dx*dx+dy*dy) 1 (by grind) hLine
     have hUx:u*x0=u*u:=pos_sq_self x0
     have hVy:v*y0=v*v:=pos_sq_self y0
     unfold dx dy at hs
     grind
   have hsum:0<u*u+v*v:=by
     rcases hbad with hu'|hv'
     · have h1:=OrderedRing.mul_pos hu' hu'
       have h2:=square_nonnegative v
       grind
     · have h1:=OrderedRing.mul_pos hv' hv'
       have h2:=square_nonnegative u
       grind
   by_cases hu0:0<u
   · let k:=v*u⁻¹
     have hi:0≤u⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
     have hk:0≤k:=OrderedRing.mul_nonneg hv hi
     obtain ⟨x,y,hxy,hval⟩:=hSlope k hk
     have hh:=OrderedRing.mul_le_mul_of_nonneg_left hval (show 0≤u by grind)
     have hcan:u*u⁻¹=1:=Field.mul_inv_cancel (by grind)
     have he:u*(x+k*y)=u*x+v*y:=by unfold k;grind
     rw[he] at hh
     have hD:=hdot x y hxy
     grind
   · have he:u=0:=by grind
     have hv0:0<v:=by grind
     let k:K:=(M+1)*v⁻¹
     have hi:0≤v⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
     have hk:0≤k:=OrderedRing.mul_nonneg (by grind) hi
     obtain ⟨x,y,hxy,hval⟩:=hSlope k hk
     have hD:=hdot x y hxy
     rw[he] at hD
     have hh:v*v≤v*y:=by grind
     have hY:v≤y:=(Field.IsOrdered.mul_le_mul_iff_of_pos_left hv0).1 hh
     have hY2:=OrderedRing.mul_le_mul_of_nonneg_left hY hk
     have hcan:v*v⁻¹=1:=Field.mul_inv_cancel (by grind)
     have heq:k*v=M+1:=by unfold k;grind
     rw[heq] at hY2
     have hX:=hLower x y hxy
     grind

-- Exact reduction of source ellipticity and positive homogeneity to the
-- family of trace-pair inequalities needed in the simultaneous lemma.
def matAdd {n:Nat}(A B:Matrix (K:=K) n):Matrix (K:=K) n:=fun i j=>A i j+B i j
def matScale {n:Nat}(s:K)(A:Matrix (K:=K) n):Matrix (K:=K) n:=fun i j=>s*A i j
def matSub {n:Nat}(A B:Matrix (K:=K) n):Matrix (K:=K) n:=fun i j=>A i j-B i j
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem trace_add {n:Nat}(X Y A:Matrix (K:=K) n):
 tracePair (matAdd X Y) A=tracePair X A+tracePair Y A:=by
 unfold tracePair matAdd
 have h:(fun i:Fin n=>sumV (fun j:Fin n=>(X i j+Y i j)*A i j))=
   (fun i=>sumV (fun j:Fin n=>X i j*A i j)+sumV (fun j:Fin n=>Y i j*A i j)):=by
   funext i
   have hh:(fun j:Fin n=>(X i j+Y i j)*A i j)=(fun j=>X i j*A i j+Y i j*A i j):=by funext j;grind
   rw[hh,sum_add]
 rw[h,sum_add]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem trace_scale_left {n:Nat}(X A:Matrix (K:=K) n)(k:K):
 tracePair (matScale k X) A=k*tracePair X A:=by
 unfold tracePair matScale
 have h:(fun i:Fin n=>sumV (fun j:Fin n=>k*X i j*A i j))=
   (fun i=>k*sumV (fun j:Fin n=>X i j*A i j)):=by
   funext i
   have hh:(fun j:Fin n=>k*X i j*A i j)=(fun j=>k*(X i j*A i j)):=by funext j;grind
   rw[hh,sum_scale]
 rw[h,sum_scale]
theorem common_trace_slopes {n:Nat}(F:Matrix (K:=K) n→K)(E:Matrix (K:=K) n→Prop)
 (X Y:Matrix (K:=K) n)
 (hX:F (matScale (-1) X)≤0)(hY:0≤F Y)
 (hHom:∀k,0≤k→F (matScale k Y)=k*F Y)
 -- Pucci bound from positive/negative spectral parts and (H1).
 (hEllip:∀M N,∃A,E A∧tracePair N A≤F (matSub M N)-F M):
 ∀k,0≤k→∃A,E A∧tracePair X A+k*tracePair Y A≤0:=by
 intro k hk
 let N:=matAdd X (matScale k Y)
 obtain ⟨A,hA,hTrace⟩:=hEllip (matScale k Y) N
 have he:matSub (matScale k Y) N=matScale (-1) X:=by
   funext i j;unfold matSub N matAdd matScale;grind
 rw[he,hHom k hk] at hTrace
 unfold N at hTrace
 rw[trace_add,trace_scale_left] at hTrace
 have h0:=OrderedRing.mul_nonneg hk hY
 exact ⟨A,hA,by grind⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem trace_pair_symm {n:Nat}(X Y:Matrix (K:=K) n):tracePair X Y=tracePair Y X:=by
 unfold tracePair
 congr 1;funext i;congr 1;funext j;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem trace_add_right {n:Nat}(X A B:Matrix (K:=K) n):
 tracePair X (matAdd A B)=tracePair X A+tracePair X B:=by
 rw[trace_pair_symm X (matAdd A B),trace_add,trace_pair_symm A X,trace_pair_symm B X]
def MatConvex {n:Nat}(E:Matrix (K:=K) n→Prop):Prop:=
 ∀A B t,E A→E B→0≤t→t≤1→E (matAdd (matScale t A) (matScale (1-t) B))

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem trace_image_convex {n:Nat}(E:Matrix (K:=K) n→Prop)(X Y:Matrix (K:=K) n)
 (hE:MatConvex E):
 ConvexTrace (fun x y=>∃A,E A∧tracePair X A=x∧tracePair Y A=y):=by
 intro x y a b t h0 h1 h1S h2S
 obtain ⟨A,hA,hXA,hYA⟩:=h1S
 obtain ⟨B,hB,hXB,hYB⟩:=h2S
 refine ⟨matAdd (matScale t A) (matScale (1-t) B),hE A B t hA hB h0 h1,?_,?_⟩
 · rw[trace_add_right];unfold matScale;rw[trace_pair_scale,trace_pair_scale,hXA,hXB]
 · rw[trace_add_right];unfold matScale;rw[trace_pair_scale,trace_pair_scale,hYA,hYB]

def Elliptic {n:Nat}(lam Lam:K)(A:Matrix (K:=K) n):Prop:=
 Symmetric A∧∀u,lam*dot u u≤bilin A u u∧bilin A u u≤Lam*dot u u
theorem elliptic_convex {n:Nat}(lam Lam:K):MatConvex (fun A:Matrix (K:=K) n=>Elliptic lam Lam A):=by
 intro A B t hA hB ht ht1
 constructor
 · intro i j;unfold matAdd matScale;rw[hA.1 i j,hB.1 i j]
 · intro u
   have he:bilin (matAdd (matScale t A) (matScale (1-t) B)) u u=
       t*bilin A u u+(1-t)*bilin B u u:=by
     rw[bilin_expansion,bilin_expansion,bilin_expansion]
     unfold matAdd matScale
     have h:(fun i:Fin n=>sumV (fun j:Fin n=>u i*(t*A i j+(1-t)*B i j)*u j))=
         (fun i=>t*sumV (fun j:Fin n=>u i*A i j*u j)+(1-t)*sumV (fun j:Fin n=>u i*B i j*u j)):=by
       funext i
       have hh:(fun j:Fin n=>u i*(t*A i j+(1-t)*B i j)*u j)=
          (fun j=>t*(u i*A i j*u j)+(1-t)*(u i*B i j*u j)):=by funext j;grind
       rw[hh,sum_add,sum_scale,sum_scale]
     rw[h,sum_add,sum_scale,sum_scale]
   rw[he]
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left (hA.2 u).1 ht
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (hB.2 u).1 (show 0≤1-t by grind)
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left (hA.2 u).2 ht
   have h4:=OrderedRing.mul_le_mul_of_nonneg_left (hB.2 u).2 (show 0≤1-t by grind)
   grind

def tr {n:Nat}(A:Matrix (K:=K) n):K:=sumV (fun i=>A i i)
-- Exact H1 -> Pucci trace bound given only the standard PSD positive/negative
-- spectral decomposition and elliptic selector.
theorem pucci_from_ellipticity {n:Nat}(F:Matrix (K:=K) n→K)(lam Lam:K)
 (hH1:∀M N,PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
 (hSpectral:∀N:Matrix (K:=K) n,∃P Q A,PSD P∧PSD Q∧N=matSub P Q∧Elliptic lam Lam A∧
    tracePair N A=lam*tr P-Lam*tr Q):
 ∀M N,∃A,Elliptic lam Lam A∧tracePair N A≤F (matSub M N)-F M:=by
 intro M N
 obtain ⟨P,Q,A,hP,hQ,hN,hA,hTr⟩:=hSpectral N
 let T:=matSub M N
 have h1:matSub T Q=matSub M P:=by
   funext i j;unfold T matSub
   have hh:=congrFun (congrFun hN i) j
   unfold matSub at hh
   grind
 have h2:=(hH1 M P hP).1
 have h3:=(hH1 T Q hQ).2
 rw[h1] at h3
 refine ⟨A,hA,?_⟩
 change _≤F T-F M
 -- Tactic context already uses the desired T expression.
 grind

-- Common elliptic a for the two viscosity jets. The only compactness input
-- is an attained minimum of distance to the negative trace orthant.
theorem common_elliptic_matrix {n:Nat}(F:Matrix (K:=K) n→K)(X Y:Matrix (K:=K) n)(lam Lam M:K)
 (hM:0≤M)(hBound:∀A,Elliptic lam Lam A→ -M≤tracePair X A)
 (hMin:∃A,Elliptic lam Lam A∧∀B,Elliptic lam Lam B→
    distNegative (tracePair X A) (tracePair Y A)≤distNegative (tracePair X B) (tracePair Y B))
 (hX:F (matScale (-1) X)≤0)(hY:0≤F Y)
 (hHom:∀k,0≤k→F (matScale k Y)=k*F Y)
 (hH1:∀M N,PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
 (hSpectral:∀N:Matrix (K:=K) n,∃P Q A,PSD P∧PSD Q∧N=matSub P Q∧Elliptic lam Lam A∧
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
   obtain ⟨A,hA,hineq⟩:=common_trace_slopes F _ X Y hX hY hHom (pucci_from_ellipticity F lam Lam hH1 hSpectral) k hk
   exact ⟨tracePair X A,tracePair Y A,⟨A,hA,rfl,rfl⟩,hineq⟩
 obtain ⟨x,y,hxy,hx,hy⟩:=simultaneous_nonpositive S hc M hM hb hm hS
 obtain ⟨A,hA,h1,h2⟩:=hxy
 exact ⟨A,hA,by rw[h1];exact hx,by rw[h2];exact hy⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilin_basis_pair {n:Nat}(A:Matrix (K:=K) n)(i j:Fin n):
 bilin A (basis i) (basis j)=A i j:=by
 unfold bilin
 rw[dot_symm,dot_basis]
 unfold mv
 rw[dot_basis]
theorem elliptic_psd {n:Nat}(lam Lam:K)(hl:0≤lam)(A:Matrix (K:=K) n)(hA:Elliptic lam Lam A):
 PSD A:=by
 refine ⟨hA.1,?_⟩
 intro u
 have h1:=(hA.2 u).1
 have h2:=OrderedRing.mul_nonneg hl (dot_self_nonneg u)
 grind
theorem elliptic_entries {n:Nat}(lam Lam:K)(hl:0<lam)(hL:lam≤Lam)
 (A:Matrix (K:=K) n)(hA:Elliptic lam Lam A):
 ∀i j,Bound Lam (A i j):=by
 have hPSD:=elliptic_psd lam Lam (by grind) A hA
 have hdiag:∀i,lam≤A i i∧A i i≤Lam:=by
   intro i
   have h:=hA.2 (basis i)
   rw[bilin_basis_pair,dot_basis] at h
   have he:basis (K:=K) i i=1:=by unfold basis;rw[if_pos rfl]
   rw[he] at h
   grind
 intro i j
 have hj:=hdiag j
 have hi:=hdiag i
 have hB:0<bilin A (basis (K:=K) j) (basis j):=by rw[bilin_basis_pair];grind
 have h:=psd_projection_bound A hPSD (basis i) (basis j) hB
 rw[bilin_basis_pair,bilin_basis_pair,bilin_basis_pair] at h
 have hcan:A j j*(A j j)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤A j j by grind)
 have he:A i j*A i j*(A j j)⁻¹*A j j=A i j*A i j:=by grind
 rw[he] at hmul
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hi.2 (show 0≤A j j by grind)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hj.2 (show 0≤Lam by grind)
 have hSq:A i j*A i j≤Lam*Lam:=by grind
 unfold Bound
 constructor
 · by_cases hlo:-Lam≤A i j
   · exact hlo
   · have hn:0< -A i j:=by grind
     have h1:=OrderedRing.mul_lt_mul_of_pos_right (show Lam< -A i j by grind) hn
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show Lam≤ -A i j by grind) (show 0≤Lam by grind)
     grind
 · by_cases hhi:A i j≤Lam
   · exact hhi
   · have hn:0<A i j:=by grind
     have h1:=OrderedRing.mul_lt_mul_of_pos_right (show Lam<A i j by grind) hn
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show Lam≤A i j by grind) (show 0≤Lam by grind)
     grind

theorem matrix_entry_bound {n:Nat}(X:Matrix (K:=K) n):∃B,0≤B∧∀i j,Bound B (X i j):=by
 classical
 let M:V (K:=K) n:=fun i=>Classical.choose (finite_coordinate_bound (X i))
 have hM:∀i,0≤M i∧∀j,Bound (M i) (X i j):=fun i=>Classical.choose_spec (finite_coordinate_bound (X i))
 obtain ⟨B,hB,hBound⟩:=finite_coordinate_bound M
 refine ⟨B,hB,?_⟩
 intro i j
 have hi:=(hM i).2 j
 have hb:=hBound i
 unfold Bound at *
 grind

theorem trace_lower_elliptic {n:Nat}(X:Matrix (K:=K) n)(lam Lam:K)(hl:0<lam)(hL:lam≤Lam):
 ∃M,0≤M∧∀A,Elliptic lam Lam A→ -M≤tracePair X A:=by
 obtain ⟨B,hB,hXB⟩:=matrix_entry_bound X
 have hLam:0≤Lam:=by grind
 let C:K:=B*Lam
 have hC:0≤C:=OrderedRing.mul_nonneg hB hLam
 let M:K:=-sumV (fun _:Fin n=>sumV (fun _:Fin n=> -C))
 have h0:sumV (fun _:Fin n=> -C)≤0:=by
   have hh:=sum_le (fun _:Fin n=> -C) (fun _=>0) (fun _=>by grind)
   rwa[sum_zero] at hh
 have hM:0≤M:=by
   unfold M
   have hh:=sum_le (fun _:Fin n=>sumV (fun _:Fin n=> -C)) (fun _=>0) (fun _=>h0)
   rw[sum_zero] at hh
   grind
 refine ⟨M,hM,?_⟩
 intro A hA
 have hEntry:=elliptic_entries lam Lam hl hL A hA
 have h:=sum_le (fun _:Fin n=>sumV (fun _:Fin n=> -C)) (fun i=>sumV (fun j=>X i j*A i j))
   (fun i=>sum_le _ _ (fun j=>(product_bound B Lam (X i j) (A i j) hB hLam (hXB i j) (hEntry i j)).1))
 unfold tracePair M
 grind

def MatClosed {n:Nat}(E:Matrix (K:=K) n→Prop):Prop:=
 ∀A,(∀d,0<d→∃B,E B∧∀i j,Bound d (A i j-B i j))→E A
theorem order_from_close (a b:K)(h:∀ε,0<ε→a≤b+ε):a≤b:=by
 by_cases hh:a≤b
 · exact hh
 · let e:K:=(a-b)*(2:K)⁻¹
   have hi:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have he:0<e:=OrderedRing.mul_pos (by grind) hi
   have hc:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have h2:2*e=a-b:=by unfold e;grind
   have h3:=h e he
   grind
theorem bilin_matrix_close {n:Nat}(A B:Matrix (K:=K) n)(u:V (K:=K) n)(d R:K)
 (hd:0≤d)(hR:0≤R)(hU:∀i,Bound R (u i))(hClose:∀i j,Bound d (A i j-B i j)):
 Bound (sumV (fun _:Fin n=>sumV (fun _:Fin n=>R*d*R))) (bilin A u u-bilin B u u):=by
 let C:=R*d*R
 have hC:0≤C:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hR hd) hR
 have hPoint:∀i j,Bound C (u i*A i j*u j-u i*B i j*u j):=by
   intro i j
   have h1:=product_bound R d (u i) (A i j-B i j) hR hd (hU i) (hClose i j)
   have h2:=product_bound (R*d) R (u i*(A i j-B i j)) (u j) (OrderedRing.mul_nonneg hR hd) hR h1 (hU j)
   unfold C
   have he:u i*(A i j-B i j)*u j=u i*A i j*u j-u i*B i j*u j:=by grind
   rwa[he] at h2
 have hu:=sum_le (fun i=>sumV (fun j=>u i*A i j*u j-u i*B i j*u j)) (fun _:Fin n=>sumV (fun _:Fin n=>C))
   (fun i=>sum_le _ _ (fun j=>(hPoint i j).2))
 have hl:=sum_le (fun _:Fin n=>sumV (fun _:Fin n=> -C)) (fun i=>sumV (fun j=>u i*A i j*u j-u i*B i j*u j))
   (fun i=>sum_le _ _ (fun j=>(hPoint i j).1))
 have he:(fun i=>sumV (fun j=>u i*A i j*u j-u i*B i j*u j))=
   (fun i=>sumV (fun j=>u i*A i j*u j)+(-1)*sumV (fun j=>u i*B i j*u j)):=by
   funext i
   have hh:(fun j=>u i*A i j*u j-u i*B i j*u j)=(fun j=>u i*A i j*u j+(-1)*(u i*B i j*u j)):=by funext j;grind
   rw[hh,sum_add,sum_scale]
 rw[he,sum_add,sum_scale] at hu hl
 have hNeg:(sumV (fun _:Fin n=>sumV (fun _:Fin n=> -C)))= -sumV (fun _:Fin n=>sumV (fun _:Fin n=>C)):=by
   have h1:(fun _:Fin n=> -C)=(fun _:Fin n=>(-1)*C):=by funext i;grind
   rw[h1,sum_scale,sum_scale];grind
 rw[hNeg] at hl
 rw[bilin_expansion,bilin_expansion]
 unfold Bound C at *
 grind
theorem elliptic_closed {n:Nat}(lam Lam:K):MatClosed (fun A:Matrix (K:=K) n=>Elliptic lam Lam A):=by
 intro A hApprox
 constructor
 · intro i j
   have hh:∀e,0<e→A i j≤A j i+e:=by
     intro e he
     let d:=e*(2:K)⁻¹
     have hi:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
     have hd:0<d:=OrderedRing.mul_pos he hi
     obtain ⟨B,hB,hNear⟩:=hApprox d hd
     have h1:=hNear i j
     have h2:=hNear j i
     have h3:=hB.1 i j
     have hcan:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
     have h4:2*d=e:=by unfold d;grind
     unfold Bound at h1 h2
     grind
   have hh2:∀e,0<e→A j i≤A i j+e:=by
     intro e he
     let d:=e*(2:K)⁻¹
     have hi:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
     have hd:0<d:=OrderedRing.mul_pos he hi
     obtain ⟨B,hB,hNear⟩:=hApprox d hd
     have h1:=hNear i j
     have h2:=hNear j i
     have h3:=hB.1 i j
     have hcan:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
     have h4:2*d=e:=by unfold d;grind
     unfold Bound at h1 h2
     grind
   have h1:=order_from_close (A i j) (A j i) hh
   have h2:=order_from_close (A j i) (A i j) hh2
   grind
 · intro u
   obtain ⟨R,hR,hU⟩:=finite_coordinate_bound u
   have hClose:∀eps,0<eps→∃B,Elliptic lam Lam B∧Bound eps (bilin A u u-bilin B u u):=by
     intro eps heps
     let C:K:=sumV (fun _:Fin n=>sumV (fun _:Fin n=>R*R))
     have hC:0≤C:=sum_nonnegative _ (fun _=>sum_nonnegative _ (fun _=>square_nonnegative R))
     have hi:0<(1+C)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
     let d:=eps*(1+C)⁻¹
     have hd:0<d:=OrderedRing.mul_pos heps hi
     obtain ⟨B,hB,hNear⟩:=hApprox d hd
     have h1:=bilin_matrix_close A B u d R (by grind) hR hU hNear
     have heq:sumV (fun _:Fin n=>sumV (fun _:Fin n=>R*d*R))=d*C:=by
       have h:(fun _:Fin n=>R*d*R)=(fun _=>d*(R*R)):=by funext i;grind
       rw[h,sum_scale,sum_scale]
     rw[heq] at h1
     have hcan:(1+C)*(1+C)⁻¹=1:=Field.mul_inv_cancel (by grind)
     have he:(1+C)*d=eps:=by unfold d;grind
     unfold Bound at *
     exact ⟨B,hB,by grind⟩
   constructor
   · apply order_from_close
     intro eps heps
     obtain ⟨B,hB,hnear⟩:=hClose eps heps
     have h1:=(hB.2 u).1
     unfold Bound at hnear
     grind
   · apply order_from_close
     intro eps heps
     obtain ⟨B,hB,hnear⟩:=hClose eps heps
     have h1:=(hB.2 u).2
     unfold Bound at hnear
     grind

-- Generic finite-dimensional closed-bounded compact minimum for the
-- continuous squared-positive-part trace functional.
def CompactTraceMin (n:Nat):Prop:=
 ∀(E:Matrix (K:=K) n→Prop)(X Y:Matrix (K:=K) n),
 (∃A,E A)→(∃B,0≤B∧∀A,E A→∀i j,Bound B (A i j))→MatClosed E→
 ∃A,E A∧∀B,E B→distNegative (tracePair X A) (tracePair Y A)≤
                                      distNegative (tracePair X B) (tracePair Y B)

theorem common_matrix_from_compact {n:Nat}(F:Matrix (K:=K) n→K)(X Y:Matrix (K:=K) n)(lam Lam:K)
 (hl:0<lam)(hL:lam≤Lam)
 (hCompact:CompactTraceMin (K:=K) n)
 (hX:F (matScale (-1) X)≤0)(hY:0≤F Y)
 (hHom:∀k,0≤k→F (matScale k Y)=k*F Y)
 (hH1:∀M N,PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
 (hSpectral:∀N:Matrix (K:=K) n,∃P Q A,PSD P∧PSD Q∧N=matSub P Q∧Elliptic lam Lam A∧
    tracePair N A=lam*tr P-Lam*tr Q):
 ∃A,Elliptic lam Lam A∧tracePair X A≤0∧tracePair Y A≤0:=by
 obtain ⟨P,Q,A,hP,hQ,hN,hA,hTr⟩:=hSpectral X
 let E:=fun A:Matrix (K:=K) n=>Elliptic lam Lam A
 have hne:∃A,E A:=⟨A,hA⟩
 have hBound:∃B,0≤B∧∀A,E A→∀i j,Bound B (A i j):=⟨Lam,by grind,fun A hA=>elliptic_entries lam Lam hl hL A hA⟩
 have hMin:=hCompact E X Y hne hBound (elliptic_closed lam Lam)
 obtain ⟨M,hM,hLower⟩:=trace_lower_elliptic X lam Lam hl hL
 exact common_elliptic_matrix F X Y lam Lam M hM hLower hMin hX hY hHom hH1 hSpectral
end SmartCommonTrace
#print axioms SmartCommonTrace.pos_nonneg
#print axioms SmartCommonTrace.pos_sq_self
#print axioms SmartCommonTrace.pos_zero_iff
#print axioms SmartCommonTrace.pos_sq_upper
#print axioms SmartCommonTrace.simultaneous_nonpositive
#print axioms SmartCommonTrace.trace_add
#print axioms SmartCommonTrace.trace_scale_left
#print axioms SmartCommonTrace.common_trace_slopes

#print axioms SmartCommonTrace.trace_pair_symm
#print axioms SmartCommonTrace.trace_add_right
#print axioms SmartCommonTrace.trace_image_convex
#print axioms SmartCommonTrace.elliptic_convex
#print axioms SmartCommonTrace.pucci_from_ellipticity
#print axioms SmartCommonTrace.common_elliptic_matrix

#print axioms SmartCommonTrace.bilin_basis_pair
#print axioms SmartCommonTrace.elliptic_psd
#print axioms SmartCommonTrace.elliptic_entries
#print axioms SmartCommonTrace.matrix_entry_bound
#print axioms SmartCommonTrace.trace_lower_elliptic

#print axioms SmartCommonTrace.order_from_close
#print axioms SmartCommonTrace.bilin_matrix_close
#print axioms SmartCommonTrace.elliptic_closed
#print axioms SmartCommonTrace.common_matrix_from_compact
