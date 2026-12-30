import SmartMatrixLimit
namespace SmartCILError
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartTraceCompensation SmartMatrixLimit
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def frobSq {n:Nat}(D:Matrix (K:=K) n):K:=sumV (fun i=>dot (D i) (D i))
def rowBlockError {n:Nat}(D E:Matrix (K:=K) n)(u v:V (K:=K) n):K:=
 sumV (fun i=>(dot (D i) u+dot (E i) v)*(dot (D i) u+dot (E i) v))
def blockError {n:Nat}(D E F G:Matrix (K:=K) n)(u v:V (K:=K) n):K:=
 rowBlockError D E u v+rowBlockError F G u v

theorem mean_rowBlock_bound {n m:Nat}(D E A:Matrix (K:=K) n)(lam Lam t:K)
 (hA:Elliptic lam Lam A)(w:V (K:=K) m)(hw:∀i,0≤w i)(U Vv:Fin m→V (K:=K) n)
 (hU:∀i j,mean w (fun ω=>U ω i*U ω j)=A i j)
 (hV:∀i j,mean w (fun ω=>Vv ω i*Vv ω j)=t*t*A i j):
 mean w (fun ω=>rowBlockError D E (U ω) (Vv ω))≤2*Lam*(frobSq D+t*t*frobSq E):=by
 unfold rowBlockError
 rw[mean_sum]
 have hPoint:∀i:Fin n,mean w (fun ω=>(dot (D i) (U ω)+dot (E i) (Vv ω))*(dot (D i) (U ω)+dot (E i) (Vv ω)))≤
   2*Lam*(dot (D i) (D i)+t*t*dot (E i) (E i)):=by
   intro i
   let p:=D i
   let q:=E i
   have he:∀ω,(dot p (U ω)+dot q (Vv ω))*(dot p (U ω)+dot q (Vv ω))≤
     2*(dot p (U ω)*dot p (U ω)+dot q (Vv ω)*dot q (Vv ω)):=by
     intro ω
     have hh:=square_nonnegative (dot p (U ω)-dot q (Vv ω))
     grind
   have h:=mean_mono w _ _ hw he
   rw[mean_scale,mean_add,mean_bilinear w U U A hU p p,mean_bilinear w Vv Vv _ hV q q,bilin_mat_scale] at h
   have h1:bilin A p p≤Lam*dot p p:=(hA.2 p).2
   have h2:bilin A q q≤Lam*dot q q:=(hA.2 q).2
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left h2 (square_nonnegative t)
   have h4:bilin A p p+t*t*bilin A q q≤Lam*dot p p+t*t*(Lam*dot q q):=by grind
   have h5:=OrderedRing.mul_le_mul_of_nonneg_left h4 (show (0:K)≤2 by grind)
   change _≤2*Lam*(dot p p+t*t*dot q q)
   exact Std.le_trans h (by
      have heq:2*(Lam*dot p p+t*t*(Lam*dot q q))=2*Lam*(dot p p+t*t*dot q q):=by grind
      rwa[heq] at h5)
 have hu:=sum_le _ _ hPoint
 rw[sum_scale,sum_add,sum_scale] at hu
 exact hu

theorem mean_blockError_bound {n m:Nat}(D E F G A:Matrix (K:=K) n)(lam Lam t:K)
 (hA:Elliptic lam Lam A)(w:V (K:=K) m)(hw:∀i,0≤w i)(U Vv:Fin m→V (K:=K) n)
 (hU:∀i j,mean w (fun ω=>U ω i*U ω j)=A i j)
 (hV:∀i j,mean w (fun ω=>Vv ω i*Vv ω j)=t*t*A i j):
 mean w (fun ω=>blockError D E F G (U ω) (Vv ω))≤
 2*Lam*(frobSq D+frobSq F+t*t*(frobSq E+frobSq G)):=by
 unfold blockError
 rw[mean_add]
 have h1:=mean_rowBlock_bound D E A lam Lam t hA w hw U Vv hU hV
 have h2:=mean_rowBlock_bound F G A lam Lam t hA w hw U Vv hU hV
 grind

-- Standard CIL (M+epsilon M^2) block error has an explicit uniform bound.
theorem limiting_viscosity_pair_squared_error {n l:Nat}(x y:V (K:=K) n)(hW:0<gramW x y)
 (e:Fin l→V (K:=K) n)(hE:Orthonormal e)
 (hSpan:∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u))
 (As:Nat→Matrix (K:=K) n)(A:Matrix (K:=K) n)
 (hA:∀i j,Conv (fun k=>As k i j) (A i j))
 (lam Lam:K)(hEll:∀k,Elliptic lam Lam (As k))
 (D E F G:Matrix (K:=K) n)
 (t alpha beta r s:K)(hr:0<r)(hs:0<s)
 (rseq sseq eps:Nat→K)(hR0:∀k,0≤rseq k)(hS0:∀k,0≤sseq k)
 (hr2:r*r=bilin A (dualP x y) (dualP x y))(hs2:s*s=bilin A (dualQ x y) (dualQ x y))
 (hR2:∀k,rseq k*rseq k=bilin (As k) (dualP x y) (dualP x y))
 (hS2:∀k,sseq k*sseq k=bilin (As k) (dualQ x y) (dualQ x y))
 (hEps:Conv eps 0)(hEps0:∀k,0≤eps k)
 (hApprox:∀k,∃m:Nat,∃w:V (K:=K) m,∃U Vv:Fin m→V (K:=K) n,
    ∃X Y:Matrix (K:=K) n,
    (∀ω,0≤w ω)∧
    (∀ω,Hess x y (U ω) (Vv ω)≤bilin X (U ω) (U ω)+bilin Y (Vv ω) (Vv ω)+eps k*blockError D E F G (U ω) (Vv ω))∧
    (∀i j,mean w (fun ω=>U ω i*U ω j)=As k i j)∧
    (∀i j,mean w (fun ω=>Vv ω i*Vv ω j)=t*t*As k i j)∧
    (∀i j,mean w (fun ω=>U ω i*Vv ω j)=crossMatrix (As k) (dualP x y) (dualQ x y) t (rseq k) (sseq k) i j)∧
    tracePair X (As k)≤alpha*bilin (As k) (dualP x y) (dualP x y)∧
    tracePair Y (As k)≤beta*bilin (As k) (dualQ x y) (dualQ x y)):
 contraction x y e A (fun i j=>t*t*A i j) (crossMatrix A (dualP x y) (dualQ x y) t r s)
 ≤alpha*(r*r)+t*t*beta*(s*s):=by
 apply limiting_viscosity_pair x y hW e hE hSpan As A hA t alpha beta r s hr hs rseq sseq eps hR0 hS0 hr2 hs2 hR2 hS2 hEps hEps0
       (2*Lam*(frobSq D+frobSq F+t*t*(frobSq E+frobSq G)))
 intro k
 obtain ⟨m,w,U,Vv,X,Y,hw,hIshii,hU,hV,hUV,hX,hY⟩:=hApprox k
 exact ⟨m,w,U,Vv,X,Y,(fun ω=>blockError D E F G (U ω) (Vv ω)),hw,hIshii,hU,hV,hUV,hX,hY,
       mean_blockError_bound D E F G (As k) lam Lam t (hEll k) w hw U Vv hU hV⟩

def outer {n:Nat}(p q:V (K:=K) n):Matrix (K:=K) n:=fun i j=>p i*q j
def proj {n l:Nat}(e:Fin l→V (K:=K) n):Matrix (K:=K) n:=fun i j=>sumV (fun k=>e k i*e k j)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem outer_form {n:Nat}(p q u v:V (K:=K) n):
 bilin (outer p q) u v=dot p u*dot q v:=by
 rw[bilin_expansion]
 unfold outer dot
 have h:(fun i:Fin n=>sumV (fun j=>u i*(p i*q j)*v j))=
    (fun i=>u i*p i*sumV (fun j=>q j*v j)):=by
   funext i
   rw[←sum_scale]
   congr 1;funext j;grind
 rw[h]
 have h2:(fun i:Fin n=>u i*p i*sumV (fun j=>q j*v j))=
   (fun i=>sumV (fun j=>q j*v j)*(p i*u i)):=by funext i;grind
 rw[h2,sum_scale];grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem proj_form {n l:Nat}(e:Fin l→V (K:=K) n)(u v:V (K:=K) n):
 bilin (proj e) u v=sumV (fun k=>dot (e k) u*dot (e k) v):=by
 rw[bilin_expansion]
 unfold proj
 have h:(fun i:Fin n=>sumV (fun j:Fin n=>u i*sumV (fun k=>e k i*e k j)*v j))=
    (fun i=>sumV (fun j:Fin n=>sumV (fun k=>u i*(e k i*e k j)*v j))):=by
   funext i;congr 1;funext j
   have h1:(fun k:Fin l=>u i*(e k i*e k j)*v j)=(fun k=>(u i*v j)*(e k i*e k j)):=by funext k;grind
   rw[h1,sum_scale];grind
 rw[h]
 have h2:(fun i:Fin n=>sumV (fun j:Fin n=>sumV (fun k=>u i*(e k i*e k j)*v j)))=
    (fun i=>sumV (fun k=>sumV (fun j:Fin n=>u i*(e k i*e k j)*v j))):=by funext i;rw[sum_comm]
 rw[h2,sum_comm]
 congr 1;funext k
 rw[←outer_form (e k) (e k) u v,bilin_expansion]
 rfl

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem matrix_add_form {n:Nat}(A B:Matrix (K:=K) n)(u v:V (K:=K) n):
 bilin (matAdd A B) u v=bilin A u v+bilin B u v:=by
 rw[bilin_expansion,bilin_expansion,bilin_expansion]
 unfold matAdd
 have h:(fun i:Fin n=>sumV (fun j=>u i*(A i j+B i j)*v j))=
    (fun i=>sumV (fun j=>u i*A i j*v j)+sumV (fun j=>u i*B i j*v j)):=by
   funext i;rw[←sum_add]
   congr 1;funext j;grind
 rw[h,sum_add]

def wedgeD {n l:Nat}(x y:V (K:=K) n)(e:Fin l→V (K:=K) n):Matrix (K:=K) n:=
 matAdd (matScale (-1) (outer (dualP x y) (dualP x y))) (matScale (dot (dualP x y) (dualP x y)) (proj e))
def wedgeG {n l:Nat}(x y:V (K:=K) n)(e:Fin l→V (K:=K) n):Matrix (K:=K) n:=
 matAdd (matScale (-1) (outer (dualQ x y) (dualQ x y))) (matScale (dot (dualQ x y) (dualQ x y)) (proj e))
def wedgeE {n l:Nat}(x y:V (K:=K) n)(e:Fin l→V (K:=K) n):Matrix (K:=K) n:=
 matAdd (matScale (-1) (outer (dualQ x y) (dualP x y))) (matScale (-(dot x y)*(gramW x y)⁻¹) (proj e))
def wedgeF {n l:Nat}(x y:V (K:=K) n)(e:Fin l→V (K:=K) n):Matrix (K:=K) n:=fun i j=>wedgeE x y e j i

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem transpose_form {n:Nat}(A:Matrix (K:=K) n)(u v:V (K:=K) n):
 bilin (fun i j=>A j i) v u=bilin A u v:=by
 rw[bilin_expansion,bilin_expansion,sum_comm]
 congr 1;funext i;congr 1;funext j;grind

theorem actual_wedge_blocks {n l:Nat}(x y u v:V (K:=K) n)(hW:0<gramW x y)
 (e:Fin l→V (K:=K) n)(hE:Orthonormal e)
 (hSpan:∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u)):
 Hess x y u v=bilin (wedgeD x y e) u u+bilin (wedgeE x y e) u v+
    bilin (wedgeF x y e) v u+bilin (wedgeG x y e) v v:=by
 unfold Hess wedgeF
 rw[transpose_form (wedgeE x y e) u v]
 unfold wedgeD wedgeE wedgeG
 repeat rw[matrix_add_form]
 change _=bilin (fun i j=> -1*outer (dualP x y) (dualP x y) i j) u u+
   bilin (fun i j=>dot (dualP x y) (dualP x y)*proj e i j) u u+
   (bilin (fun i j=> -1*outer (dualQ x y) (dualP x y) i j) u v+
   bilin (fun i j=> -(dot x y)*(gramW x y)⁻¹*proj e i j) u v)+
   (bilin (fun i j=> -1*outer (dualQ x y) (dualP x y) i j) u v+
   bilin (fun i j=> -(dot x y)*(gramW x y)⁻¹*proj e i j) u v)+
   (bilin (fun i j=> -1*outer (dualQ x y) (dualQ x y) i j) v v+
   bilin (fun i j=>dot (dualQ x y) (dualQ x y)*proj e i j) v v)
 repeat rw[bilin_mat_scale]
 repeat rw[outer_form]
 repeat rw[proj_form]
 have hperp:∀a b, dot (perpPart x y a) (perpPart x y b)=
   sumV (fun i=>dot (e i) a*dot (e i) b):=by
   intro a b;rw[hSpan a,hSpan b,synth_dot e hE];rfl
 rw[←hperp u u,←hperp v v,←hperp u v]
 rw[actual_wedge_hessian x y u v hW]
 rw[(dual_norm_exact x y hW).1,(dual_norm_exact x y hW).2]
 grind

theorem limiting_viscosity_pair_actual_wedge {n l:Nat}(x y:V (K:=K) n)(hW:0<gramW x y)
 (e:Fin l→V (K:=K) n)(hE:Orthonormal e)
 (hSpan:∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u))
 (As:Nat→Matrix (K:=K) n)(A:Matrix (K:=K) n)
 (hA:∀i j,Conv (fun k=>As k i j) (A i j))
 (lam Lam:K)(hEll:∀k,Elliptic lam Lam (As k))
 (t alpha beta r s:K)(hr:0<r)(hs:0<s)
 (rseq sseq eps:Nat→K)(hR0:∀k,0≤rseq k)(hS0:∀k,0≤sseq k)
 (hr2:r*r=bilin A (dualP x y) (dualP x y))(hs2:s*s=bilin A (dualQ x y) (dualQ x y))
 (hR2:∀k,rseq k*rseq k=bilin (As k) (dualP x y) (dualP x y))
 (hS2:∀k,sseq k*sseq k=bilin (As k) (dualQ x y) (dualQ x y))
 (hEps:Conv eps 0)(hEps0:∀k,0≤eps k)
 (hApprox:∀k,∃m:Nat,∃w:V (K:=K) m,∃U Vv:Fin m→V (K:=K) n,
    ∃X Y:Matrix (K:=K) n,
    (∀ω,0≤w ω)∧
    (∀ω,Hess x y (U ω) (Vv ω)≤bilin X (U ω) (U ω)+bilin Y (Vv ω) (Vv ω)+eps k*blockError (wedgeD x y e) (wedgeE x y e) (wedgeF x y e) (wedgeG x y e) (U ω) (Vv ω))∧
    (∀i j,mean w (fun ω=>U ω i*U ω j)=As k i j)∧
    (∀i j,mean w (fun ω=>Vv ω i*Vv ω j)=t*t*As k i j)∧
    (∀i j,mean w (fun ω=>U ω i*Vv ω j)=crossMatrix (As k) (dualP x y) (dualQ x y) t (rseq k) (sseq k) i j)∧
    tracePair X (As k)≤alpha*bilin (As k) (dualP x y) (dualP x y)∧
    tracePair Y (As k)≤beta*bilin (As k) (dualQ x y) (dualQ x y)):
 contraction x y e A (fun i j=>t*t*A i j) (crossMatrix A (dualP x y) (dualQ x y) t r s)
 ≤alpha*(r*r)+t*t*beta*(s*s) :=by
 exact limiting_viscosity_pair_squared_error x y hW e hE hSpan As A hA lam Lam hEll
   (wedgeD x y e) (wedgeE x y e) (wedgeF x y e) (wedgeG x y e)
   t alpha beta r s hr hs rseq sseq eps hR0 hS0 hr2 hs2 hR2 hS2 hEps hEps0 hApprox

end SmartCILError
#print axioms SmartCILError.mean_rowBlock_bound
#print axioms SmartCILError.mean_blockError_bound

#print axioms SmartCILError.limiting_viscosity_pair_squared_error

#print axioms SmartCILError.outer_form
#print axioms SmartCILError.proj_form
#print axioms SmartCILError.matrix_add_form
#print axioms SmartCILError.transpose_form
#print axioms SmartCILError.actual_wedge_blocks

#print axioms SmartCILError.limiting_viscosity_pair_actual_wedge
