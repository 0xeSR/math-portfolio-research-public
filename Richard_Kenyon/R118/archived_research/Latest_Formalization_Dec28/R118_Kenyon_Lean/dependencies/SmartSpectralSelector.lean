import SmartCompactSequence
namespace SmartSpectralSelector
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartTraceCompensation SmartCILError SmartOrthoComplement SmartCompactSequence SmartCILAssembly
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def diagMatrix {n m:Nat}(e:Fin m→V (K:=K) n)(d:V (K:=K) m):Matrix (K:=K) n:=
 fun i j=>sumV (fun k=>d k*(e k i*e k j))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem diag_form {n m:Nat}(e:Fin m→V (K:=K) n)(d:V (K:=K) m)(u v:V (K:=K) n):
 bilin (diagMatrix e d) u v=sumV (fun k=>d k*(dot (e k) u*dot (e k) v)):=by
 rw[bilin_expansion]
 unfold diagMatrix
 have h:(fun i:Fin n=>sumV (fun j:Fin n=>u i*sumV (fun k=>d k*(e k i*e k j))*v j))=
    (fun i=>sumV (fun j:Fin n=>sumV (fun k=>u i*(d k*(e k i*e k j))*v j))):=by
   funext i;congr 1;funext j
   have hh:(fun k:Fin m=>u i*(d k*(e k i*e k j))*v j)=(fun k=>(u i*v j)*(d k*(e k i*e k j))):=by funext k;grind
   rw[hh,sum_scale];grind
 rw[h]
 have h2:(fun i:Fin n=>sumV (fun j:Fin n=>sumV (fun k=>u i*(d k*(e k i*e k j))*v j)))=
    (fun i=>sumV (fun k=>sumV (fun j:Fin n=>u i*(d k*(e k i*e k j))*v j))):=by funext i;rw[sum_comm]
 rw[h2,sum_comm]
 congr 1;funext k
 rw[←outer_form (e k) (e k) u v,bilin_expansion]
 have hh:(fun i:Fin n=>sumV (fun j:Fin n=>u i*(d k*(e k i*e k j))*v j))=
    (fun i=>d k*sumV (fun j:Fin n=>u i*outer (e k) (e k) i j*v j)):=by
   funext i;rw[←sum_scale];congr 1;funext j;unfold outer;grind
 rw[hh,sum_scale]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem diag_symm {n m:Nat}(e:Fin m→V (K:=K) n)(d:V (K:=K) m):Symmetric (diagMatrix e d):=by
 intro i j;unfold diagMatrix;congr 1;funext k;grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem diag_trace {n m:Nat}(e:Fin m→V (K:=K) n)(d:V (K:=K) m)(hE:Orthonormal e):
 tr (diagMatrix e d)=sumV d:=by
 unfold tr diagMatrix
 rw[sum_comm]
 have h:(fun k:Fin m=>sumV (fun i:Fin n=>d k*(e k i*e k i)))=d:=by
   funext k;rw[sum_scale]
   change d k*dot (e k) (e k)=d k
   rw[hE k k,if_pos rfl];grind
 rw[h]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem diag_trace_pair {n m:Nat}(e:Fin m→V (K:=K) n)(d:V (K:=K) m)(A:Matrix (K:=K) n):
 tracePair (diagMatrix e d) A=sumV (fun k=>d k*bilin A (e k) (e k)):=by
 unfold tracePair diagMatrix
 have h:(fun i:Fin n=>sumV (fun j:Fin n=>sumV (fun k=>d k*(e k i*e k j))*A i j))=
   (fun i=>sumV (fun j:Fin n=>sumV (fun k=>d k*(e k i*e k j)*A i j))):=by
   funext i;congr 1;funext j
   have he:(fun k:Fin m=>d k*(e k i*e k j)*A i j)=(fun k=>A i j*(d k*(e k i*e k j))):=by funext k;grind
   rw[he,sum_scale];grind
 rw[h]
 have h2:(fun i:Fin n=>sumV (fun j:Fin n=>sumV (fun k=>d k*(e k i*e k j)*A i j)))=
   (fun i=>sumV (fun k=>sumV (fun j:Fin n=>d k*(e k i*e k j)*A i j))):=by
   funext i;rw[sum_comm]
 rw[h2,sum_comm]
 congr 1;funext k
 rw[bilin_expansion]
 have hh:(fun i:Fin n=>sumV (fun j:Fin n=>d k*(e k i*e k j)*A i j))=
    (fun i=>d k*sumV (fun j:Fin n=>e k i*A i j*e k j)):=by
   funext i;rw[←sum_scale];congr 1;funext j;grind
 rw[hh,sum_scale]

theorem diag_psd {n m:Nat}(e:Fin m→V (K:=K) n)(d:V (K:=K) m)(h:∀k,0≤d k):
 PSD (diagMatrix e d):=by
 constructor
 · exact diag_symm e d
 · intro u
   rw[diag_form]
   exact sum_nonnegative _ (fun i=>OrderedRing.mul_nonneg (h i) (square_nonnegative _))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem parseval {n m:Nat}(e:Fin m→V (K:=K) n)(hE:Orthonormal e)
 (hSpan:∀u,u=synthesis e (fun i=>dot (e i) u))(u:V (K:=K) n):
 sumV (fun i=>dot (e i) u*dot (e i) u)=dot u u:=by
 have h:=synth_dot e hE (fun i=>dot (e i) u) (fun i=>dot (e i) u)
 rw[←hSpan u] at h
 exact h.symm

theorem diag_elliptic {n m:Nat}(e:Fin m→V (K:=K) n)(d:V (K:=K) m)
 (hE:Orthonormal e)(hSpan:∀u,u=synthesis e (fun i=>dot (e i) u))
 (lam Lam:K)(hd:∀i,lam≤d i∧d i≤Lam):Elliptic lam Lam (diagMatrix e d):=by
 constructor
 · exact diag_symm e d
 · intro u
   have hl:=sum_le (fun i=>lam*(dot (e i) u*dot (e i) u)) (fun i=>d i*(dot (e i) u*dot (e i) u))
      (fun i=>OrderedRing.mul_le_mul_of_nonneg_right (hd i).1 (square_nonnegative _))
   have hu:=sum_le (fun i=>d i*(dot (e i) u*dot (e i) u)) (fun i=>Lam*(dot (e i) u*dot (e i) u))
      (fun i=>OrderedRing.mul_le_mul_of_nonneg_right (hd i).2 (square_nonnegative _))
   rw[sum_scale,parseval e hE hSpan] at hl hu
   rw[diag_form]
   exact ⟨hl,hu⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem diag_on_basis {n m:Nat}(e:Fin m→V (K:=K) n)(d:V (K:=K) m)(hE:Orthonormal e)(i:Fin m):
 bilin (diagMatrix e d) (e i) (e i)=d i:=by
 rw[diag_form]
 rw[sum_single _ i (fun j hj=>by rw[hE j i,if_neg hj];grind)]
 rw[hE i i,if_pos rfl]
 grind

theorem selector_from_diagonal {n:Nat}(N:Matrix (K:=K) n)(e:Fin n→V (K:=K) n)(d:V (K:=K) n)
 (hE:Orthonormal e)(hSpan:∀u,u=synthesis e (fun i=>dot (e i) u))(hN:N=diagMatrix e d)
 (lam Lam:K)(hL:lam≤Lam):
 ∃P Q A,PSD P∧PSD Q∧N=matSub P Q∧Elliptic lam Lam A∧tracePair N A=lam*tr P-Lam*tr Q:=by
 let p:V (K:=K) n:=fun i=>@ite K (0≤d i) (Classical.propDecidable _) (d i) 0
 let q:V (K:=K) n:=fun i=>@ite K (0≤d i) (Classical.propDecidable _) 0 (-d i)
 let a:V (K:=K) n:=fun i=>@ite K (0≤d i) (Classical.propDecidable _) lam Lam
 have hp:∀i,0≤p i:=by intro i;unfold p;split <;> grind
 have hq:∀i,0≤q i:=by intro i;unfold q;split <;> grind
 have ha:∀i,lam≤a i∧a i≤Lam:=by intro i;unfold a;split <;> grind
 have hD:∀i,d i=p i-q i:=by intro i;unfold p q;split <;> grind
 have hDA:∀i,d i*a i=lam*p i-Lam*q i:=by intro i;unfold p q a;split <;> grind
 refine ⟨diagMatrix e p,diagMatrix e q,diagMatrix e a,diag_psd e p hp,diag_psd e q hq,?_,diag_elliptic e a hE hSpan lam Lam ha,?_⟩
 · rw[hN]
   funext i j
   unfold matSub diagMatrix
   have he:(fun k=>d k*(e k i*e k j))=(fun k=>p k*(e k i*e k j)+(-1:K)*(q k*(e k i*e k j))):=by
     funext k;rw[hD k];grind
   rw[he,sum_add,sum_scale]
   grind
 · rw[hN,diag_trace_pair,diag_trace e p hE,diag_trace e q hE]
   have he:(fun i=>d i*bilin (diagMatrix e a) (e i) (e i))=(fun i=>d i*a i):=by funext i;rw[diag_on_basis e a hE i]
   rw[he]
   have he2:(fun i=>d i*a i)=(fun i=>lam*p i+(-Lam)*q i):=by funext i;rw[hDA i];grind
   rw[he2,sum_add,sum_scale,sum_scale]
   grind

def RayleighMax :Prop:=∀n:Nat,∀N:Matrix (K:=K) (n+1),Symmetric N→
 ∃u:V (K:=K) (n+1),dot u u=1∧∀v,dot v v=1→bilin N v v≤bilin N u u

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilin_sub_right {n:Nat}(N:Matrix (K:=K) n)(u v w:V (K:=K) n):
 bilin N u (sub v w)=bilin N u v-bilin N u w:=by
 have he:sub v w=addV v (scale (-1) w):=by funext i;unfold sub addV scale;grind
 rw[he,bilin_add_right,bilin_scale_right];grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilin_sub_left {n:Nat}(N:Matrix (K:=K) n)(u v w:V (K:=K) n):
 bilin N (sub u v) w=bilin N u w-bilin N v w:=by
 have he:sub u v=addV u (scale (-1) v):=by funext i;unfold sub addV scale;grind
 rw[he,bilin_add_left,bilin_scale_left];grind

theorem normalize_bound {n:Nat}(N:Matrix (K:=K) n)(u:V (K:=K) n)
 (h:∀v,dot v v=1→bilin N v v≤bilin N u u)(roots:SmartCovarianceRealization.RootExists (K:=K))(v:V (K:=K) n):
 bilin N v v≤bilin N u u*dot v v:=by
 by_cases hv:0<dot v v
 · obtain ⟨r,hr,hr2⟩:=root_positive roots (dot v v) hv
   have hrC:r*r⁻¹=1:=Field.mul_inv_cancel (by grind)
   have hunit:dot (scale r⁻¹ v) (scale r⁻¹ v)=1:=by rw[dot_scale_left,dot_scale,←hr2];grind
   have h1:=h (scale r⁻¹ v) hunit
   rw[bilin_scale_left,bilin_scale_right] at h1
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 (square_nonnegative r)
   have he:r*r*(r⁻¹*(r⁻¹*bilin N v v))=bilin N v v:=by
     calc
       _=(r*r⁻¹)*(r*r⁻¹)*bilin N v v:=by grind
       _=_:=by rw[hrC];grind
   rw[he,hr2] at h2
   grind
 · have hz:=dot_self_zero v (by grind)
   rw[hz]
   have h0:bilin N zeroV zeroV=0:=by unfold bilin;rw[zero_dot_left]
   rw[h0,zero_dot_left]
   grind

theorem polynomial_cross_zero (b C:K)(h:∀t,2*t*b+t*t*C≤0):b=0:=by
 obtain ⟨R,hR,hBound⟩:=scalar_bound_exists C
 let t:=b*(1+R)⁻¹
 have hi:0<(1+R)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hcan:(1+R)*(1+R)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h1:=h t
 have ht: (1+R)*t=b:=by unfold t;grind
 have h2:2*t*b+t*t*C=(2*(1+R)+C)*(t*t):=by grind
 rw[h2] at h1
 have hpos:0<2*(1+R)+C:=by unfold Bound at hBound;grind
 by_cases hb:b=0
 · exact hb
 · exfalso
   have htn:t≠0:=by intro hz;rw[hz] at ht;grind
   have htp:0<t*t:=by
     have h0:=square_nonnegative t
     by_cases hh:t*t=0
     · have hq:t=0:=by grind
       exact False.elim (htn hq)
     · grind
   have h3:=OrderedRing.mul_pos hpos htp
   grind

theorem rayleigh_eigen {n:Nat}(N:Matrix (K:=K) n)(hN:Symmetric N)
 (u:V (K:=K) n)(hu:dot u u=1)(h:∀v,dot v v=1→bilin N v v≤bilin N u u)
 (roots:SmartCovarianceRealization.RootExists (K:=K)):
 ∀w,bilin N u w=bilin N u u*dot u w:=by
 have hCross:∀v,dot u v=0→bilin N u v=0:=by
   intro v hv
   apply polynomial_cross_zero (bilin N u v) (bilin N v v-bilin N u u*dot v v)
   intro t
   have h1:=normalize_bound N u h roots (addV u (scale t v))
   rw[bilin_add_left,bilin_add_right,bilin_add_right,bilin_scale_left,bilin_scale_left,
        bilin_scale_right,bilin_scale_right, bilin_symm N hN v u] at h1
   rw[dot_add_left,dot_add_right,dot_add_right,dot_scale_left,dot_scale_left,dot_scale,dot_scale,dot_symm v u,hu,hv] at h1
   grind
 intro w
 let v:=sub w (scale (dot u w) u)
 have hv:dot u v=0:=by unfold v;rw[dot_sub,dot_scale,hu];grind
 have h1:=hCross v hv
 unfold v at h1
 rw[bilin_sub_right,bilin_scale_right] at h1
 grind

theorem unit_complement {n:Nat}(u:V (K:=K) (n+1))(hu:dot u u=1):
 ∃e:Fin n→V (K:=K) (n+1),Orthonormal e∧(∀i,dot (e i) u=0)∧
 ∀z,dot u z=0→(∀i,dot (e i) z=0)→z=zeroV:=by
 let b:V (K:=K) (n+1):=basis (Fin.last n)
 have hb:dot b b=1:=by unfold b;rw[basis_orthogonal,if_pos rfl]
 obtain ⟨T,hT,hI,huT,_⟩:=unit_reflection u b hu hb
 have hbT:T b=u:=by rw[←huT,hI]
 let e:Fin n→V (K:=K) (n+1):=fun i=>T (basis i.castSucc)
 have hE:Orthonormal e:=by
   intro i j
   unfold e
   rw[hT,basis_orthogonal]
   by_cases h:i=j
   · subst j;simp
   · have hn:i.castSucc≠j.castSucc:=by intro he;apply h;apply Fin.ext;exact congrArg (fun k:Fin (n+1)=>k.val) he
     rw[if_neg h,if_neg hn]
 have hPerp:∀i,dot (e i) u=0:=by
   intro i
   unfold e;rw[←hbT,hT]
   unfold b
   rw[basis_orthogonal,if_neg]
   intro he
   have hh:=congrArg Fin.val he
   have hi:=i.isLt
   simp at hh
   omega
 refine ⟨e,hE,hPerp,?_⟩
 intro z hzu hze
 have hzAll:∀j:Fin (n+1),dot (T (basis j)) z=0:=by
   intro j
   refine Fin.lastCases (motive:=fun j=>dot (T (basis j)) z=0) ?_ ?_ j
   · change dot (T b) z=0;rw[hbT,hzu]
   · intro i;exact hze i
 have hzT:T z=zeroV:=by
   funext j
   have h:=hT (T (basis j)) z
   rw[hI,hzAll j,dot_symm (basis j) (T z),dot_basis] at h
   exact h
 have h:=hT z z
 rw[hzT,zero_dot_left] at h
 exact dot_self_zero z (by grind)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem span_zero {n m:Nat}(e:Fin m→V (K:=K) n)
 (hSpan:∀u,u=synthesis e (fun i=>dot (e i) u))(z:V (K:=K) n)
 (h:∀i,dot (e i) z=0):z=zeroV:=by
 have h1:=hSpan z
 funext j
 have hj:=congrFun h1 j
 unfold synthesis at hj
 have he:(fun i:Fin m=>dot (e i) z*e i j)=(fun _=>0):=by funext i;rw[h i];grind
 rw[he,sum_zero] at hj
 exact hj

theorem full_lift {n:Nat}(u:V (K:=K) (n+1))(hu:dot u u=1)
 (e:Fin n→V (K:=K) (n+1))(hE:Orthonormal e)(hPerp:∀i,dot (e i) u=0)
 (hZero:∀z,dot u z=0→(∀i,dot (e i) z=0)→z=zeroV)
 (a:Fin n→V (K:=K) n)(hA:Orthonormal a)(hSpan:∀v,v=synthesis a (fun i=>dot (a i) v)):
 let E:Fin (n+1)→V (K:=K) (n+1):=Fin.lastCases u (fun i=>synthesis e (a i))
 Orthonormal E∧∀v,v=synthesis E (fun i=>dot (E i) v):=by
 dsimp only
 let E:Fin (n+1)→V (K:=K) (n+1):=Fin.lastCases u (fun i=>synthesis e (a i))
 have huPerp:∀i,dot u (synthesis e (a i))=0:=by
   intro i
   rw[dot_synthesis]
   have h:(fun j:Fin n=>a i j*dot u (e j))=(fun _=>0):=by funext j;rw[dot_symm u (e j),hPerp j];grind
   rw[h,sum_zero]
 have hEO:Orthonormal E:=by
   intro i j
   refine Fin.lastCases (motive:=fun i=>dot (E i) (E j)=if i=j then 1 else 0) ?_ ?_ i
   · refine Fin.lastCases (motive:=fun j=>dot (E (Fin.last n)) (E j)=if Fin.last n=j then 1 else 0) ?_ ?_ j
     · unfold E;rw[Fin.lastCases_last,if_pos rfl,hu]
     · intro j;unfold E;rw[Fin.lastCases_last,Fin.lastCases_castSucc,huPerp,if_neg]
       intro he;have hh:=congrArg Fin.val he;have hj:=j.isLt;simp at hh;omega
   · intro i
     refine Fin.lastCases (motive:=fun j=>dot (E i.castSucc) (E j)=if i.castSucc=j then 1 else 0) ?_ ?_ j
     · unfold E;rw[Fin.lastCases_castSucc,Fin.lastCases_last,dot_symm (synthesis e (a i)) u,huPerp,if_neg]
       intro he;have hh:=congrArg Fin.val he;have hi:=i.isLt;simp at hh;omega
     · intro j
       unfold E;rw[Fin.lastCases_castSucc,Fin.lastCases_castSucc,synth_dot e hE,hA i j]
       by_cases h:i=j
       · subst j;simp
       · have hn:i.castSucc≠j.castSucc:=by intro he;apply h;apply Fin.ext;exact congrArg (fun k:Fin (n+1)=>k.val) he
         rw[if_neg h,if_neg hn]
 refine ⟨hEO,?_⟩
 intro v
 let w:=synthesis E (fun i=>dot (E i) v)
 let z:=sub v w
 have hz:∀i,dot (E i) z=0:=by
   intro i
   unfold z w
   rw[dot_sub,synth_coeff E hEO];grind
 have hzu:dot u z=0:=by
   have hh:=hz (Fin.last n)
   unfold E at hh
   rwa[Fin.lastCases_last] at hh
 let c:V (K:=K) n:=fun i=>dot (e i) z
 have hc:∀i,dot (a i) c=0:=by
   intro i
   have h:=hz i.castSucc
   unfold E at h
   rw[Fin.lastCases_castSucc,dot_symm (synthesis e (a i)) z,dot_synthesis] at h
   have he:(fun j:Fin n=>a i j*dot z (e j))=(fun j=>a i j*c j):=by funext j;unfold c;rw[dot_symm z (e j)]
   rw[he] at h
   exact h
 have hc0:=span_zero a hSpan c hc
 have hz0:=hZero z hzu (fun i=>congrFun hc0 i)
 change v=w
 funext i
 have h:=congrFun hz0 i
 unfold z sub zeroV at h
 grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilin_synth_left {n m:Nat}(N:Matrix (K:=K) n)(e:Fin m→V (K:=K) n)(a:V (K:=K) m)(v:V (K:=K) n):
 bilin N (synthesis e a) v=sumV (fun i=>a i*bilin N (e i) v):=by
 unfold bilin
 rw[dot_symm (synthesis e a) (mv N v),dot_synthesis]
 congr 1;funext i;rw[dot_symm (mv N v) (e i)]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilin_synth_matrix {n m:Nat}(N:Matrix (K:=K) n)(hN:Symmetric N)
 (e:Fin m→V (K:=K) n)(a b:V (K:=K) m):
 bilin N (synthesis e a) (synthesis e b)=bilin (fun i j=>bilin N (e i) (e j)) a b:=by
 rw[bilin_synth_left,bilin_expansion]
 congr 1;funext i
 rw[bilin_symm N hN (e i) (synthesis e b),bilin_synth_left,←sum_scale]
 congr 1;funext j
 rw[bilin_symm N hN (e j) (e i)]
 grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem diag_basis_pair {n m:Nat}(e:Fin m→V (K:=K) n)(d:V (K:=K) m)(hE:Orthonormal e)(i j:Fin m):
 bilin (diagMatrix e d) (e i) (e j)=if i=j then d i else 0:=by
 rw[diag_form]
 rw[sum_single _ i (fun k hk=>by rw[hE k i,if_neg hk];grind)]
 rw[hE i i,if_pos rfl,hE i j]
 by_cases h:i=j
 · rw[if_pos h,if_pos h];grind
 · rw[if_neg h,if_neg h];grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem matrix_from_basis {n m:Nat}(N D:Matrix (K:=K) n)(hN:Symmetric N)(hD:Symmetric D)
 (e:Fin m→V (K:=K) n)(hSpan:∀u,u=synthesis e (fun i=>dot (e i) u))
 (he:∀i j,bilin N (e i) (e j)=bilin D (e i) (e j)):N=D:=by
 funext i j
 have hmat:(fun a b=>bilin N (e a) (e b))=(fun a b=>bilin D (e a) (e b)):=by funext a b;exact he a b
 have h1:=bilin_synth_matrix N hN e (fun k=>dot (e k) (basis i)) (fun k=>dot (e k) (basis j))
 have h2:=bilin_synth_matrix D hD e (fun k=>dot (e k) (basis i)) (fun k=>dot (e k) (basis j))
 rw[←hSpan (basis i),←hSpan (basis j),bilin_basis_pair,hmat] at h1
 rw[←hSpan (basis i),←hSpan (basis j),bilin_basis_pair] at h2
 rw[h1,h2]

theorem symmetric_diagonalization {n:Nat}(N:Matrix (K:=K) n)(hN:Symmetric N)
 (roots:SmartCovarianceRealization.RootExists (K:=K))(ray:RayleighMax (K:=K)):
 ∃e:Fin n→V (K:=K) n,∃d:V (K:=K) n,Orthonormal e∧(∀u,u=synthesis e (fun i=>dot (e i) u))∧N=diagMatrix e d:=by
 induction n with
 |zero=>
   refine ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,?_,?_,?_⟩
   · intro i;exact Fin.elim0 i
   · intro u;funext i;exact Fin.elim0 i
   · funext i;exact Fin.elim0 i
 |succ n ih=>
   obtain ⟨u,hu,hMax⟩:=ray n N hN
   have hEigen:=rayleigh_eigen N hN u hu hMax roots
   obtain ⟨e,hE,hPerp,hZero⟩:=unit_complement u hu
   let B:Matrix (K:=K) n:=fun i j=>bilin N (e i) (e j)
   have hB:Symmetric B:=by intro i j;exact bilin_symm N hN (e i) (e j)
   obtain ⟨a,d,hA,hSpan,hBD⟩:=ih B hB
   let E:Fin (n+1)→V (K:=K) (n+1):=Fin.lastCases u (fun i=>synthesis e (a i))
   let D:V (K:=K) (n+1):=Fin.lastCases (bilin N u u) d
   obtain ⟨hEO,hESpan⟩:=full_lift u hu e hE hPerp hZero a hA hSpan
   change Orthonormal E at hEO
   change ∀v,v=synthesis E (fun i=>dot (E i) v) at hESpan
   refine ⟨E,D,hEO,hESpan,?_⟩
   apply matrix_from_basis N (diagMatrix E D) hN (diag_symm E D) E hESpan
   have hCross:∀i,bilin N u (synthesis e (a i))=0:=by
     intro i
     rw[hEigen,dot_synthesis]
     have h:(fun j:Fin n=>a i j*dot u (e j))=(fun _=>0):=by funext j;rw[dot_symm u (e j),hPerp j];grind
     rw[h,sum_zero];grind
   intro i j
   rw[diag_basis_pair E D hEO]
   refine Fin.lastCases (motive:=fun i=>bilin N (E i) (E j)=if i=j then D i else 0) ?_ ?_ i
   · refine Fin.lastCases (motive:=fun j=>bilin N (E (Fin.last n)) (E j)=if Fin.last n=j then D (Fin.last n) else 0) ?_ ?_ j
     · unfold E D;rw[Fin.lastCases_last,Fin.lastCases_last,if_pos rfl]
     · intro j;unfold E;rw[Fin.lastCases_last,Fin.lastCases_castSucc,hCross,if_neg]
       intro he;have hh:=congrArg Fin.val he;have hj:=j.isLt;simp at hh;omega
   · intro i
     refine Fin.lastCases (motive:=fun j=>bilin N (E i.castSucc) (E j)=if i.castSucc=j then D i.castSucc else 0) ?_ ?_ j
     · unfold E;rw[Fin.lastCases_castSucc,Fin.lastCases_last,bilin_symm N hN (synthesis e (a i)) u,hCross,if_neg]
       intro he;have hh:=congrArg Fin.val he;have hi:=i.isLt;simp at hh;omega
     · intro j
       unfold E
       rw[Fin.lastCases_castSucc,Fin.lastCases_castSucc,bilin_synth_matrix N hN]
       change bilin B (a i) (a j)=if i.castSucc=j.castSucc then D i.castSucc else 0
       rw[hBD,diag_basis_pair a d hA]
       unfold D
       rw[Fin.lastCases_castSucc]
       by_cases h:i=j
       · subst j;simp
       · have hn:i.castSucc≠j.castSucc:=by intro he;apply h;apply Fin.ext;exact congrArg (fun k:Fin (n+1)=>k.val) he
         rw[if_neg h,if_neg hn]

theorem symmetric_spectral_selector {n:Nat}(N:Matrix (K:=K) n)(hN:Symmetric N)
 (roots:SmartCovarianceRealization.RootExists (K:=K))(ray:RayleighMax (K:=K))(lam Lam:K)(hL:lam≤Lam):
 ∃P Q A,PSD P∧PSD Q∧N=matSub P Q∧Elliptic lam Lam A∧tracePair N A=lam*tr P-Lam*tr Q:=by
 obtain ⟨e,d,hE,hSpan,hD⟩:=symmetric_diagonalization N hN roots ray
 exact selector_from_diagonal N e d hE hSpan hD lam Lam hL

end SmartSpectralSelector
#print axioms SmartSpectralSelector.diag_form
#print axioms SmartSpectralSelector.diag_symm
#print axioms SmartSpectralSelector.diag_trace
#print axioms SmartSpectralSelector.diag_trace_pair
#print axioms SmartSpectralSelector.diag_psd
#print axioms SmartSpectralSelector.parseval
#print axioms SmartSpectralSelector.diag_elliptic
#print axioms SmartSpectralSelector.diag_on_basis
#print axioms SmartSpectralSelector.selector_from_diagonal

#print axioms SmartSpectralSelector.bilin_sub_right
#print axioms SmartSpectralSelector.bilin_sub_left
#print axioms SmartSpectralSelector.normalize_bound
#print axioms SmartSpectralSelector.polynomial_cross_zero
#print axioms SmartSpectralSelector.rayleigh_eigen

#print axioms SmartSpectralSelector.unit_complement
#print axioms SmartSpectralSelector.span_zero
#print axioms SmartSpectralSelector.full_lift
#print axioms SmartSpectralSelector.bilin_synth_left
#print axioms SmartSpectralSelector.bilin_synth_matrix
#print axioms SmartSpectralSelector.diag_basis_pair
#print axioms SmartSpectralSelector.matrix_from_basis

#print axioms SmartSpectralSelector.symmetric_diagonalization
#print axioms SmartSpectralSelector.symmetric_spectral_selector
