import SmartCovarianceRealization
namespace SmartOrthoComplement
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartTraceCompensation SmartCovarianceRealization
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_sub_left {n:Nat}(u v w:V (K:=K) n):dot (sub u v) w=dot u w-dot v w:=by
 rw[dot_symm,dot_sub,dot_symm w u,dot_symm w v]

def reflect {n:Nat}(z u:V (K:=K) n):V (K:=K) n:=
 sub u (scale (2*dot z u*(dot z z)⁻¹) z)

theorem reflect_dot {n:Nat}(z u v:V (K:=K) n)(hz:0<dot z z):
 dot (reflect z u) (reflect z v)=dot u v:=by
 have hc:dot z z*(dot z z)⁻¹=1:=Field.mul_inv_cancel (by grind)
 unfold reflect
 rw[dot_sub_left,dot_sub,dot_sub,dot_scale,dot_scale,dot_scale_left,dot_scale_left,dot_symm u z]
 grind

theorem reflect_involution {n:Nat}(z u:V (K:=K) n)(hz:0<dot z z):
 reflect z (reflect z u)=u:=by
 have hc:dot z z*(dot z z)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hd:dot z (reflect z u)= -dot z u:=by unfold reflect;rw[dot_sub,dot_scale];grind
 unfold reflect
 change sub (reflect z u) (scale (2*dot z (reflect z u)*(dot z z)⁻¹) z)=u
 rw[hd]
 funext i;unfold reflect sub scale;grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem reflect_fixed {n:Nat}(z u:V (K:=K) n)(hz:dot z u=0):
 reflect z u=u:=by
 unfold reflect;rw[hz]
 funext i;unfold sub scale;grind

theorem unit_reflection {n:Nat}(a b:V (K:=K) n)(ha:dot a a=1)(hb:dot b b=1):
 ∃T:V (K:=K) n→V (K:=K) n,
 (∀u v,dot (T u) (T v)=dot u v)∧(∀u,T (T u)=u)∧T a=b∧
 (∀u,dot a u=0→dot b u=0→T u=u):=by
 by_cases h:a=b
 · exact ⟨id,fun _ _=>rfl,fun _=>rfl,h,fun _ _ _=>rfl⟩
 · let z:=sub a b
   have hz:0<dot z z:=by
     by_cases hh:0<dot z z
     · exact hh
     · exfalso
       have hz0:=dot_self_zero z (by grind)
       apply h;funext i
       have hi:=congrFun hz0 i
       unfold z sub zeroV at hi
       grind
   refine ⟨reflect z,fun u v=>reflect_dot z u v hz,fun u=>reflect_involution z u hz,?_,?_⟩
   · have hzz:dot z z=2*dot z a:=by
       unfold z
       rw[dot_sub_left,dot_sub,dot_sub,dot_sub_left,ha,hb,dot_symm b a]
       grind
     have hc:dot z z*(dot z z)⁻¹=1:=Field.mul_inv_cancel (by grind)
     have hcoeff:2*dot z a*(dot z z)⁻¹=1:=by rw[←hzz,hc]
     unfold reflect
     rw[hcoeff]
     funext i;unfold z sub scale;grind
   · intro u h1 h2
     apply reflect_fixed
     unfold z;rw[dot_sub_left,h1,h2];grind

theorem normal_plane {n:Nat}(x y:V (K:=K) n)(hW:0<gramW x y)(roots:RootExists (K:=K)):
 ∃a b:V (K:=K) n,∃rx ry c:K,0<rx∧0<ry∧
 dot a a=1∧dot b b=1∧dot a b=0∧
 x=scale rx a∧y=addV (scale c a) (scale ry b):=by
 have hx:0<dot x x:=by
   by_cases h:0<dot x x
   · exact h
   · exfalso
     have hx0:=dot_self_zero x (by grind)
     rw[hx0] at hW
     unfold gramW at hW
     rw[zero_dot_left,zero_dot_left] at hW
     grind
 obtain ⟨rx,hrx,hrx2⟩:=roots (dot x x) (by grind)
 have hxp:0<rx:=by
   by_cases hh:rx=0
   · rw[hh] at hrx2;grind
   · grind
 have hxc:rx*rx⁻¹=1:=Field.mul_inv_cancel (by grind)
 let a:=scale rx⁻¹ x
 have haa:dot a a=1:=by
   unfold a;rw[dot_scale_left,dot_scale,←hrx2]
   grind
 let c:=dot a y
 let z:=sub y (scale c a)
 have haz:dot a z=0:=by
   unfold z c;rw[dot_sub,dot_scale,haa];grind
 have hzz:dot z z=dot y y-c*c:=by
   unfold z
   rw[dot_sub_left,dot_sub,dot_sub,dot_scale y a c,dot_scale_left a y c,dot_scale_left a (scale c a) c,dot_scale a a c,haa,dot_symm y a]
   unfold c
   grind
 have hc:c=rx⁻¹*dot x y:=by unfold c a;rw[dot_scale_left]
 have he:dot x x*dot z z=gramW x y:=by
   rw[hzz,hc]
   unfold gramW
   rw[←hrx2]
   grind
 have hz:0<dot z z:=by
   by_cases h:0<dot z z
   · exact h
   · exfalso
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left (show dot z z≤0 by grind) (show 0≤dot x x by grind)
     grind
 obtain ⟨ry,hry,hry2⟩:=roots (dot z z) (by grind)
 have hyp:0<ry:=by
   by_cases hh:ry=0
   · rw[hh] at hry2;grind
   · grind
 have hyc:ry*ry⁻¹=1:=Field.mul_inv_cancel (by grind)
 let b:=scale ry⁻¹ z
 have hbb:dot b b=1:=by unfold b;rw[dot_scale_left,dot_scale,←hry2];grind
 have hab:dot a b=0:=by unfold b;rw[dot_scale,haz];grind
 refine ⟨a,b,rx,ry,c,hxp,hyp,haa,hbb,hab,?_,?_⟩
 · funext i;unfold a scale;grind
 · funext i;unfold b z addV sub scale;grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem basis_orthogonal {n:Nat}(i j:Fin n):dot (basis (K:=K) i) (basis j)=if i=j then 1 else 0:=by
 rw[dot_basis]
 unfold basis
 by_cases h:i=j
 · subst j;simp
 · rw[if_neg h,if_neg (Ne.symm h)]

theorem orthonormal_complement {l:Nat}(x y:V (K:=K) (l+2))(hW:0<gramW x y)(roots:RootExists (K:=K)):
 ∃e:Fin l→V (K:=K) (l+2),Orthonormal e∧
 (∀i,dot (e i) x=0∧dot (e i) y=0)∧
 (∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u)):=by
 obtain ⟨a,b,rx,ry,c,hrx,hry,haa,hbb,hab,hx,hy⟩:=normal_plane x y hW roots
 let a0:V (K:=K) (l+2):=basis (Fin.last (l+1))
 let b0:V (K:=K) (l+2):=basis (Fin.last l).castSucc
 have ha0:dot a0 a0=1:=by unfold a0;rw[basis_orthogonal,if_pos rfl]
 have hb0:dot b0 b0=1:=by unfold b0;rw[basis_orthogonal,if_pos rfl]
 have hab0:dot a0 b0=0:=by
   unfold a0 b0;rw[basis_orthogonal,if_neg]
   intro he
   have h:=congrArg Fin.val he
   simp at h
 obtain ⟨T1,hT1,hI1,hTa,_⟩:=unit_reflection a a0 haa ha0
 have hT1b:dot (T1 b) (T1 b)=1:=by rw[hT1,hbb]
 have hT1ba0:dot (T1 b) a0=0:=by rw[←hTa,hT1,dot_symm b a,hab]
 obtain ⟨T2,hT2,hI2,hTb,hFix⟩:=unit_reflection (T1 b) b0 hT1b hb0
 have hT2a0:T2 a0=a0:=hFix a0 hT1ba0 (by rw[dot_symm b0 a0,hab0])
 let T:V (K:=K) (l+2)→V (K:=K) (l+2):=fun u=>T2 (T1 u)
 let S:V (K:=K) (l+2)→V (K:=K) (l+2):=fun u=>T1 (T2 u)
 have hT:∀u v,dot (T u) (T v)=dot u v:=by intro u v;unfold T;rw[hT2,hT1]
 have hS:∀u v,dot (S u) (S v)=dot u v:=by intro u v;unfold S;rw[hT1,hT2]
 have hTS:∀u,T (S u)=u:=by intro u;unfold T S;rw[hI1,hI2]
 have hST:∀u,S (T u)=u:=by intro u;unfold T S;rw[hI2,hI1]
 have hTa':T a=a0:=by unfold T;rw[hTa,hT2a0]
 have hTb':T b=b0:=hTb
 have hSa:S a0=a:=by rw[←hTa',hST]
 have hSb:S b0=b:=by rw[←hTb',hST]
 let e:Fin l→V (K:=K) (l+2):=fun i=>S (basis i.castSucc.castSucc)
 have hE:Orthonormal e:=by
   intro i j
   unfold e
   rw[hS,basis_orthogonal]
   by_cases hh:i=j
   · subst j;simp
   · have hne:i.castSucc.castSucc≠j.castSucc.castSucc:=by
       intro he;apply hh;apply Fin.ext;exact congrArg (fun k:Fin (l+2)=>k.val) he
     rw[if_neg hh,if_neg hne]
 have haE:∀i,dot (e i) a=0:=by
   intro i
   unfold e
   rw[←hSa,hS]
   unfold a0
   rw[basis_orthogonal,if_neg]
   intro he
   have h:=congrArg Fin.val he
   have hi:=i.isLt
   simp at h
   omega
 have hbE:∀i,dot (e i) b=0:=by
   intro i
   unfold e
   rw[←hSb,hS]
   unfold b0
   rw[basis_orthogonal,if_neg]
   intro he
   have h:=congrArg Fin.val he
   have hi:=i.isLt
   simp at h
   omega
 have hxy:∀i,dot (e i) x=0∧dot (e i) y=0:=by
   intro i
   rw[hx,hy,dot_scale,dot_add_right,dot_scale,dot_scale,haE i,hbE i]
   grind
 refine ⟨e,hE,hxy,?_⟩
 intro u
 let w:=perpPart x y u
 let v:=synthesis e (fun i=>dot (e i) u)
 have hwo:=perp_orthogonal x y u hW
 have hwa:dot a w=0:=by
   have h1:=hwo.1
   change dot w x=0 at h1
   rw[hx,dot_scale,dot_symm w a] at h1
   have hne:rx≠0:=by grind
   have hcan:rx*rx⁻¹=1:=Field.mul_inv_cancel hne
   grind
 have hwb:dot b w=0:=by
   have h1:=hwo.2
   change dot w y=0 at h1
   rw[hy,dot_add_right,dot_scale,dot_scale,dot_symm w a,dot_symm w b,hwa] at h1
   have hcan:ry*ry⁻¹=1:=Field.mul_inv_cancel (by grind)
   grind
 have hva:dot a v=0:=by
   unfold v;rw[dot_synthesis]
   have h:(fun i:Fin l=>dot (e i) u*dot a (e i))=(fun _=>0):=by
     funext i;rw[dot_symm a (e i),haE i];grind
   rw[h,sum_zero]
 have hvb:dot b v=0:=by
   unfold v;rw[dot_synthesis]
   have h:(fun i:Fin l=>dot (e i) u*dot b (e i))=(fun _=>0):=by
     funext i;rw[dot_symm b (e i),hbE i];grind
   rw[h,sum_zero]
 have hwe:∀i,dot (e i) w=dot (e i) u:=by
   intro i;unfold w perpPart
   rw[dot_sub,dot_add_right,dot_scale,dot_scale,(hxy i).1,(hxy i).2]
   grind
 have hve:∀i,dot (e i) v=dot (e i) u:=fun i=>synth_coeff e hE _ i
 let z:=sub w v
 have hza:dot a z=0:=by unfold z;rw[dot_sub,hwa,hva];grind
 have hzb:dot b z=0:=by unfold z;rw[dot_sub,hwb,hvb];grind
 have hze:∀i,dot (e i) z=0:=by intro i;unfold z;rw[dot_sub,hwe,hve];grind
 have hzAll:∀j:Fin (l+2),dot (S (basis j)) z=0:=by
   intro j
   refine Fin.lastCases (motive:=fun j=>dot (S (basis j)) z=0) ?_ ?_ j
   · change dot (S a0) z=0;rw[hSa,hza]
   · intro j
     refine Fin.lastCases (motive:=fun j=>dot (S (basis j.castSucc)) z=0) ?_ ?_ j
     · change dot (S b0) z=0;rw[hSb,hzb]
     · intro i;exact hze i
 have hzT:T z=zeroV:=by
   funext j
   have h1:=hzAll j
   have h2:=hT (S (basis j)) z
   rw[hTS,h1] at h2
   rw[dot_symm (basis j) (T z),dot_basis] at h2
   exact h2
 have hz0:dot z z=0:=by have h:=hT z z;rw[hzT,zero_dot_left] at h;grind
 have hzz:=dot_self_zero z (by grind)
 change w=v
 funext i
 have h:=congrFun hzz i
 unfold z sub zeroV at h
 grind

end SmartOrthoComplement
#print axioms SmartOrthoComplement.dot_sub_left
#print axioms SmartOrthoComplement.reflect_dot
#print axioms SmartOrthoComplement.reflect_involution
#print axioms SmartOrthoComplement.reflect_fixed
#print axioms SmartOrthoComplement.unit_reflection
#print axioms SmartOrthoComplement.normal_plane

#print axioms SmartOrthoComplement.basis_orthogonal
#print axioms SmartOrthoComplement.orthonormal_complement
