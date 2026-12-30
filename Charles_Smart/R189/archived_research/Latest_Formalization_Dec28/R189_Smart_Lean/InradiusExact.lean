import InradiusRestricted
import SandpileWalk
namespace InradiusExact
open Lean.Grind SandpileGrid SandpileField SandpileWalk DictionaryFinite InradiusDirection InradiusRestricted SmartMatrixLimit SmartRealCompactness
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
theorem sq_zero {d:Nat}(p:Vec (K:=K) d)(h:sq p=0):p=fun _=>0:=by
 funext i
 have hi:=sumF_single_le (fun j=>p j*p j) (fun j=>sq_nonneg _) i
 change p i*p i≤sq p at hi
 rw[h] at hi
 have h1:=sq_nonneg (p i)
 have h2:p i*p i=0:=by grind
 grind
theorem sq_zeroFun (d:Nat):sq (fun _ :Fin d=>(0:K))=0:=by
 unfold sq dot
 have he:(fun _ :Fin d=>(0:K)*0)=fun _=>0:=by funext i;grind
 rw[he,sumF_zeroFun]
theorem sqrt_pos (sup:SupExists (K:=K))(a:K)(ha:0<a):∃s:K,0<s∧s*s=a:=by
 let f:K→K:=fun t=>t*t-a
 have hF:KenyonRealRootStability.ScalarCont f:=by
   intro xs x hx
   exact conv_sub _ _ _ _ (conv_mul _ _ _ _ hx hx) (conv_const a)
 have h0:f 0<0:=by dsimp[f];grind
 have hB:0<f (a+1):=by dsimp[f];have h:=sq_nonneg a;grind
 obtain ⟨s,hs,hS,hEq⟩:=KenyonRealRootStability.ivt sup f hF 0 (a+1) (by grind) h0 hB
 refine ⟨s,hs,?_⟩
 dsimp[f] at hEq;grind
theorem intDot_scale {d:Nat}(a:K)(g:Vec (K:=K) d)(q:Fin d→Int):intDot (fun i=>a*g i) q=a*intDot g q:=by
 unfold intDot
 have he:(fun i=>a*g i*z (q i))=(fun i=>a*(g i*z (q i))):=by funext i;grind
 rw[he,sumF_scale]
theorem generic_on_sphere (sup:SupExists (K:=K))(d:Nat)(hd:0<d)(r:K)(hr:0<r):
 ∃p:Vec (K:=K) d,p≠(fun _=>0)∧sq p=r*r∧∀q:Fin d→Int,intDot p q=0→q=(fun _=>0):=by
 obtain ⟨g,hg,hGeneric⟩:=generic_direction sup d hd
 have hN:=vec_sq_nonneg g
 have hgPos:0<sq g:=by
   by_cases h:sq g=0
   · exact False.elim (hg (sq_zero g h))
   · grind
 obtain ⟨s,hs,hS⟩:=sqrt_pos sup (sq g) hgPos
 let a:K:=r*s⁻¹
 have ha:0<a:=OrderedRing.mul_pos hr (inv_pos s hs)
 have hCan:=Field.mul_inv_cancel (show s≠0 by grind)
 let p:Vec (K:=K) d:=fun i=>a*g i
 have hSq:sq p=r*r:=by
   dsimp[p]
   rw[sq_scale,←hS]
   have he:a*a*(s*s)=(r*r)*(s*s⁻¹)*(s*s⁻¹):=by dsimp[a];grind
   rw[he,hCan];grind
 refine ⟨p,?_,hSq,?_⟩
 · intro h
   rw[h,sq_zeroFun] at hSq
   have hP:=OrderedRing.mul_pos hr hr
   grind
 · intro q h
   change intDot (fun i=>a*g i) q=0 at h
   rw[intDot_scale] at h
   have hn:intDot g q=0:=by grind
   exact hGeneric q hn
structure ExpModel where
 E : K→K
 pos : ∀x,0<E x
 mono : ∀x y,x≤y→E x≤E y
 add : ∀x y,E (x+y)=E x*E y
 zero : E 0=1
def radius {d:Nat}(E:ExpModel (K:=K))(logD:K)(c:(Fin d→Int)→K):K:=
 E.E (-(logD+c (fun _=>0))*(2:K)⁻¹)
def hsq {d:Nat}(E:ExpModel (K:=K))(C:Vec (K:=K) d→K)(p:Vec (K:=K) d):K:=
 2*n d*E.E (C p)*sq p
def admissible {d:Nat}(E:ExpModel (K:=K))(C:Vec (K:=K) d→K)(r:K):Prop:=
 0≤r∧∀p:Vec (K:=K) d,sq p≤r*r→hsq E C p≤1
theorem radius_identity {d:Nat}(E:ExpModel (K:=K))(logD:K)(hLog:E.E logD=2*n d)(c:(Fin d→Int)→K):
 2*n d*E.E (c (fun _=>0))*radius E logD c*radius E logD c=1:=by
 let c0:=c (fun _=>0)
 let x:= -(logD+c0)*(2:K)⁻¹
 have h2:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
 have hE:logD+c0+x+x=0:=by dsimp[x];grind
 have h:=E.add logD c0
 have h1:=E.add (logD+c0) x
 have h2':=E.add (logD+c0+x) x
 rw[hE,E.zero,h1,h,hLog] at h2'
 exact h2'.symm
theorem inradius {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(E:ExpModel (K:=K))(logD:K)(hLog:E.E logD=2*n d)
 (c:(Fin d→Int)→K)(hc:∀q,q≠(fun _=>0)→c q≤0)
 (C:Vec (K:=K) d→K)(hConv:∀p,p≠(fun _=>0)→Conv (orthPartial c p) (C p)):
 admissible E C (radius E logD c)∧∀r:K,admissible E C r→r≤radius E logD c:=by
 let R:=radius E logD c
 let A:K:=2*n d*E.E (c (fun _=>0))
 have hR:0<R:=E.pos _
 have hD:0<(2:K)*n d:=by have h:=n_pos (K:=K) d hd;grind
 have hA:0<A:=OrderedRing.mul_pos hD (E.pos _)
 have hId:A*R*R=1:=radius_identity E logD hLog c
 constructor
 · refine ⟨by grind,?_⟩
   intro p hp
   by_cases hz:p=fun _=>0
   · rw[hz]
     unfold hsq
     rw[sq_zeroFun]
     grind
   · have hC:=orth_sum_bound c hc p (C p) (hConv p hz)
     have hE:=E.mono _ _ hC
     have hM:=OrderedRing.mul_le_mul_of_nonneg_left hE (show 0≤(2:K)*n d by grind)
     have hS:=vec_sq_nonneg p
     have hM2:=OrderedRing.mul_le_mul_of_nonneg_right hM hS
     have hM3:=OrderedRing.mul_le_mul_of_nonneg_left hp (show 0≤A by grind)
     unfold hsq
     dsimp[A] at hM3
     grind
 · intro r hr
   by_cases h:r≤R
   · exact h
   · have hrP:0<r:=by grind
     obtain ⟨p,hp,hSq,hg⟩:=generic_on_sphere sup d hd r hrP
     have hC:=orth_sum_generic c p (C p) (hConv p hp) hg
     have hB:=hr.2 p (by rw[hSq];grind)
     unfold hsq at hB
     rw[hC,hSq] at hB
     change A*(r*r)≤1 at hB
     have hS:=OrderedRing.mul_pos (show 0<r-R by grind) (show 0<r+R by grind)
     have hM:=OrderedRing.mul_pos hA hS
     grind
#print axioms sq_zero
#print axioms sq_zeroFun
#print axioms sqrt_pos
#print axioms intDot_scale
#print axioms generic_on_sphere
#print axioms radius_identity
#print axioms inradius
end InradiusExact

