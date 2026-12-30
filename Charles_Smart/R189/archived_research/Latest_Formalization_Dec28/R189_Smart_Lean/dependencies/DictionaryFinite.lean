import SandpileField
namespace DictionaryFinite
open Lean.Grind SandpileField
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
def sumF : (n:Nat)→(Fin n→K)→K
| 0,_=>0
| n+1,f=>sumF n (fun i=>f i.castSucc)+f (Fin.last n)
theorem sumF_zero (f:Fin 0→K):sumF 0 f=0:=rfl
theorem sumF_succ (n:Nat)(f:Fin (n+1)→K):sumF (n+1) f=sumF n (fun i=>f i.castSucc)+f (Fin.last n):=rfl
theorem sumF_congr {n:Nat}(f g:Fin n→K)(h:∀i,f i=g i):sumF n f=sumF n g:=by have he:f=g:=funext h;rw[he]
theorem sumF_add {n:Nat}(f g:Fin n→K):sumF n (fun i=>f i+g i)=sumF n f+sumF n g:=by
 induction n with
 | zero=>simp only[sumF_zero];grind
 | succ n ih=>simp only[sumF_succ];rw[ih];grind
theorem sumF_sub {n:Nat}(f g:Fin n→K):sumF n (fun i=>f i-g i)=sumF n f-sumF n g:=by
 induction n with
 | zero=>simp only[sumF_zero];grind
 | succ n ih=>simp only[sumF_succ];rw[ih];grind
theorem sumF_scale {n:Nat}(a:K)(f:Fin n→K):sumF n (fun i=>a*f i)=a*sumF n f:=by
 induction n with
 | zero=>simp only[sumF_zero];grind
 | succ n ih=>simp only[sumF_succ];rw[ih];grind
theorem sumF_nonneg {n:Nat}(f:Fin n→K)(h:∀i,0≤f i):0≤sumF n f:=by
 induction n with
 | zero=>rw[sumF_zero];grind
 | succ n ih=>
   rw[sumF_succ]
   have h1:=ih (fun i=>f i.castSucc) (fun i=>h i.castSucc)
   have h2:=h (Fin.last n)
   grind
theorem sumF_le {n:Nat}(f g:Fin n→K)(h:∀i,f i≤g i):sumF n f≤sumF n g:=by
 induction n with
 | zero=>simp only[sumF_zero];grind
 | succ n ih=>
   rw[sumF_succ,sumF_succ]
   have h1:=ih (fun i=>f i.castSucc) (fun i=>g i.castSucc) (fun i=>h i.castSucc)
   have h2:=h (Fin.last n)
   grind
theorem sumF_single_le {n:Nat}(f:Fin n→K)(h:∀i,0≤f i)(j:Fin n):f j≤sumF n f:=by
 induction n with
 | zero=>exact Fin.elim0 j
 | succ n ih=>
   rw[sumF_succ]
   refine Fin.lastCases (motive:=fun j=>f j≤sumF n (fun i=>f i.castSucc)+f (Fin.last n)) ?_ ?_ j
   · have h1:=sumF_nonneg (fun i=>f i.castSucc) (fun i=>h i.castSucc);grind
   · intro j
     have h1:=ih (fun i=>f i.castSucc) (fun i=>h i.castSucc) j
     have h2:=h (Fin.last n)
     grind
theorem sumF_single {n:Nat}(f:Fin n→K)(j:Fin n):
 sumF n (fun i=>if i=j then f i else 0)=f j:=by
 induction n with
 | zero=>exact Fin.elim0 j
 | succ n ih=>
   refine Fin.lastCases (motive:=fun j=>sumF (n+1) (fun i=>if i=j then f i else 0)=f j) ?_ ?_ j
   · rw[sumF_succ]
     have h:(fun i:Fin n=>if i.castSucc=Fin.last n then f i.castSucc else 0)=(fun _=>0):=by funext i;rw[if_neg (by intro h;have hh:=congrArg Fin.val h;rw[Fin.val_castSucc,Fin.val_last] at hh;omega)]
     rw[h,if_pos rfl]
     have hz:sumF n (fun _=>(0:K))=0:=by
       have h:=sumF_scale (0:K) (fun _ :Fin n=>1)
       have he:(fun _ :Fin n=>(0:K)*1)=fun _=>0:=by funext i;grind
       rw[he] at h;grind
     rw[hz];grind
   · intro j
     rw[sumF_succ]
     have h:(fun i:Fin n=>if i.castSucc=j.castSucc then f i.castSucc else 0)=(fun i=>if i=j then f i.castSucc else 0):=by
       funext i
       by_cases he:i=j
       · subst i;rw[if_pos rfl,if_pos rfl]
       · rw[if_neg (by intro h;exact he (Fin.castSucc_inj.mp h)),if_neg he]
     rw[h,ih (fun i=>f i.castSucc) j,if_neg (by intro h;have hh:=congrArg Fin.val h;rw[Fin.val_last,Fin.val_castSucc] at hh;omega)]
     grind
theorem sumF_swap {m n:Nat}(f:Fin m→Fin n→K):
 sumF m (fun i=>sumF n (f i))=sumF n (fun j=>sumF m (fun i=>f i j)):=by
 induction m with
 | zero=>
   rw[sumF_zero]
   have h:sumF n (fun _=>(0:K))=0:=by
     have h1:=sumF_scale (0:K) (fun _ :Fin n=>1)
     have he:(fun _ :Fin n=>(0:K)*1)=fun _=>0:=by funext i;grind
     rw[he] at h1;grind
   have he:(fun j=>sumF 0 (fun i=>f i j))=(fun _=>0):=by funext j;rfl
   rw[he,h]
 | succ m ih=>
   rw[sumF_succ,ih]
   have he:(fun j=>sumF (m+1) (fun i=>f i j))=(fun j=>sumF m (fun i=>f i.castSucc j)+f (Fin.last m) j):=by funext j;rfl
   rw[he,sumF_add]
abbrev Vec (d:Nat):=Fin d→K
abbrev Dict (d m:Nat):=Fin m→Vec (K:=K) d
abbrev Code (m:Nat):=Fin m→K
def dot {d:Nat}(a b:Vec (K:=K) d):K:=sumF d (fun i=>a i*b i)
def sq {d:Nat}(a:Vec (K:=K) d):K:=dot a a
def unit {d:Nat}(a:Vec (K:=K) d):Prop:=sq a=1
def unitDict {d m:Nat}(D:Dict (K:=K) d m):Prop:=∀j,unit (D j)
def nonneg {m:Nat}(z:Code (K:=K) m):Prop:=∀j,0≤z j
def mass {m:Nat}(z:Code (K:=K) m):K:=sumF m z
def decode {d m:Nat}(D:Dict (K:=K) d m)(z:Code (K:=K) m):Vec (K:=K) d:=fun i=>sumF m (fun j=>z j*D j i)
def cost {d m:Nat}(lam:K)(y:Vec (K:=K) d)(D:Dict (K:=K) d m)(z:Code (K:=K) m):K:=
 sq (fun i=>y i-decode D z i)/2+lam*mass z
theorem dot_comm {d:Nat}(a b:Vec (K:=K) d):dot a b=dot b a:=by unfold dot;apply sumF_congr;intro i;grind
theorem dot_add {d:Nat}(a b c:Vec (K:=K) d):dot a (fun i=>b i+c i)=dot a b+dot a c:=by
 unfold dot
 have he:(fun i=>a i*(b i+c i))=(fun i=>a i*b i+a i*c i):=by funext i;grind
 rw[he,sumF_add]
theorem dot_sub {d:Nat}(a b c:Vec (K:=K) d):dot a (fun i=>b i-c i)=dot a b-dot a c:=by
 unfold dot
 have he:(fun i=>a i*(b i-c i))=(fun i=>a i*b i-a i*c i):=by funext i;grind
 rw[he,sumF_sub]
theorem dot_scale {d:Nat}(a b:Vec (K:=K) d)(s:K):dot a (fun i=>s*b i)=s*dot a b:=by
 unfold dot
 have he:(fun i=>a i*(s*b i))=(fun i=>s*(a i*b i)):=by funext i;grind
 rw[he,sumF_scale]
theorem vec_sq_nonneg {d:Nat}(a:Vec (K:=K) d):0≤sq a:=by unfold sq dot;exact sumF_nonneg _ (fun i=>sq_nonneg (a i))
theorem sq_sub {d:Nat}(a b:Vec (K:=K) d):sq (fun i=>a i-b i)=sq a-2*dot a b+sq b:=by
 unfold sq
 rw[dot_sub, dot_comm (fun i=>a i-b i) a,dot_comm (fun i=>a i-b i) b,dot_sub,dot_sub,dot_comm b a]
 grind
theorem sq_scale {d:Nat}(a:Vec (K:=K) d)(s:K):sq (fun i=>s*a i)=s*s*sq a:=by
 unfold sq
 rw[dot_scale,dot_comm (fun i=>s*a i) a,dot_scale]
 grind
theorem dot_le_one {d:Nat}(a b:Vec (K:=K) d)(ha:unit a)(hb:unit b):dot a b≤1:=by
 have h:=vec_sq_nonneg (fun i=>a i-b i)
 rw[sq_sub,ha,hb] at h;grind
theorem dot_one_eq {d:Nat}(a b:Vec (K:=K) d)(ha:unit a)(hb:unit b)(h:dot a b=1):a=b:=by
 have hs:=sq_sub a b
 rw[ha,hb,h] at hs
 funext i
 have h1:=sumF_single_le (fun j=>(a j-b j)*(a j-b j)) (fun j=>sq_nonneg _) i
 change (a i-b i)*(a i-b i)≤sq (fun j=>a j-b j) at h1
 have h2:=sq_nonneg (a i-b i)
 have h3:(a i-b i)*(a i-b i)=0:=by grind
 grind
theorem projection_square {d:Nat}(a e:Vec (K:=K) d)(he:unit e):dot e a*dot e a≤sq a:=by
 let b:=dot e a
 have h:=vec_sq_nonneg (fun i=>a i-b*e i)
 rw[sq_sub,sq_scale,dot_scale,dot_comm a e,he] at h
 dsimp[b] at h
 grind
theorem dot_decode {d m:Nat}(e:Vec (K:=K) d)(D:Dict (K:=K) d m)(z:Code (K:=K) m):
 dot e (decode D z)=sumF m (fun j=>z j*dot e (D j)):=by
 unfold dot decode
 have he: (fun i=>e i*sumF m (fun j=>z j*D j i))=(fun i=>sumF m (fun j=>e i*(z j*D j i))):=by
   funext i;symm;exact sumF_scale _ _
 rw[he,sumF_swap]
 apply sumF_congr
 intro j
 have h:(fun i=>e i*(z j*D j i))=(fun i=>z j*(e i*D j i)):=by funext i;grind
 rw[h,sumF_scale]
theorem sumF_zeroFun (m:Nat):sumF m (fun _=>(0:K))=0:=by
 have h:=sumF_scale (0:K) (fun _ :Fin m=>1)
 have he:(fun _ :Fin m=>(0:K)*1)=fun _=>0:=by funext i;grind
 rw[he] at h;grind
theorem cost_nonneg {d m:Nat}(lam:K)(y:Vec (K:=K) d)(D:Dict (K:=K) d m)(z:Code (K:=K) m)
 (hl:0≤lam)(hz:nonneg z):0≤cost lam y D z:=by
 have h1:=vec_sq_nonneg (fun i=>y i-decode D z i)
 have h2:=sumF_nonneg z hz
 have h3:=OrderedRing.mul_nonneg hl h2
 have h4:=OrderedRing.mul_nonneg h1 (show 0≤(2:K)⁻¹ by have h:=inv_pos (2:K) (by grind);grind)
 unfold cost mass
 rw[Field.div_eq_mul_inv]
 grind
theorem dual_bound {d m:Nat}(lam q r s:K)(e:Vec (K:=K) d)(D:Dict (K:=K) d m)(z:Code (K:=K) m)
 (he:unit e)(hz:nonneg z)(hq:0≤q)(hqs:q*s=lam)
 (hproj:∀j,0<z j→dot e (D j)≤s):
 q*r-q*q/2≤cost lam (fun i=>r*e i) D z:=by
 have hP:dot e (decode D z)≤s*mass z:=by
   rw[dot_decode]
   unfold mass
   rw[←sumF_scale]
   apply sumF_le
   intro j
   by_cases hj:0<z j
   · have h:=OrderedRing.mul_le_mul_of_nonneg_left (hproj j hj) (hz j)
     grind
   · have hh:z j=0:=by have h:=hz j;grind
     rw[hh];grind
 let R:Vec (K:=K) d:=fun i=>r*e i-decode D z i
 have hProj:=projection_square R e he
 have hSq:=sq_nonneg (dot e R-q)
 have h2:0≤(2:K)⁻¹:=by have h:=inv_pos (2:K) (by grind);grind
 have h3:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left hP hq
 have hY:dot e R=r-dot e (decode D z):=by
   dsimp[R];rw[dot_sub,dot_scale,show dot e e=1 from he];grind
 have hStar:q*dot e R-q*q/2≤sq R/2:=by
   have hS:=OrderedRing.mul_le_mul_of_nonneg_right hProj h2
   have hSq2:=OrderedRing.mul_nonneg hSq h2
   rw[Field.div_eq_mul_inv,Field.div_eq_mul_inv]
   grind
 rw[hY] at hStar
 unfold cost
 change q*r-q*q/2≤sq R/2+lam*mass z
 rw[Field.div_eq_mul_inv,Field.div_eq_mul_inv] at hStar ⊢
 have hP2:q*(s*mass z)=lam*mass z:=by rw[←Semiring.mul_assoc,hqs]
 rw[hP2] at hM
 grind
theorem unit_radial {d m:Nat}(lam:K)(e:Vec (K:=K) d)(D:Dict (K:=K) d m)(z:Code (K:=K) m)
 (he:unit e)(hD:unitDict D)(hz:nonneg z)(hl:0<lam):
 lam-lam*lam/2≤cost lam e D z:=by
 have h:=dual_bound lam lam 1 1 e D z he hz (by grind) (by grind) (fun j _=>dot_le_one e (D j) he (hD j))
 have he:(fun i=>1*e i)=e:=by funext i;grind
 rw[he] at h
 grind
theorem radial_equality {d m:Nat}(lam:K)(e:Vec (K:=K) d)(D:Dict (K:=K) d m)(z:Code (K:=K) m)
 (he:unit e)(hD:unitDict D)(hz:nonneg z)(hl:0<lam)(hu:lam<1)
 (hEq:cost lam e D z=lam-lam*lam/2):
 ∃j,D j=e∧0<z j:=by
 have hP:∀j,dot e (D j)≤1:=fun j=>dot_le_one e (D j) he (hD j)
 have hSum:sumF m (fun j=>z j*(1-dot e (D j)))=mass z-dot e (decode D z):=by
   rw[dot_decode]
   unfold mass
   have hE:(fun j=>z j*(1-dot e (D j)))=(fun j=>z j-z j*dot e (D j)):=by funext j;grind
   rw[hE,sumF_sub]
 have hN:∀j,0≤z j*(1-dot e (D j)):=fun j=>OrderedRing.mul_nonneg (hz j) (by have h:=hP j;grind)
 have hSumN:=sumF_nonneg _ hN
 let R:Vec (K:=K) d:=fun i=>e i-decode D z i
 let U:Vec (K:=K) d:=fun i=>R i-lam*e i
 have hU:sq U=sq R-2*lam*(1-dot e (decode D z))+lam*lam:=by
   dsimp[U]
   rw[sq_sub,sq_scale,he,dot_scale,dot_comm R e]
   have hD:dot e R=1-dot e (decode D z):=by dsimp[R];rw[dot_sub,show dot e e=1 from he]
   rw[hD]
   grind
 have hU0:=vec_sq_nonneg U
 have hInv:=inv_pos (2:K) (by grind)
 have hCan:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
 have hU2:=OrderedRing.mul_nonneg hU0 (show 0≤(2:K)⁻¹ by grind)
 have hS:=OrderedRing.mul_nonneg (show 0≤lam by grind) hSumN
 have hCost:sq R*(2:K)⁻¹+lam*mass z=lam-lam*lam*(2:K)⁻¹:=by
   unfold cost at hEq
   rw[Field.div_eq_mul_inv,Field.div_eq_mul_inv] at hEq
   exact hEq
 have hProd:lam*sumF m (fun j=>z j*(1-dot e (D j)))=0:=by
   rw[hSum] at hS ⊢
   have heq:sq U*(2:K)⁻¹+lam*(mass z-dot e (decode D z))=0:=by
     rw[hU]
     grind
   grind
 have hSum0:sumF m (fun j=>z j*(1-dot e (D j)))=0:=by
   by_cases hh:sumF m (fun j=>z j*(1-dot e (D j)))=0
   · exact hh
   · have hp:=OrderedRing.mul_pos hl (show 0<sumF m (fun j=>z j*(1-dot e (D j))) by grind)
     grind
 have hPos:∃j,0<z j:=by
   by_cases hh:∃j,0<z j
   · exact hh
   · have hz0:∀j,z j=0:=by intro j;have h:=hz j;by_cases hp:0<z j;exact False.elim (hh ⟨j,hp⟩);grind
     have hD0:decode D z=fun _=>0:=by
       funext i
       unfold decode
       have h: (fun j=>z j*D j i)=fun _=>0:=by funext j;rw[hz0 j];grind
       rw[h,sumF_zeroFun]
     have hm:mass z=0:=by unfold mass;rw[show z=fun _=>0 from funext hz0,sumF_zeroFun]
     have hR:R=e:=by funext i;dsimp[R];rw[hD0];grind
     rw[hR,he,hm] at hCost
     have hs:=OrderedRing.mul_pos (show 0<1-lam by grind) (show 0<1-lam by grind)
     have hh2:=OrderedRing.mul_pos hs hInv
     grind
 obtain ⟨j,hj⟩:=hPos
 have hOne:=sumF_single_le (fun j=>z j*(1-dot e (D j))) hN j
 rw[hSum0] at hOne
 have hn:=hN j
 have hDot:dot e (D j)=1:=by
   by_cases h:dot e (D j)=1
   · exact h
   · have hp:=OrderedRing.mul_pos hj (show 0<1-dot e (D j) by have hh:=hP j;grind)
     grind
 exact ⟨j,(dot_one_eq e (D j) he (hD j) hDot).symm,hj⟩
theorem onehot_cost {d m:Nat}(lam:K)(D:Dict (K:=K) d m)(i:Fin m)(h:unit (D i)):
 cost lam (D i) D (fun j=>if j=i then 1-lam else 0)=lam-lam*lam/2:=by
 let z:Code (K:=K) m:=fun j=>if j=i then 1-lam else 0
 have hM:mass z=1-lam:=by unfold mass z;exact sumF_single (fun _=>1-lam) i
 have hD:decode D z=fun k=>(1-lam)*D i k:=by
   funext k
   unfold decode z
   have he:(fun j=>(if j=i then 1-lam else 0)*D j k)=(fun j=>if j=i then (1-lam)*D j k else 0):=by
     funext j
     by_cases hh:j=i
     · rw[if_pos hh,if_pos hh]
     · rw[if_neg hh,if_neg hh];grind
   rw[he,sumF_single]
 change cost lam (D i) D z=_
 unfold cost
 rw[hM,hD]
 have he:(fun k=>D i k-(1-lam)*D i k)=fun k=>lam*D i k:=by funext k;grind
 rw[he,sq_scale,h]
 grind
#print axioms sumF_zero
#print axioms sumF_succ
#print axioms sumF_congr
#print axioms sumF_add
#print axioms sumF_sub
#print axioms sumF_scale
#print axioms sumF_nonneg
#print axioms sumF_le
#print axioms sumF_single_le
#print axioms sumF_single
#print axioms sumF_swap
#print axioms dot_comm
#print axioms dot_add
#print axioms dot_sub
#print axioms dot_scale
#print axioms vec_sq_nonneg
#print axioms sq_sub
#print axioms sq_scale
#print axioms dot_le_one
#print axioms dot_one_eq
#print axioms projection_square
#print axioms dot_decode
#print axioms sumF_zeroFun
#print axioms cost_nonneg
#print axioms dual_bound
#print axioms unit_radial
#print axioms radial_equality
#print axioms onehot_cost
end DictionaryFinite

