import JointAngular
namespace ResolvedJumpLoss
open Lean.Grind JointAngular
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast

theorem dot_self {n:Nat}(x:Fin n→K):dot x x=normSq x:=rfl
theorem dot_symm {n:Nat}(x y:Fin n→K):dot x y=dot y x:=by
 unfold dot
 congr 1
 funext i;grind
theorem dot_add_left {n:Nat}(x y z:Fin n→K):dot (fun i=>x i+y i) z=dot x z+dot y z:=by
 unfold dot
 have e:(fun i:Fin n=>(x i+y i)*z i)=(fun i=>x i*z i+y i*z i):=by funext i;grind
 rw[e,sum_add]
theorem dot_mul_left {n:Nat}(a:K)(x y:Fin n→K):
 dot (fun i=>a*x i) y=a*dot x y:=by
 unfold dot
 have e:(fun i:Fin n=>a*x i*y i)=(fun i=>a*(x i*y i)):=by funext i;grind
 rw[e,sum_mul]
theorem dot_add_right {n:Nat}(x y z:Fin n→K):dot x (fun i=>y i+z i)=dot x y+dot x z:=by
 rw[dot_symm x _,dot_add_left,dot_symm y x,dot_symm z x]
theorem dot_mul_right {n:Nat}(a:K)(x y:Fin n→K):
 dot x (fun i=>a*y i)=a*dot x y:=by
 rw[dot_symm x _,dot_mul_left,dot_symm y x]
theorem cauchy_sq {n:Nat}(x y:Fin n→K):dot x y*dot x y≤normSq x*normSq y:=by
 have hx:=normSq_nonneg x
 by_cases hp:0<normSq x
 · have h:=scaled_young x y (dot x y) (normSq x)
   have h0:normSq x*(dot x y*dot x y)≤normSq x*(normSq x*normSq y):=by grind
   by_cases hgoal:dot x y*dot x y≤normSq x*normSq y
   · exact hgoal
   · have hb:normSq x*normSq y<dot x y*dot x y:=by grind
     have hh:=OrderedRing.mul_lt_mul_of_pos_left hb hp
     grind
 · have hz:normSq x≤0:=by grind
   have he:dot x y=0:=by
     unfold dot
     have h:(fun i:Fin n=>x i*y i)=(fun _=>0):=by
       funext i;rw[normSq_eq_zero_component x hz i];grind
     rw[h,sum_zero]
   have hn:=normSq_nonneg y
   rw[he]
   have hh:=OrderedRing.mul_nonneg hx hn
   grind

theorem orthogonal_two_bessel {n:Nat}(x jx y:Fin n→K)
 (hNorm:normSq jx=normSq x)(hOrth:dot x jx=0):
 dot x y*dot x y+dot jx y*dot jx y≤normSq x*normSq y:=by
 let A:=normSq x
 let u:=dot x y
 let v:=dot jx y
 have hx:0≤A:=normSq_nonneg x
 have h1:dot (fun i=>u*x i+v*jx i) y=u*u+v*v:=by
   rw[dot_add_left,dot_mul_left,dot_mul_left]
 have h2:normSq (fun i=>u*x i+v*jx i)=A*(u*u+v*v):=by
   rw[←dot_self,dot_add_left,dot_add_right,dot_add_right]
   simp only [dot_mul_left,dot_mul_right,hOrth]
   rw[dot_self,dot_self,hNorm]
   have hh:dot jx x=0:=by rw[dot_symm];exact hOrth
   rw[hh];dsimp [A];grind
 have h3:=cauchy_sq (fun i=>u*x i+v*jx i) y
 rw[h1,h2] at h3
 have huv:0≤u*u+v*v:=by have hU:=square_nonneg u;have hV:=square_nonneg v;grind
 by_cases hp:0<u*u+v*v
 · by_cases hgoal:u*u+v*v≤A*normSq y
   · exact hgoal
   · have hb:A*normSq y<u*u+v*v:=by grind
     have hlt:=OrderedRing.mul_lt_mul_of_pos_right hb hp
     grind
 · have hY:=normSq_nonneg y
   have hProd:=OrderedRing.mul_nonneg hx hY
   grind

end ResolvedJumpLoss
#print axioms ResolvedJumpLoss.cauchy_sq
#print axioms ResolvedJumpLoss.orthogonal_two_bessel

namespace ResolvedJumpLoss
open Lean.Grind JointAngular
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast

def pairNorm {n:Nat}(a b:Fin n→K):K:=normSq a+normSq b
def pairDot {n:Nat}(a b c d:Fin n→K):K:=dot a c+dot b d
theorem pair_norm_nonneg {n:Nat}(a b:Fin n→K):0≤pairNorm a b:=by
 have h1:=normSq_nonneg a;have h2:=normSq_nonneg b
 unfold pairNorm;grind
theorem pair_cauchy_sq {n:Nat}(a b c d:Fin n→K):
 pairDot a b c d*pairDot a b c d≤pairNorm a b*pairNorm c d:=by
 let u:=pairDot a b c d
 let A:=pairNorm a b
 let B:=pairNorm c d
 have ha:0≤A:=pair_norm_nonneg a b
 by_cases hp:0<A
 · have h1:=scaled_young a c u A
   have h2:=scaled_young b d u A
   have h3:A*(u*u)≤A*(A*B):=by dsimp [u,A,B,pairDot,pairNorm] at *;grind
   by_cases hh:u*u≤A*B
   · exact hh
   · have hgt:A*B<u*u:=by grind
     have hlt:=OrderedRing.mul_lt_mul_of_pos_left hgt hp
     grind
 · have ha0:A=0:=by grind
   have h1:=normSq_nonneg a;have h2:=normSq_nonneg b
   have hA:normSq a≤0:=by dsimp [A,pairNorm] at ha0;grind
   have hB:normSq b≤0:=by dsimp [A,pairNorm] at ha0;grind
   have h0a:dot a c=0:=by
     unfold dot
     have he:(fun i:Fin n=>a i*c i)=(fun _=>0):=by funext i;rw[normSq_eq_zero_component a hA i];grind
     rw[he,sum_zero]
   have h0b:dot b d=0:=by
     unfold dot
     have he:(fun i:Fin n=>b i*d i)=(fun _=>0):=by funext i;rw[normSq_eq_zero_component b hB i];grind
     rw[he,sum_zero]
   have hu:u=0:=by dsimp [u,pairDot];grind
   change u*u≤A*B
   rw[hu,ha0];grind

theorem normSq_lin {n:Nat}(a b:Fin n→K)(u v:K):
 normSq (fun i=>u*a i+v*b i)=u*u*normSq a+v*v*normSq b+2*u*v*dot a b:=by
 rw[←dot_self,dot_add_left,dot_add_right,dot_add_right]
 simp only [dot_mul_left,dot_mul_right]
 rw[dot_self,dot_self,dot_symm b a]
 grind
theorem complex_inner_cauchy_sq {n:Nat}(aR aI bR bI:Fin n→K):
 let R:=dot aR bR+dot aI bI
 let I:=dot aR bI-dot aI bR
 R*R+I*I≤pairNorm aR aI*pairNorm bR bI:=by
 dsimp only
 let R:=dot aR bR+dot aI bI
 let I:=dot aR bI-dot aI bR
 let A:=pairNorm aR aI
 let B:=pairNorm bR bI
 let zR:=fun i:Fin n=>R*aR i+(-I)*aI i
 let zI:=fun i:Fin n=>R*aI i+I*aR i
 have hz:pairNorm zR zI=(R*R+I*I)*A:=by
   unfold pairNorm zR zI
   rw[normSq_lin,normSq_lin,dot_symm aI aR]
   dsimp [A,pairNorm];grind
 have hd:pairDot zR zI bR bI=R*R+I*I:=by
   unfold pairDot zR zI
   rw[dot_add_left,dot_add_left,dot_mul_left,dot_mul_left,dot_mul_left,dot_mul_left]
   dsimp [R,I];grind
 have hc:=pair_cauchy_sq zR zI bR bI
 rw[hz,hd] at hc
 change R*R+I*I≤A*B
 have h1:=square_nonneg R;have h2:=square_nonneg I
 have hA:=pair_norm_nonneg aR aI;have hB:=pair_norm_nonneg bR bI
 have hAB:=OrderedRing.mul_nonneg hA hB
 by_cases hp:0<R*R+I*I
 · by_cases he:R*R+I*I≤A*B
   · exact he
   · have hlt:A*B<R*R+I*I:=by grind
     have hmul:=OrderedRing.mul_lt_mul_of_pos_left hlt hp
     grind
 · grind

-- One spin's three Pauli expectations in actual real/imaginary split coordinates.
theorem bloch_ball {n:Nat}(aR aI bR bI:Fin n→K)
 (hUnity:pairNorm aR aI+pairNorm bR bI=1):
 let X:=2*(dot aR bR+dot aI bI)
 let Y:=2*(dot aR bI-dot aI bR)
 let Z:=pairNorm aR aI-pairNorm bR bI
 X*X+Y*Y+Z*Z≤1:=by
 dsimp only
 have h:=complex_inner_cauchy_sq aR aI bR bI
 dsimp only at h
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left h (show (0:K)≤4 by grind)
 let A:=pairNorm aR aI
 let B:=pairNorm bR bI
 have h1:(A-B)*(A-B)+4*(A*B)=(A+B)*(A+B):=by grind
 have hU:A+B=1:=hUnity
 rw[hU] at h1
 dsimp [A,B] at h1
 grind
end ResolvedJumpLoss
#print axioms ResolvedJumpLoss.complex_inner_cauchy_sq
#print axioms ResolvedJumpLoss.bloch_ball

namespace ResolvedJumpLoss
open Lean.Grind JointAngular
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast

noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
def lowWeight {n:Nat}(w freq:Fin n→K)(W:K)(i:Fin n):K:=
 if freq i=0 then 0 else if freq i*freq i≤W*W then w i else 0
def highWeight {n:Nat}(w freq:Fin n→K)(W:K)(i:Fin n):K:=
 if freq i=0 then 0 else if freq i*freq i≤W*W then 0 else w i
def offWeight {n:Nat}(w freq:Fin n→K)(i:Fin n):K:=if freq i=0 then 0 else w i
theorem off_split {n:Nat}(w freq:Fin n→K)(W:K):
 sum n (offWeight w freq)=sum n (lowWeight w freq W)+sum n (highWeight w freq W):=by
 have h:offWeight w freq=(fun i=>lowWeight w freq W i+highWeight w freq W i):=by
   funext i;unfold offWeight lowWeight highWeight
   by_cases hf:freq i=0
   · simp [hf];grind
   · simp only [hf,if_false]
     by_cases hlow:freq i*freq i≤W*W <;> simp [hlow] <;> grind
 rw[h,sum_add]
theorem high_moment {n:Nat}(w freq:Fin n→K)(W J2:K)(hw:∀i,0≤w i)
 (hMoment:sum n (fun i=>freq i*freq i*w i)≤J2):
 W*W*sum n (highWeight w freq W)≤J2:=by
 have h:∀i,W*W*highWeight w freq W i≤freq i*freq i*w i:=by
   intro i;unfold highWeight
   by_cases hf:freq i=0
   · simp [hf];grind
   · simp only [hf,if_false]
     by_cases hlow:freq i*freq i≤W*W
     · simp [hlow]
       have hh:=OrderedRing.mul_nonneg (square_nonneg (freq i)) (hw i)
       grind
     · simp only [hlow,if_false]
       have he:W*W≤freq i*freq i:=by grind
       exact OrderedRing.mul_le_mul_of_nonneg_right he (hw i)
 have hS:=sum_le _ _ h
 rw[sum_mul] at hS
 exact Std.le_trans hS hMoment
theorem site_low_mass {n:Nat}(w freq:Fin n→K)(W J2:K)
 (hW:0<W)(hw:∀i,0≤w i)(hOff:2≤sum n (offWeight w freq))
 (hMoment:sum n (fun i=>freq i*freq i*w i)≤J2)(hJ:J2≤W*W):
 1≤sum n (lowWeight w freq W):=by
 have h:=high_moment w freq W J2 hw hMoment
 have h2:sum n (highWeight w freq W)≤1:=by
   by_cases he:sum n (highWeight w freq W)≤1
   · exact he
   · have hg:1<sum n (highWeight w freq W):=by grind
     have hlt:=OrderedRing.mul_lt_mul_of_pos_left hg (OrderedRing.mul_pos hW hW)
     grind
 rw[off_split w freq W] at hOff
 grind
theorem site_hazard {n:Nat}(w freq rates:Fin n→K)(W J2 gamma:K)
 (hW:0<W)(hg:0≤gamma)(hw:∀i,0≤w i)(hr:∀i,0≤rates i)
 (hRated:∀i,freq i≠0→freq i*freq i≤W*W→gamma≤rates i)
 (hOff:2≤sum n (offWeight w freq))(hMoment:sum n (fun i=>freq i*freq i*w i)≤J2)(hJ:J2≤W*W):
 gamma≤sum n (fun i=>rates i*offWeight w freq i):=by
 have hL:=site_low_mass w freq W J2 hW hw hOff hMoment hJ
 have hP:=OrderedRing.mul_le_mul_of_nonneg_left hL hg
 have hc:∀i,gamma*lowWeight w freq W i≤rates i*offWeight w freq i:=by
   intro i
   unfold lowWeight offWeight
   by_cases hf:freq i=0
   · simp [hf];grind
   · simp only [hf,if_false]
     by_cases hlow:freq i*freq i≤W*W
     · simp only [hlow,if_true];exact OrderedRing.mul_le_mul_of_nonneg_right (hRated i hf hlow) (hw i)
     · simp only [hlow,if_false]
       have h:=OrderedRing.mul_nonneg (hr i) (hw i)
       grind
 have hS:=sum_le _ _ hc
 rw[sum_mul] at hS
 grind
theorem sum_const (n:Nat)(a:K):sum n (fun _=>a)=(n:K)*a:=by
 induction n with
 | zero => simp [sum,Semiring.natCast_zero];grind
 | succ n ih => rw[sum,ih,Semiring.natCast_succ];grind
theorem all_sites_hazard {N n:Nat}(w freq rates:Fin N→Fin n→K)(W J2 gamma:K)
 (hW:0<W)(hg:0≤gamma)(hw:∀i j,0≤w i j)(hr:∀i j,0≤rates i j)
 (hRated:∀i j,freq i j≠0→freq i j*freq i j≤W*W→gamma≤rates i j)
 (hOff:∀i,2≤sum n (offWeight (w i) (freq i)))
 (hMoment:∀i,sum n (fun j=>freq i j*freq i j*w i j)≤J2)(hJ:J2≤W*W):
 (N:K)*gamma≤sum N (fun i=>sum n (fun j=>rates i j*offWeight (w i) (freq i) j)):=by
 have hh:∀i:Fin N,gamma≤sum n (fun j=>rates i j*offWeight (w i) (freq i) j):=by
   intro i;exact site_hazard (w i) (freq i) (rates i) W J2 gamma hW hg (hw i) (hr i) (hRated i) (hOff i) (hMoment i) hJ
 have h:=sum_le (fun _=>gamma) _ hh
 rwa[sum_const] at h

-- Input square norms of a Pauli's spectral transition weights.
theorem off_total_from_bloch (x y z:K)(hBloch:x*x+y*y+z*z≤1):
 2≤(1-x*x)+(1-y*y)+(1-z*z):=by grind

-- Spectral frequency labels of a single nonzero resolved jump: simple spectrum
-- implies different source columns cannot contribute to the same target row.
theorem unique_jump_source {D:Nat}(E:Fin D→K)(hSimple:∀i j,E i=E j→i=j)
 (omega:K)(i j k:Fin D)(hi:E k-E i=omega)(hj:E k-E j=omega):i=j:=by
 apply hSimple;grind
theorem unique_jump_target {D:Nat}(E:Fin D→K)(hSimple:∀i j,E i=E j→i=j)
 (omega:K)(i j k:Fin D)(hi:E i-E k=omega)(hj:E j-E k=omega):i=j:=by
 apply hSimple;grind
theorem schmidt_sum_bound {r:Nat}(s:Fin r→K):
 sum r s*sum r s≤(r:K)*normSq s:=by
 have h:=cauchy_sq (fun _=>1) s
 have hd:dot (fun _=>1) s=sum r s:=by
   unfold dot
   have he:(fun i:Fin r=>1*s i)=s:=by funext i;grind
   rw[he]
 have hn:normSq (fun _:Fin r=> (1:K))=(r:K):=by
   unfold normSq
   have he:(fun _:Fin r=> (1:K)*1)=(fun _=>1):=by funext i;grind
   rw[he,sum_const];grind
 rw[hd,hn] at h
 exact h
theorem rank_overlap_cap {r:Nat}(s:Fin r→K)(F Kdim:K)(hK:0<Kdim)
 (hUnit:normSq s=1)(hAmp:Kdim*F≤sum r s*sum r s):
 F≤(r:K)/Kdim:=by
 have h:=schmidt_sum_bound s
 rw[hUnit] at h
 have hInv:0<Kdim⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hK
 have he:Kdim*Kdim⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hh:Kdim*F≤(r:K):=by grind
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right hh (Std.le_of_lt hInv)
 rw[Field.div_eq_mul_inv]
 have hF:Kdim*F*Kdim⁻¹=F:=by
   calc
     _=F*(Kdim*Kdim⁻¹):=by grind
     _=F:=by rw[he];grind
 rwa[hF] at hM
theorem nojump_rank_mixture (p q a F0 F1:K)(hp:0≤p)(hpq:p≤q)(hq:q≤1)
 (ha:0≤a)(ha1:a≤1)(hF0:F0≤1)(hF1:F1≤a):
 p*F0+(1-p)*F1≤a+(1-a)*q:=by
 have hp1:0≤1-p:=by grind
 have h0:=OrderedRing.mul_le_mul_of_nonneg_left hF0 hp
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hF1 hp1
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right hpq (show 0≤1-a by grind)
 grind
end
end ResolvedJumpLoss
#print axioms ResolvedJumpLoss.off_split
#print axioms ResolvedJumpLoss.site_hazard
#print axioms ResolvedJumpLoss.all_sites_hazard
#print axioms ResolvedJumpLoss.unique_jump_source
#print axioms ResolvedJumpLoss.unique_jump_target
#print axioms ResolvedJumpLoss.schmidt_sum_bound
#print axioms ResolvedJumpLoss.rank_overlap_cap
#print axioms ResolvedJumpLoss.nojump_rank_mixture

namespace ResolvedJumpLoss
open Lean.Grind JointAngular
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def resolvedEntry {D:Nat}(E:Fin D→K)(A:Fin D→Fin D→K)(omega:K)(j i:Fin D):K:=
 if E j-E i=omega then A j i else 0
theorem resolved_column_cross_zero {D:Nat}(E:Fin D→K)(hSimple:∀i j,E i=E j→i=j)
 (A B:Fin D→Fin D→K)(omega:K)(i j:Fin D)(hij:i≠j):
 dot (fun k=>resolvedEntry E A omega k i) (fun k=>resolvedEntry E B omega k j)=0:=by
 unfold dot
 have h:(fun k:Fin D=>resolvedEntry E A omega k i*resolvedEntry E B omega k j)=(fun _=>0):=by
   funext k;unfold resolvedEntry
   by_cases hi:E k-E i=omega
   · by_cases hj:E k-E j=omega
     · exact False.elim (hij (unique_jump_source E hSimple omega i j k hi hj))
     · simp [hi,hj];grind
   · simp [hi];grind
 rw[h,sum_zero]
theorem resolved_column_gram_offdiag {D:Nat}(E:Fin D→K)(hSimple:∀i j,E i=E j→i=j)
 (Ar Ai:Fin D→Fin D→K)(omega:K)(i j:Fin D)(hij:i≠j):
 (dot (fun k=>resolvedEntry E Ar omega k i) (fun k=>resolvedEntry E Ar omega k j)+
  dot (fun k=>resolvedEntry E Ai omega k i) (fun k=>resolvedEntry E Ai omega k j)=0)
 ∧ (dot (fun k=>resolvedEntry E Ar omega k i) (fun k=>resolvedEntry E Ai omega k j)-
    dot (fun k=>resolvedEntry E Ai omega k i) (fun k=>resolvedEntry E Ar omega k j)=0):=by
 rw[resolved_column_cross_zero E hSimple Ar Ar omega i j hij,
    resolved_column_cross_zero E hSimple Ai Ai omega i j hij,
    resolved_column_cross_zero E hSimple Ar Ai omega i j hij,
    resolved_column_cross_zero E hSimple Ai Ar omega i j hij]
 grind

-- Exact squared norm of the commutator column H P - P H in the energy eigenbasis.
def spectralWeight {D:Nat}(Ar Ai:Fin D→Fin D→K)(i j:Fin D):K:=Ar j i*Ar j i+Ai j i*Ai j i
theorem spectral_weight_nonnegative {D:Nat}(Ar Ai:Fin D→Fin D→K)(i j:Fin D):0≤spectralWeight Ar Ai i j:=by
 unfold spectralWeight
 have h1:=square_nonneg (Ar j i);have h2:=square_nonneg (Ai j i);grind
theorem commutator_moment_identity {D:Nat}(E:Fin D→K)(Ar Ai:Fin D→Fin D→K)(i:Fin D):
 pairNorm (fun j=>(E j-E i)*Ar j i) (fun j=>(E j-E i)*Ai j i)
 =sum D (fun j=>(E j-E i)*(E j-E i)*spectralWeight Ar Ai i j):=by
 unfold pairNorm normSq spectralWeight
 rw[←sum_add]
 have h:(fun j:Fin D=>(E j-E i)*Ar j i*((E j-E i)*Ar j i)+
    (E j-E i)*Ai j i*((E j-E i)*Ai j i))=
    (fun j=>(E j-E i)*(E j-E i)*(Ar j i*Ar j i+Ai j i*Ai j i)):=by funext j;grind
 rw[h]
end
end ResolvedJumpLoss
#print axioms ResolvedJumpLoss.resolved_column_gram_offdiag
#print axioms ResolvedJumpLoss.commutator_moment_identity
