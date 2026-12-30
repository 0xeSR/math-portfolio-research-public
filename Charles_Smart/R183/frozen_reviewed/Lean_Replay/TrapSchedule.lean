import TrapPrincipal
namespace TrapSchedule
open Lean.Grind LinearTraps TrapRetention TrapField TrapBarriers TrapComparison TrapPrincipal
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast
structure SchedulePower (K:Type)[Field K][LE K][LT K] extends RadialPower K where
 logExp:∀x,log (exp x)=x
 addExp:∀r a b,0<r→pow r (a+b)=pow r a*pow r b
 one:∀r,0<r→pow r 1=r
 zero:∀r,0<r→pow r 0=1
 tower:∀r a b,0<r→pow (pow r a) b=pow r (a*b)
theorem sum_mono (n:Nat)(f g:Nat→K)(h:∀k,k<n→f k≤g k):sumN n f≤sumN n g:=by
 induction n with
 | zero=>simp[sumN]
 | succ n ih=>
   have h1:=ih (fun k hk=>h k (by omega))
   have h2:=h n (by omega)
   simp only[sumN]
   grind
def BoundedSums (f:Nat→K):Prop:=∃B:K,∀n,sumN n f≤B
theorem sums_domination (f g:Nat→K)(h:∀k,f k≤g k)(hG:BoundedSums g):BoundedSums f:=by
 obtain ⟨B,hB⟩:=hG
 exact ⟨B,fun n=>Std.le_trans (sum_mono n f g (fun k _=>h k)) (hB n)⟩
theorem sums_add (f g:Nat→K)(h:BoundedSums f)(h':BoundedSums g):BoundedSums (fun k=>f k+g k):=by
 obtain ⟨B,hB⟩:=h
 obtain ⟨C,hC⟩:=h'
 refine ⟨B+C,?_⟩
 intro n
 rw[sum_add]
 have h1:=hB n
 have h2:=hC n
 grind
theorem sums_scale (f:Nat→K)(c:K)(hc:0≤c)(h:BoundedSums f):BoundedSums (fun k=>c*f k):=by
 obtain ⟨B,hB⟩:=h
 refine ⟨c*B,?_⟩
 intro n
 rw[sum_scale]
 exact OrderedRing.mul_le_mul_of_nonneg_left (hB n) hc
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem power_exp (E:SchedulePower K)(x a:K):E.pow (E.exp x) a=E.exp (a*x):=by rw[E.powExp _ _ (E.expPos _),E.logExp]
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem first_core_moment (E:SchedulePower K)(k d p:K):
 E.pow (E.exp (k*k)) (-d)*E.pow (E.exp (-(k*k)-k)) (-p)=E.exp (-(d-p)*k*k+p*k):=by
 rw[power_exp,power_exp,←E.expAdd]
 congr 1
 grind
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem second_core_moment (E:SchedulePower K)(R k d p:K)(hR:0<R):
 E.pow R (-d)*E.pow (E.pow R (-1-2/k)) (-p)=E.pow R (-d+p+2*p/k):=by
 rw[E.tower _ _ _ hR,←E.addExp _ _ _ hR]
 congr 1
 grind
theorem scale_cancel (L R b d P X:K)(hl:0<L)(hr:0<R)(hb:0<b)(hd:0<d)(hp:0<P)
 (hL2:L*L=P*(R*R)):
 source L*(R*R*b*X/(2*d*b))=X/(32*d*P):=by
 have hA:0<4*L:=OrderedRing.mul_pos (by grind) hl
 have hB:0<2*d*b:=OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) hd) hb
 have hC:0<32*d*P:=OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) hd) hp
 have h1:(4*L)*(4*L)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h2:(2*d*b)*(2*d*b)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h3:(32*d*P)*(32*d*P)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hD:0<R*R:=OrderedRing.mul_pos hr hr
 have h4:(R*R)*(R*R)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h5:0<P*(R*R):=OrderedRing.mul_pos hp hD
 unfold source sq
 grind
theorem first_height_exact (E:SchedulePower K)(k d R b L a:K)(hk:0<k)(hd:0<d)
 (hR:R=E.exp (k*k))(hb:b=E.exp (-(k*k)-k))(hL:L=E.pow k a*R):
 source L*(R*E.pow R (-(k*k)⁻¹)/(2*d*b))=E.exp (k-1)/(32*d*E.pow k (2*a)):=by
 have hk2:0<k*k:=OrderedRing.mul_pos hk hk
 have hK:k*k*(k*k)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hR0:0<R:=by rw[hR];exact E.expPos _
 have hb0:0<b:=by rw[hb];exact E.expPos _
 have hp:0<E.pow k a:=E.pos _ _ hk
 have hp2:0<E.pow k (2*a):=E.pos _ _ hk
 have hL0:0<L:=by rw[hL];exact OrderedRing.mul_pos hp hR0
 have hP:E.pow R (-(k*k)⁻¹)=E.exp (-1):=by
   rw[hR,power_exp]
   congr 1
   grind
 have hB:R*b=E.exp (-k):=by
   rw[hR,hb,←E.expAdd]
   congr 1
   grind
 have hX:E.exp (-k)*E.exp (k-1)=E.exp (-1):=by
   rw[←E.expAdd]
   congr 1
   grind
 have hL2:L*L=E.pow k (2*a)*(R*R):=by
   rw[hL,show 2*a=a+a by grind,E.addExp _ _ _ hk]
   grind
 rw[hP]
 have hEq:R*E.exp (-1)=R*R*b*E.exp (k-1):=by rw[←hX,←hB];grind
 rw[hEq]
 exact scale_cancel L R b d _ _ hL0 hR0 hb0 hd hp2 hL2
theorem second_height_exact (E:SchedulePower K)(k d R L a:K)(hk:0<k)(hd:0<d)(hR:0<R)
 (hL:L=E.pow k a*R):
 source L*(R*E.pow R (-1/k)/(2*d*E.pow R (-1-2/k)))=E.pow R (1/k)/(32*d*E.pow k (2*a)):=by
 have hB:=E.pos R (-1-2/k) hR
 have hp:=E.pos k a hk
 have hp2:=E.pos k (2*a) hk
 have hL0:0<L:=by rw[hL];exact OrderedRing.mul_pos hp hR
 have hP:R*E.pow R (-1/k)=E.pow R (1-1/k):=by
   have h:=E.addExp R 1 (-1/k) hR
   rw[E.one R hR] at h
   rw[←h]
   congr 1
   grind
 have hQ:E.pow R (-1-2/k)*(R*R*E.pow R (1/k))=E.pow R (1-1/k):=by
   have h1:R*R=E.pow R 2:=by rw[show (2:K)=1+1 by grind,E.addExp _ _ _ hR,E.one _ hR]
   rw[h1,←E.addExp _ _ _ hR,←E.addExp _ _ _ hR]
   congr 1
   grind
 have hL2:L*L=E.pow k (2*a)*(R*R):=by
   rw[hL,show 2*a=a+a by grind,E.addExp _ _ _ hk]
   grind
 rw[hP,←hQ]
 have he:E.pow R (-1-2/k)*(R*R*E.pow R (1/k))=R*R*E.pow R (-1-2/k)*E.pow R (1/k):=by grind
 rw[he]
 exact scale_cancel L R _ d _ _ hL0 hR hB hd hp2 hL2
#print axioms TrapSchedule.first_core_moment
#print axioms TrapSchedule.second_core_moment
#print axioms TrapSchedule.first_height_exact
#print axioms TrapSchedule.second_height_exact

-- The only scalar series interfaces here are the standard positive-index
-- geometric and p-series convergence facts; no event sum is assumed.
structure RealSeries (E:SchedulePower K):Prop where
 geometric:∀c:K,0<c→BoundedSums (fun k=>E.exp (-c*((k+1:Nat):K)))
 pseries:∀a:K,a< -1→BoundedSums (fun k=>E.pow ((k+1:Nat):K) a)
 expDom:∀a c:K,0<c→Diverges (fun k=>E.exp (c*((k+1:Nat):K))/E.pow ((k+1:Nat):K) a)
 natUnbounded:∀a:K,eventually (fun k=>a<((k+1:Nat):K))
theorem first_event_sums (E:SchedulePower K)(T:RealSeries E)(f g:Nat→K)(c C s:K)
 (hc:0<c)(hC:0≤C)(hs:3<s)
 (hNo:∀k,f k≤E.exp (-c*((k+1:Nat):K)))
 (hBad:∀k,g k≤C*E.pow ((k+1:Nat):K) (2-s)):
 BoundedSums f∧BoundedSums g:=
 ⟨sums_domination _ _ hNo (T.geometric c hc),
  sums_domination _ _ hBad (sums_scale _ C hC (T.pseries (2-s) (by grind)))⟩
theorem second_event_sum (E:SchedulePower K)(T:RealSeries E)(f:Nat→K)(C s:K)(hC:0≤C)(hs:2<s)
 (hHigher:∀k,f k≤C*E.pow ((k+1:Nat):K) (1-s)):
 BoundedSums f:=
 sums_domination _ _ hHigher (sums_scale _ C hC (T.pseries (1-s) (by grind)))
omit [OrderedRing K] in
theorem second_growth_from_choice (E:SchedulePower K)(T:RealSeries E)(g:Nat→K)
 (h:∀k,((k+1:Nat):K)≤g k):Diverges g:=by
 intro a
 obtain ⟨N,hN⟩:=T.natUnbounded a
 exact ⟨N,fun k hk=>Std.lt_of_lt_of_le (hN k hk) (h k)⟩
#print axioms TrapSchedule.first_event_sums
#print axioms TrapSchedule.second_event_sum
#print axioms TrapSchedule.second_growth_from_choice

theorem first_growth (E:SchedulePower K)(T:RealSeries E)(a d:K)(hd:0<d):
 Diverges (fun k=>E.exp (((k+1:Nat):K)-1)/(32*d*E.pow ((k+1:Nat):K) a)):=by
 let C:=32*d/E.exp (-1)
 have hC:0<C:=div_pos _ _ (OrderedRing.mul_pos (by grind) hd) (E.expPos _)
 intro b
 obtain ⟨N,hN⟩:=T.expDom a 1 (by grind) (C*b)
 refine ⟨N,?_⟩
 intro k hk
 have hh:=hN k hk
 let x:K:=((k+1:Nat):K)
 have h2k:∀n:Nat,0≤(n:K):=by
   intro n
   induction n with
   | zero=>rw[Semiring.natCast_zero];grind
   | succ n ih=>rw[Semiring.natCast_succ];grind
 have hx:0<x:=by
   unfold x
   rw[Semiring.natCast_succ]
   have h2:=h2k k
   grind
 have hP:0<E.pow x a:=E.pos _ _ hx
 have hS:0<32*d:=OrderedRing.mul_pos (by grind) hd
 have hE:=E.expPos (-1)
 have h1:=OrderedRing.mul_lt_mul_of_pos_right hh (E.exp (-1) |> fun _=>hE)
 have h2:=OrderedRing.mul_lt_mul_of_pos_right h1 (Field.IsOrdered.inv_pos_iff.mpr hS)
 have hCan:E.exp (-1)*(E.exp (-1))⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hCan2:(32*d)*(32*d)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hEw:E.exp (x-1)=E.exp x*E.exp (-1):=by rw[←E.expAdd];congr 1;grind
 have hIL:(32*d*E.pow x a)⁻¹=(32*d)⁻¹*(E.pow x a)⁻¹:=by
   have h3:0<32*d*E.pow x a:=OrderedRing.mul_pos hS hP
   have h4:(32*d*E.pow x a)*(32*d*E.pow x a)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have h5:E.pow x a*(E.pow x a)⁻¹=1:=Field.mul_inv_cancel (by grind)
   grind
 change b<E.exp (x-1)/(32*d*E.pow x a)
 rw[hEw,Field.div_eq_mul_inv,hIL]
 change (C*b)*E.exp (-1)*(32*d)⁻¹ < (E.exp (1*x)/E.pow x a)*E.exp (-1)*(32*d)⁻¹ at h2
 unfold C at h2
 have h3:(32*d/E.exp (-1)*b)*E.exp (-1)*(32*d)⁻¹=b:=by grind
 rw[h3,show 1*x=x by grind] at h2
 have he:E.exp x/E.pow x a*E.exp (-1)*(32*d)⁻¹=E.exp x*E.exp (-1)*((32*d)⁻¹*(E.pow x a)⁻¹):=by grind
 rwa[he] at h2
end TrapSchedule
#print axioms TrapSchedule.first_growth

