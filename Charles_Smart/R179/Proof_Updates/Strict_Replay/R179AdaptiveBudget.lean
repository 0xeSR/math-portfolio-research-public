import Std
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace R179AdaptiveBudget
open Lean.Grind
set_option maxHeartbeats 0
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableRel ((· < ·) : K → K → Prop)]
local instance : NatCast K := Semiring.natCast

def cap (x T:K):K:=if x<T then x else T

theorem cap_step (x h T:K) (hh:0≤h) : cap (x+h) T-cap x T≤h:=by
 unfold cap
 split <;> split <;> grind

theorem cap_const (x h T:K)(hh:0≤h)(hx:T≤x):cap (x+h) T=cap x T:=by
 unfold cap
 split <;> split <;> grind

-- Metric distances (d,b,c,v) from base; scalar gain x.
structure Budget (a e η T x d b c v:K) : Prop where
 gain : 0≤x
 disp : a*d≤x
 drift : b+c≤e*x
 var : v≤(1+e)*x-η*cap x T

-- Addition of a legal cone step. The initial strict Lipschitz loss is
-- used precisely while x<T, and afterward the cap is frozen.
theorem extend (a e η T x d b c v h l db dc dv d' b' c' v':K)
 (ha:0≤a)(he:0≤e)(hη:0≤η)(hh:0<h)
 (hold:Budget a e η T x d b c v)
 (hstep:a*l≤h)(hB:db+dc≤e*h)
 (hD:d'≤d+l)(hb:b'≤b+db)(hc:c'≤c+dc)(hv:v'≤v+dv)
 (hvar:if x<T then dv≤(1-η)*h else dv≤(1+e)*h):
 Budget a e η T (x+h) d' b' c' v':=by
 constructor
 · have := hold.gain
   grind
 · have hm:=OrderedRing.mul_le_mul_of_nonneg_left hD ha
   have := hold.disp
   grind
 · have := hold.drift
   grind
 · have ho:=hold.var
   by_cases hx:x<T
   · have hre:dv≤(1-η)*h:=by simpa [hx] using hvar
     have hcap:=cap_step x h T (Std.le_of_lt hh)
     have hp:=OrderedRing.mul_le_mul_of_nonneg_left hcap hη
     have hp2:=OrderedRing.mul_nonneg he (Std.le_of_lt hh)
     grind
   · have hre:dv≤(1+e)*h:=by simpa [hx] using hvar
     have hcap:=cap_const x h T (Std.le_of_lt hh) (by grind)
     grind

-- A compactness interface supplies a maximizer of the closed reachability
-- budgets. If interior states admit a strictly improving step preserving
-- admissibility, the selected maximizer is on the boundary.
theorem boundary_exit {X:Type} (A interior boundary:X→Prop) (gain:X→K)
 (hmax:∃x,A x ∧ ∀y,A y→gain y≤gain x)
 (hpartition:∀x,A x→interior x∨boundary x)
 (hstep:∀x,A x→interior x→∃y,A y∧gain x<gain y):
 ∃x,A x∧boundary x:=by
 obtain ⟨x,hx,hm⟩:=hmax
 rcases hpartition x hx with hi|hb
 · obtain ⟨y,hy,hgt⟩:=hstep x hx hi
   have := hm y hy
   grind
 · exact ⟨x,hx,hb⟩

theorem initial_region (a r x d:K) (ha:0<a)(hr:0<r)
 (hd:a*d≤x)(hx:x<a*r/2): d<r/2:=by
 by_cases h:d<r/2
 · exact h
 · have h1:=OrderedRing.mul_le_mul_of_nonneg_left (show r/2≤d by grind) (Std.le_of_lt ha)
   grind

theorem saturated_boundary (a r x d:K) (ha:0<a)(hr:0<r)
 (hd:a*d≤x)(hb:r≤d):cap x (a*r/2)=a*r/2:=by
 have h:=OrderedRing.mul_le_mul_of_nonneg_left hb (Std.le_of_lt ha)
 have h2:=OrderedRing.mul_pos ha hr
 unfold cap
 split <;> grind

-- Endpoint conflict after adding forward and backward variations. The
-- total scalar gain is the difference of boundary scalar values.
theorem endpoint_bound (C e η T dp dm W V U:K)
 (he:0≤e)(hC:0≤C)(hp:0≤dp)(hm:0≤dm)(hW:dp+dm≤W)
 (hv:V≤(1+e)*dp-η*T+((1+e)*dm-η*T))
 (hu:dp+dm-C*e*(dp+dm)≤U)(hb:U=V):
 2*η*T≤(C+1)*e*W:=by
 have hCe:=OrderedRing.mul_nonneg (show 0≤C+1 by grind) he
 have :=OrderedRing.mul_le_mul_of_nonneg_left hW hCe
 grind

-- The ε-step endpoint bound cannot hold for every positive real/field ε.
theorem arbitrarily_small_impossible (C η T W:K)
 (hC:0≤C)(hη:0<η)(hT:0<T)(hW:0≤W)
 (h:∀e:K,0<e→2*η*T≤(C+1)*e*W):False:=by
 let D:K:=(C+1)*W
 let e:K:=η*T/(D+1)
 have hD:0≤D:=OrderedRing.mul_nonneg (show 0≤C+1 by grind) hW
 have hD1:0<D+1:=by grind
 have hN:0<η*T:=OrderedRing.mul_pos hη hT
 have heq:e*(D+1)=η*T:=by
   dsimp [e]
   grind
 have he:0<e:=by
   by_cases hpos:0<e
   · exact hpos
   · have hm:=OrderedRing.mul_le_mul_of_nonneg_right (show e≤0 by grind) (Std.le_of_lt hD1)
     grind
 have hmain:=h e he
 have hbound:2*η*T≤D*e:=by dsimp [D];grind
 grind

def vmax (x y:K):K:=if x<y then y else x

theorem vmax_left (x y:K):x≤vmax x y:=by unfold vmax;split <;> grind
theorem vmax_right (x y:K):y≤vmax x y:=by unfold vmax;split <;> grind

-- Integrated two-boundary contradiction. The interface contains actual
-- compactness/maximizer, metric endpoint inequalities and tiny cone-step
-- extension rather than assuming the conclusion of tightness.
theorem adaptive_fan_impossible {X:Type}
 (A:K→Bool→X→Prop)(interior boundary:X→Prop)
 (gain:Bool→X→K)(d b c v:X→K)
 (a r η C W:K)(ha:0<a)(hr:0<r)(hη:0<η)(hC:0≤C)(hW:0≤W)
 (hmax:∀e:K,0<e→∀s:Bool,∃x,A e s x ∧ ∀y,A e s y→gain s y≤gain s x)
 (hpart:∀e s x,A e s x→interior x∨boundary x)
 (hstep:∀e:K,0<e→∀s x,A e s x→interior x→∃y,A e s y∧gain s x<gain s y)
 (hbudget:∀e s x,A e s x→Budget a e η (a*r/2) (gain s x) (d x) (b x) (c x) (v x))
 (hbd:∀x,boundary x→r≤d x)
 (hends:∀e x y,A e true x→A e false y→boundary x→boundary y→
  gain true x+gain false y≤W ∧
  ∃S:K, S≤v x+v y ∧ gain true x+gain false y-C*e*(gain true x+gain false y)≤S):
 False:=by
 apply arbitrarily_small_impossible C η (a*r/2) W hC hη
 · have := OrderedRing.mul_pos ha hr
   grind
 · exact hW
 · intro e he
   obtain ⟨x,hx,hxb⟩:=boundary_exit (A e true) interior boundary (gain true) (hmax e he true) (hpart e true) (hstep e he true)
   obtain ⟨y,hy,hyb⟩:=boundary_exit (A e false) interior boundary (gain false) (hmax e he false) (hpart e false) (hstep e he false)
   have bx:=hbudget e true x hx
   have byy:=hbudget e false y hy
   have hcx:=saturated_boundary a r (gain true x) (d x) ha hr bx.disp (hbd x hxb)
   have hcy:=saturated_boundary a r (gain false y) (d y) ha hr byy.disp (hbd y hyb)
   obtain ⟨hs, S, hupper, hlower⟩:=hends e x y hx hy hxb hyb
   have hxv:=bx.var
   have hyv:=byy.var
   rw [hcx] at hxv
   rw [hcy] at hyv
   apply endpoint_bound C e η (a*r/2) (gain true x) (gain false y) W S S (Std.le_of_lt he) hC bx.gain byy.gain hs
   · grind
   · exact hlower
   · rfl

-- Product fan horizontal threshold. No smoothness or flow hypothesis.
theorem product_horizontal (X:Type) (f v h:X→K) (M L:K)
 (hM:0≤M)(hL:0≤L)
 (slope:∀x,h x≤v x)
 (noincrease:∀x,vmax (f x) L < v x→v x≤M)
 (x:X)(hx:h x<f x)(hLx:L<f x)(hMx:M<f x):
 h x<f x ∧ vmax M L<f x ∧ ∀y,f y<h y→h y≤vmax M L:=by
 refine ⟨hx,?_,?_⟩
 · unfold vmax
   split <;> grind

 intro y hy
 by_cases hb:h y≤L
 · exact Std.le_trans hb (vmax_right M L)
 · have hmax:vmax (f y) L<v y:=by
     have hv:=slope y
     unfold vmax
     split <;> grind
   exact Std.le_trans (Std.le_trans (slope y) (noincrease y hmax)) (vmax_left M L)

#print axioms extend
#print axioms boundary_exit
#print axioms endpoint_bound
#print axioms arbitrarily_small_impossible
#print axioms adaptive_fan_impossible
#print axioms product_horizontal
end R179AdaptiveBudget
