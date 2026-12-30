import NeedleAbort
namespace NeedlePrincipal
open Lean.Grind NeedleGap NeedleGeometry NeedleAbort
variable {K X:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast
theorem dyadic_cover (a:Nat→K)(k:Nat)(sig:K)(hStep:∀j,a j=2*a (j+1))
    (hPos:0≤sig)(h0:sig≤a 0)(hk:a k≤sig):
    ∃j,j≤k∧a j≤sig∧sig≤2*a j:=by
  induction k with
  | zero =>
    have eq:a 0=sig:=by grind
    exact ⟨0,by omega, hk,by grind⟩
  | succ k ih =>
    by_cases h:a k≤sig
    · obtain ⟨j,hj,h1,h2⟩:=ih h
      exact ⟨j,by omega,h1,h2⟩
    · have hc:=hStep k
      exact ⟨k+1,by omega,hk,by grind⟩
theorem trace_energy (cube needle trace path n:K)(hn:2≤n)(hC:0≤cube)(hN:0≤needle)
    (hTrace:trace≤4*cube)(hPath:path≤(n+2)*needle/8):
    cube+2*trace+2*path≤(2*n+6)*(cube+needle):=by
  have h1:=OrderedRing.mul_nonneg (show 0≤2*n-3 by grind) hC
  have h2:=OrderedRing.mul_nonneg (show 0≤(7*n+22)/4 by grind) hN
  grind
theorem surface_bound (n weighted:K)(hn:2≤n)(hW:weighted≤(n-1)/2+1/3):
    2*n+weighted≤3*n:=by grind
theorem actual_inner_abort {X:Type}(D:EventModel K X)(G:X→Prop)
  (p:X→K)(N k:Nat)(vol U w s sig dim:K)
  (hV:0<vol∧vol≤2)(hU:w*s/24≤U)(hw:0<w)(hs:sig/2≤s)(hSig:0<sig)
  (hdim:0<dim)(hwidth:1/dim≤w)
  (hit:X→Fin k→K)(tail:X→K)
  (hP:∀x,0≤p x∧p x≤1)
  (hProd:∀x,G x→p x≤product k (hit x)+tail x)
  (hHit:∀x,G x→∀i,0≤hit x i∧hit x i≤97/100)
  (hTail:∀x,G x→tail x≤powN (97/100:K) k)
  (hBudget:(N:K)*(2*powN (97/100:K) k)≤1/2)
  (hCap:2*powN (97/100:K) k≤1)
  (hGood:(2*U/5/vol)/2≤D.I (region G)):
  sig/(960*dim)≤D.I (fun x=>powN (1-p x) N):=by
  have H:=good_stationary_mass vol U w s sig dim hV hU hw hs hSig hdim hwidth
  have Hg:sig/(480*dim)≤D.I (region G):=by grind
  apply actual_stationary_abort D G p N (2*powN (97/100:K) k) sig dim hP hCap _ hBudget Hg
  intro x hx
  have p1:=product_acceptance (hit x) (97/100:K) (by grind) (hHit x hx)
  have p2:=hProd x hx
  have p3:=hTail x hx
  grind
end NeedlePrincipal
#print axioms NeedlePrincipal.dyadic_cover
#print axioms NeedlePrincipal.trace_energy
#print axioms NeedlePrincipal.surface_bound
#print axioms NeedlePrincipal.actual_inner_abort
