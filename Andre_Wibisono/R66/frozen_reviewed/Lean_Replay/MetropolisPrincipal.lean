import MetropolisKernelMoments
namespace MetropolisPrincipal
open Lean.Grind GaussianMetropolis MetropolisRecurrence MetropolisKernelMoments
variable {K X Y:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast
def proximal (Ix:PositiveIntegral K X)(Jy:PositiveIntegral K Y)(g:X→Y→K)(f:X→K):K:=
 Jy.I (fun y=>jointSq Ix g f y/(mass Ix g y*mass Ix g y))/2
def metropolis (Ix:PositiveIntegral K X)(Jy:PositiveIntegral K Y)(g:X→Y→K)(f:X→K):K:=
 Jy.I (fun y=>jointSq Ix g f y/mass Ix g y)/2
noncomputable def acceptTail (Ix:PositiveIntegral K X)(Jy:PositiveIntegral K Y)(g:X→Y→K)(tau:K):K:=
 Jy.I (fun y=>indicator (mass Ix g y<tau) 1)
theorem actual_lazy_mix (Ix:PositiveIntegral K X)(Jy:PositiveIntegral K Y)(g:X→Y→K)
    (f:Nat→X→K)(v:Nat→K)(C h M alpha E target c:K)(T:Nat)
    (hC:0<C)(hh:0<h)(hM:0<M)(hA:0<alpha)(hE:0<E)(hTarget:0<target)
    (hc:0≤c)(cID:c=h*h/(8*E*alpha*(C+h)*(C+h)*M*M))
    (hTime:target⁻¹≤(T:K)*c)
    (hg:∀x y,0≤g x y)(hp:∀y,0<mass Ix g y)
    (hOsc:∀t x z,-M≤f t x-f t z∧f t x-f t z≤M)
    (hMono:∀t,v (t+1)≤v t)
    (hGap:∀t,h*v t/(C+h)≤proximal Ix Jy g (f t))
    (hLazy:∀t,metropolis Ix Jy g (f t)/2≤v t-v (t+1))
    (hTail:∀t,target<v t→
      let delta:=h*v t/((C+h)*M*M)
      let tau:=delta/(2*E*alpha)
      0<tau∧acceptTail Ix Jy g tau≤delta):
    v T≤target:=by
  apply chi_final v c target T hTarget hc hTime hMono
  intro t hv
  let delta:=h*v t/((C+h)*M*M)
  let tau:=delta/(2*E*alpha)
  have H:=hTail t hv
  change 0<tau∧acceptTail Ix Jy g tau≤delta at H
  have comp:=actual_form_comparison Ix Jy g (f t) M tau (show 0≤M by grind) H.1 hg hp (hOsc t)
  have S:=recurrence_step C h M alpha E (v t) (v (t+1)) (acceptTail Ix Jy g tau)
     (proximal Ix Jy g (f t)) (metropolis Ix Jy g (f t)) delta tau
     hC hh hM hA hE (show 0<v t by grind) rfl rfl H.1 (hGap t) comp H.2 (hLazy t)
  have Eq:c*v t*v t=h*h*v t*v t/(8*E*alpha*(C+h)*(C+h)*M*M):=by rw [cID];grind
  rw [Eq]
  exact S
end MetropolisPrincipal
#print axioms MetropolisPrincipal.actual_lazy_mix
