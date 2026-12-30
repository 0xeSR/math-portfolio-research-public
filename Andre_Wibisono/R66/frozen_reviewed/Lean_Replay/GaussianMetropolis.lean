import Std
namespace GaussianMetropolis
open Lean.Grind
variable {K X Y:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
noncomputable local instance (p:Prop):Decidable p:=Classical.propDecidable p
structure PositiveIntegral (K X:Type)[Field K][LE K] where
  I:(X→K)→K
  add:∀f g,I (fun x=>f x+g x)=I f+I g
  scale:∀a f,I (fun x=>a*f x)=a*I f
  mono:∀f g,(∀x,f x≤g x)→I f≤I g
theorem mul_cancel_pos (a b c:K)(hc:0<c)(h:c*a≤c*b):a≤b:=by
  by_cases he:a≤b
  · exact he
  · have hh:=OrderedRing.mul_lt_mul_of_pos_left (show b<a by grind) hc
    grind
theorem square_nonneg (a:K):0≤a*a:=by
  by_cases h:0≤a
  · exact OrderedRing.mul_nonneg h h
  · have p:=OrderedRing.mul_nonneg (show 0≤-a by grind) (show 0≤-a by grind)
    grind
theorem square_bound (a M:K)(_hM:0≤M)(h:-M≤a∧a≤M):a*a≤M*M:=by
  have hp:=OrderedRing.mul_nonneg (show 0≤M-a by grind) (show 0≤M+a by grind)
  grind
def mass (Ix:PositiveIntegral K X)(g:X→Y→K)(y:Y):K:=Ix.I (fun x=>g x y)
def jointSq (Ix:PositiveIntegral K X)(g:X→Y→K)(f:X→K)(y:Y):K:=
 Ix.I (fun x=>Ix.I (fun z=>(f x-f z)*(f x-f z)*g x y*g z y))
theorem jointSq_nonneg (Ix:PositiveIntegral K X)(g:X→Y→K)(f:X→K)(y:Y)
    (hg:∀x,0≤g x y):0≤jointSq Ix g f y:=by
  have hz:Ix.I (fun _=>0)=0:=by
    have H:=Ix.scale 0 (fun _=>0)
    have E:(fun _ : X=>0*(0:K))=(fun _=>0):=by funext z;grind
    rw [E] at H
    grind
  have inn:∀x,0≤Ix.I (fun z=>(f x-f z)*(f x-f z)*g x y*g z y):=by
    intro x
    rw [←hz]
    apply Ix.mono
    intro z
    have a:=OrderedRing.mul_nonneg (square_nonneg (f x-f z)) (hg x)
    exact OrderedRing.mul_nonneg a (hg z)
  rw [←hz]
  exact Ix.mono _ _ inn
theorem jointSq_upper (Ix:PositiveIntegral K X)(g:X→Y→K)(f:X→K)(M:K)(y:Y)
    (hM:0≤M)(hg:∀x,0≤g x y)(hOsc:∀x z,-M≤f x-f z∧f x-f z≤M):
    jointSq Ix g f y≤M*M*mass Ix g y*mass Ix g y:=by
  have row:∀x,Ix.I (fun z=>(f x-f z)*(f x-f z)*g x y*g z y)≤M*M*g x y*mass Ix g y:=by
    intro x
    have H:=Ix.mono (fun z=>(f x-f z)*(f x-f z)*g x y*g z y) (fun z=>M*M*g x y*g z y) (by
      intro z
      have h1:=OrderedRing.mul_le_mul_of_nonneg_right (square_bound (f x-f z) M hM (hOsc x z)) (hg x)
      exact OrderedRing.mul_le_mul_of_nonneg_right h1 (hg z))
    rw [Ix.scale] at H
    exact H
  have H:=Ix.mono (fun x=>Ix.I (fun z=>(f x-f z)*(f x-f z)*g x y*g z y)) (fun x=>M*M*g x y*mass Ix g y) row
  have E:(fun x=>M*M*g x y*mass Ix g y)=(fun x=>(M*M*mass Ix g y)*g x y):=by funext x;grind
  rw [E,Ix.scale] at H
  exact H
theorem local_form_bound (q p tau M:K)(hp:0<p)(ht:0<tau)(hq:0≤q)(hu:q≤M*M*p*p):
    q/(p*p) ≤ (q/p)/tau + (if p<tau then M*M else 0) :=by
  classical
  have pinv:0<p⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hp
  have tinv:0<tau⁻¹:=Field.IsOrdered.inv_pos_iff.mpr ht
  have p0:p≠0:=by grind
  have t0:tau≠0:=by grind
  have pp:0<p*p:=OrderedRing.mul_pos hp hp
  have twoI:(p*p)⁻¹=p⁻¹*p⁻¹:=by grind
  have pos:0≤q/p/tau:=by
    have q1:=OrderedRing.mul_nonneg hq (show 0≤p⁻¹ by grind)
    have q2:=OrderedRing.mul_nonneg q1 (show 0≤tau⁻¹ by grind)
    grind
  by_cases h:p<tau
  · rw [if_pos h]
    have I:0≤(p*p)⁻¹:=by
      have hh:=Field.IsOrdered.inv_pos_iff.mpr pp
      grind
    have B:=OrderedRing.mul_le_mul_of_nonneg_right hu I
    have E:M*M*p*p*(p*p)⁻¹=M*M:=by grind
    rw [E] at B
    grind
  · rw [if_neg h]
    have H:tau≤p:=by grind
    have H2:=OrderedRing.mul_le_mul_of_nonneg_right H (show 0≤p⁻¹*tau⁻¹ by
      exact OrderedRing.mul_nonneg (show 0≤p⁻¹ by grind) (show 0≤tau⁻¹ by grind))
    have E1:tau*(p⁻¹*tau⁻¹)=p⁻¹:=by grind
    have E2:p*(p⁻¹*tau⁻¹)=tau⁻¹:=by grind
    rw [E1,E2] at H2
    have qn:0≤q*p⁻¹:=OrderedRing.mul_nonneg hq (show 0≤p⁻¹ by grind)
    have B:=OrderedRing.mul_le_mul_of_nonneg_left H2 qn
    have Q:q/(p*p)=q*(p*p)⁻¹:=by grind
    rw [Q]
    rw [twoI]
    have E:q*(p⁻¹*p⁻¹)=q*p⁻¹*p⁻¹:=by grind
    rw [E]
    grind
noncomputable def indicator (p:Prop)(a:K):K:= if p then a else 0
-- The Y integral is with respect to the smoothed probability law.
theorem actual_form_comparison (Ix:PositiveIntegral K X)(Jy:PositiveIntegral K Y)
    (g:X→Y→K)(f:X→K)(M tau:K)(hM:0≤M)(ht:0<tau)
    (hg:∀x y,0≤g x y)(hp:∀y,0<mass Ix g y)(hOsc:∀x z,-M≤f x-f z∧f x-f z≤M):
    Jy.I (fun y=>jointSq Ix g f y/(mass Ix g y*mass Ix g y))/2 ≤
      (Jy.I (fun y=>jointSq Ix g f y/mass Ix g y)/2)/tau+
      M*M*Jy.I (fun y=>indicator (mass Ix g y<tau) 1)/2 :=by
  classical
  have H:=Jy.mono (fun y=>jointSq Ix g f y/(mass Ix g y*mass Ix g y))
    (fun y=>(jointSq Ix g f y/mass Ix g y)/tau+M*M*indicator (mass Ix g y<tau) 1) (by
      intro y
      have h:=local_form_bound (jointSq Ix g f y) (mass Ix g y) tau M (hp y) ht
         (jointSq_nonneg Ix g f y (fun x=>hg x y)) (jointSq_upper Ix g f M y hM (fun x=>hg x y) hOsc)
      by_cases hh:mass Ix g y<tau
      · simp [indicator,hh] at h ⊢
        grind
      · simp [indicator,hh] at h ⊢
        grind)
  have E:(fun y=>jointSq Ix g f y/mass Ix g y/tau)=(fun y=>tau⁻¹*(jointSq Ix g f y/mass Ix g y)):=by
    funext y;grind
  rw [Jy.add,E,Jy.scale,Jy.scale] at H
  grind
end GaussianMetropolis
#print axioms GaussianMetropolis.jointSq_nonneg
#print axioms GaussianMetropolis.jointSq_upper
#print axioms GaussianMetropolis.actual_form_comparison
