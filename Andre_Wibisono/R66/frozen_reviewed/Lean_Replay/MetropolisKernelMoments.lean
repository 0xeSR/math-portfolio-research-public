import MetropolisRecurrence
namespace MetropolisKernelMoments
open Lean.Grind GaussianMetropolis MetropolisRecurrence
variable {K X Y:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast
def first (Ix:PositiveIntegral K X)(g:X→Y→K)(f:X→K)(y:Y):K:=Ix.I (fun x=>f x*g x y)
def second (Ix:PositiveIntegral K X)(g:X→Y→K)(f:X→K)(y:Y):K:=Ix.I (fun x=>f x*f x*g x y)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem row_identity (Ix:PositiveIntegral K X)(g:X→Y→K)(f:X→K)(x:X)(y:Y):
    Ix.I (fun z=>(f x-f z)*(f x-f z)*g x y*g z y)
       =f x*f x*g x y*mass Ix g y + (-2*f x*g x y)*first Ix g f y+g x y*second Ix g f y:=by
  have E:(fun z=>(f x-f z)*(f x-f z)*g x y*g z y)
        =(fun z=>f x*f x*g x y*g z y+(-2*f x*g x y)*(f z*g z y)+g x y*(f z*f z*g z y)):=by
    funext z;grind
  rw [E,Ix.add,Ix.add,Ix.scale,Ix.scale,Ix.scale]
  rfl
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem conditional_variance_identity (Ix:PositiveIntegral K X)(g:X→Y→K)(f:X→K)(y:Y):
    jointSq Ix g f y=2*(mass Ix g y*second Ix g f y-first Ix g f y*first Ix g f y):=by
  unfold jointSq
  have E:(fun x=>Ix.I (fun z=>(f x-f z)*(f x-f z)*g x y*g z y))
       =(fun x=>mass Ix g y*(f x*f x*g x y)+(-2*first Ix g f y)*(f x*g x y)+second Ix g f y*g x y):=by
    funext x
    rw [row_identity]
    grind
  rw [E,Ix.add,Ix.add,Ix.scale,Ix.scale,Ix.scale]
  change mass Ix g y*second Ix g f y + (-2*first Ix g f y)*first Ix g f y +second Ix g f y*mass Ix g y=_
  grind
theorem chi_final (v:Nat→K)(c target:K)(T:Nat)
    (hTarget:0<target)(hc:0≤c)(hT:target⁻¹≤(T:K)*c)
    (hMono:∀j,v (j+1)≤v j)
    (hRec:∀j,target<v j→v (j+1)≤v j-c*v j*v j):
    v T≤target:=by
  by_cases done:v T≤target
  · exact done
  · have all:∀j,j≤T→target<v j:=by
      intro j hj
      have mon:∀k,j≤k→v k≤v j:=by
        intro k hk
        induction k with
        | zero =>
          have eq:j=0:=by omega
          rw [eq]
          grind
        | succ k ih =>
          by_cases eq:j=k+1
          · rw [eq];grind
          · have hjk:j≤k:=by omega
            have I:=ih hjk
            have J:=hMono k
            grind
      have H:=mon T hj
      grind
    have pos:∀j,j≤T→0<v j:=fun j hj=>by have H:=all j hj;grind
    have R:=reciprocal_telescope v c T pos hc (fun j hj=>hRec j (all j (by omega)))
    have v0:0<(v 0)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (pos 0 (by omega))
    have A:target⁻¹<(v T)⁻¹:=by grind
    have V:target<v T:=all T (by omega)
    have tInv:0<target⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hTarget
    have vInv:0<(v T)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (pos T (by omega))
    have p:0<target*v T:=OrderedRing.mul_pos hTarget (pos T (by omega))
    have C:=OrderedRing.mul_lt_mul_of_pos_left A p
    have E1:target*v T*target⁻¹=v T:=by grind
    have E2:target*v T*(v T)⁻¹=target:=by
      have nz:v T≠0:=by have h:=pos T (by omega);grind
      grind
    rw [E1,E2] at C
    grind
end MetropolisKernelMoments
#print axioms MetropolisKernelMoments.conditional_variance_identity
#print axioms MetropolisKernelMoments.chi_final
