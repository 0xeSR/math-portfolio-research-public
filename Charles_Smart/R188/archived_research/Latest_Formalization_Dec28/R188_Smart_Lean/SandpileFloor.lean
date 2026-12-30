import SandpileArea
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace R188SandpileFloor
open Lean.Grind SandpileArc SandpileArea

def sumRange : Nat→(Nat→Int)→Int
  | 0,_=>0
  | n+1,f=>sumRange n f+f n

theorem sumRange_congr (n : Nat) (f g : Nat→Int) (h : ∀i<n,f i=g i) :
    sumRange n f=sumRange n g := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [sumRange]; rw [ih (fun i hi=>h i (by omega)),h n (by omega)]

theorem sumRange_add (n : Nat) (f g : Nat→Int) :
    sumRange n (fun i=>f i+g i)=sumRange n f+sumRange n g := by
  induction n with
  | zero=>simp [sumRange]
  | succ n ih=>simp [sumRange,ih];omega

theorem sumRange_const (n : Nat) (a : Int) : sumRange n (fun _=>a)=(n:Int)*a := by
  induction n with
  | zero=>simp [sumRange]
  | succ n ih=>simp [sumRange,ih];grind

theorem sumRange_shift (n : Nat) (f : Nat→Int) :
    sumRange (n+1) f=f 0+sumRange n (fun i=>f (i+1)) := by
  induction n with
  | zero=>simp [sumRange]
  | succ n ih=>simp only [sumRange] at ih ⊢;omega

theorem sumRange_reverse (n : Nat) (f : Nat→Int) :
    sumRange n (fun i=>f (n-1-i))=sumRange n f := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [sumRange_shift]
    have he : sumRange n (fun i=>f (n+1-1-(i+1)))=
        sumRange n (fun i=>f (n-1-i)) := by
      apply sumRange_congr
      intro i hi
      have hEq : n+1-1-(i+1)=n-1-i := by omega
      rw [hEq]
    rw [he,ih,show n+1-1-0=n by omega]
    simp only [sumRange]
    omega

/-- A determinant-one companion rules out any proper positive fractional
    step hitting another lattice vertex. -/
theorem primitive_no_division (s t a b j : Int)
    (_hs : 0<s) (hdet : s*b-t*a=1) (hj : 0<j) (hjs : j<s) :
    (t*j)%s≠0 := by
  intro hz
  let q:=t*j/s
  have hQ:=Int.mul_ediv_add_emod (t*j) s
  rw [hz] at hQ
  have he : t*j=s*q := by unfold q;omega
  have hM:=congrArg (fun z : Int=>j*z) hdet
  have hdiv : s∣j := by
    refine ⟨j*b-q*a,?_⟩
    grind
  have hzJ:=Int.emod_eq_zero_of_dvd hdiv
  have hjJ:=Int.emod_eq_of_lt (by omega:0≤j) hjs
  omega

/-- Exact reflected floor identity; no generic Pick theorem assumed. -/
theorem primitive_floor_pair (s t a b j : Int)
    (hs : 0<s) (hdet : s*b-t*a=1) (hj : 0<j) (hjs : j<s) :
    (t*j)/s+(t*(s-j))/s=t-1 := by
  let q:=t*j/s
  let r:=t*j%s
  have hr0 : 0≤r := Int.emod_nonneg _ (by omega)
  have hrlt : r<s := Int.emod_lt_of_pos _ hs
  have hrne : r≠0 := primitive_no_division s t a b j hs hdet hj hjs
  have hR : s*q+r=t*j := Int.mul_ediv_add_emod _ _
  have hDecomp : (s-r)+s*(t-q-1)=t*(s-j) := by grind
  have hNew := (Int.ediv_emod_unique (a:=t*(s-j)) (b:=s)
    (r:=s-r) (q:=t-q-1) hs).mpr ⟨hDecomp,by omega,by omega⟩
  change q+(t*(s-j))/s=t-1
  rw [hNew.1]
  omega

/-- Exact primitive segment floor sum: doubled count, valid for all
    positive integer step lengths and determinant-one companions. -/
theorem primitive_floor_sum (s t a b : Int) (hs : 0<s)
    (hdet : s*b-t*a=1) :
    2*sumRange s.toNat (fun j=>t*(j:Int)/s)=(s-1)*(t-1) := by
  let m:=s.toNat-1
  have hcast := Int.toNat_of_nonneg (by omega:0≤s)
  have hm : s.toNat=m+1 := by unfold m;omega
  have hmc : (m:Int)=s-1 := by omega
  let f : Nat→Int := fun j=>t*(j:Int)/s
  let g : Nat→Int := fun j=>f (j+1)
  have hF : sumRange s.toNat f=sumRange m g := by
    rw [hm,sumRange_shift]
    have h0:f 0=0:=by unfold f;simp
    rw [h0]
    change 0+sumRange m g=sumRange m g
    omega
  have hpair : ∀k<m,g k+g (m-1-k)=t-1 := by
    intro k hk
    have hJ : (0:Int) < ((k+1:Nat):Int) := by omega
    have hJs : ((k+1:Nat):Int)<s := by omega
    have hP:=primitive_floor_pair s t a b ((k+1:Nat):Int) hs hdet hJ hJs
    have hI : ((m-1-k+1:Nat):Int)=s-((k+1:Nat):Int) := by omega
    unfold g f
    rw [hI]
    exact hP
  have hS : sumRange m g+sumRange m (fun k=>g (m-1-k))=(m:Int)*(t-1) := by
    rw [←sumRange_add]
    have hh:=sumRange_congr m (fun k=>g k+g (m-1-k)) (fun _=>t-1) hpair
    rw [hh,sumRange_const]
  rw [sumRange_reverse] at hS
  change 2*sumRange s.toNat f=(s-1)*(t-1)
  rw [hF,←hmc]
  omega

#print axioms primitive_no_division
#print axioms primitive_floor_pair
#print axioms primitive_floor_sum
end R188SandpileFloor
