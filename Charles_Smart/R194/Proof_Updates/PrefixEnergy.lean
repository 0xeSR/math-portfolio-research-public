import Std
set_option warningAsError true
set_option linter.unusedSectionVars false
namespace R194PrefixEnergy
open Lean.Grind
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
/-- Sum of n increments. -/
def total (f:Nat→K):Nat→K
  | 0=>0
  | n+1=>total f n+f n
/-- Exact discrete Abel identity for prefix energy U and weights w.
    Prefix U is arbitrary with U(0)=0; weights have indices 0..n. -/
theorem abel_identity (U w:Nat→K)(h0:U 0=0)(n:Nat) :
  total (fun i=>(U (i+1)-U i)*w i) n =
  U n*w n+total (fun i=>U (i+1)*(w i-w (i+1))) n :=by
  induction n with
  | zero=>simp[total,h0];grind
  | succ n ih=>
    simp only[total,ih]
    grind

theorem total_mono (f g:Nat→K)(n:Nat)(h:∀i,i<n→f i≤g i):total f n≤total g n :=by
  induction n with
  | zero=>simp[total]
  | succ n ih=>
    have h1:=ih (fun i hi=>h i (by omega))
    have h2:=h n (by omega)
    simp only[total]
    grind

theorem total_scale (c:K)(f:Nat→K)(n:Nat):total (fun i=>c*f i) n=c*total f n :=by
  induction n with
  | zero=>simp[total];grind
  | succ n ih=>simp only[total,ih];grind
/-- Arbitrary prefix domination transfers to any nonnegative decreasing
    weight, as required for the triangular Cholesky ray deformation. -/
theorem prefix_weight_bound (U P w:Nat→K)(c:K)(n:Nat)(h0:U 0=0)
    (hp:∀i,i≤n→U i≤c*P i)(hw:∀i,i<n→w (i+1)≤w i)(hn:0≤w n):
  total (fun i=>(U (i+1)-U i)*w i) n ≤
  c*(P n*w n+total (fun i=>P (i+1)*(w i-w (i+1))) n) :=by
  rw[abel_identity U w h0 n]
  have h1:=OrderedRing.mul_le_mul_of_nonneg_right (hp n (by omega)) hn
  have h2:=total_mono (fun i=>U (i+1)*(w i-w (i+1)))
    (fun i=>c*(P (i+1)*(w i-w (i+1)))) n (by
      intro i hi
      have h:=OrderedRing.mul_le_mul_of_nonneg_right (hp (i+1) (by omega)) (show 0≤w i-w (i+1) by grind)
      grind)
  rw[total_scale] at h2
  grind

/-- Exact cancellation of opposite density deformations for the quadratic
    polynomial representing any one coordinate of A±δL+δ²J. -/
theorem symmetric_density_pair (a l j δ:K):
  (a+δ*l+δ*δ*j)*(a+δ*l+δ*δ*j)+(a-δ*l+δ*δ*j)*(a-δ*l+δ*δ*j)-2*a*a =
  2*δ*δ*l*l+4*δ*δ*a*j+2*δ*δ*δ*δ*j*j :=by grind
/-- Same cancellation for B±δ BC. -/
theorem symmetric_linear_pair (a b δ:K):
  (a+δ*b)*(a+δ*b)+(a-δ*b)*(a-δ*b)-2*a*a=2*δ*δ*b*b :=by grind

#print axioms abel_identity
#print axioms prefix_weight_bound
#print axioms symmetric_density_pair
#print axioms symmetric_linear_pair
end R194PrefixEnergy
