import NeedleGeometry
namespace NeedleAbort
open Lean.Grind NeedleGap NeedleGeometry
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast
def product : (n:Nat)→(Fin n→K)→K
 |0,_=>1
 |n+1,f=>f 0*product n (fun i=>f i.succ)
theorem product_nonneg {n:Nat}(f:Fin n→K)(h:∀i,0≤f i):0≤product n f:=by
 induction n with
 | zero=>simp[product];grind
 | succ n ih=>exact OrderedRing.mul_nonneg (h 0) (ih _ (fun i=>h i.succ))
theorem product_acceptance {n:Nat}(f:Fin n→K)(q:K)(hq:0≤q)(h:∀i,0≤f i∧f i≤q):
    product n f≤powN q n:=by
 induction n with
 | zero=>simp[product,powN]
 | succ n ih=>
   have h1:=ih (fun i=>f i.succ) (fun i=>h i.succ)
   have hn:=product_nonneg (fun i:Fin n=>f i.succ) (fun i=>(h i.succ).1)
   have m1:=OrderedRing.mul_le_mul_of_nonneg_left h1 (h 0).1
   have m2:=OrderedRing.mul_le_mul_of_nonneg_right (h 0).2 (pow_nonneg q hq n)
   simp only[product,powN]
   grind
theorem abort_probability (p bound:K)(N:Nat)(hp:0≤p)(hP:p≤bound)(hN:(N:K)*bound≤1/2)(hBound:bound≤1):
    1/2≤powN (1-p) N:=by
  have h1:p≤1:=by grind
  have H:=bernoulli p hp h1 N
  have nm:0≤(N:K):=by grind
  have J:=OrderedRing.mul_le_mul_of_nonneg_left hP nm
  grind
theorem good_stationary_mass (vol U w s sig n:K)
    (hvol:0<vol∧vol≤2)(hU:w*s/24≤U)(hw:0<w)(hs:sig/2≤s)(hSig:0<sig)
    (hn:0<n)(hwidth:1/n≤w):
    sig/(480*n)≤(2*U/5/vol)/2:=by
  have hSP:0<s:=by grind
  have hUpos:0≤U:=by
   have pos:=OrderedRing.mul_pos hw hSP
   grind
  have h0:0<vol⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hvol.1
  have h1:=OrderedRing.mul_le_mul_of_nonneg_right hvol.2 (show 0≤vol⁻¹ by grind)
  have hInv:vol*vol⁻¹=1:=by grind
  have hHalf:1/2≤vol⁻¹:=by grind
  have h2:=OrderedRing.mul_le_mul_of_nonneg_left hHalf hUpos
  have h3:=OrderedRing.mul_le_mul_of_nonneg_left hs (show 0≤w by grind)
  have h4:=OrderedRing.mul_le_mul_of_nonneg_right hwidth (show 0≤sig by grind)
  have hN:0<n⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hn
  have hInvN:n*n⁻¹=1:=by grind
  have h5:0<480*n:=by exact OrderedRing.mul_pos (show 0<(480:K) by grind) hn
  have q:(480*n)⁻¹=480⁻¹*n⁻¹:=by grind
  have h6:sig/(480*n)=sig*n⁻¹/480:=by
    have A:sig/(480*n)=sig*(480*n)⁻¹:=by grind
    rw[A,q];grind
  rw[h6]
  grind
theorem total_abort (good mass sig n:K)(hGood:sig/(480*n)≤good)
    (hMass:good/2≤mass):sig/(960*n)≤mass:=by
  have E:sig/(960*n)=(sig/(480*n))/2:=by
    by_cases h:n=0
    · rw[h];grind
    · grind
  rw[E]
  grind
structure EventModel (K X:Type)[Field K][LE K] where
 I:(X→K)→K
 mono:∀f g,(∀x,f x≤g x)→I f≤I g
 scale:∀a f,I (fun x=>a*f x)=a*I f
noncomputable local instance (p:Prop):Decidable p:=Classical.propDecidable p
noncomputable def region {X:Type}(G:X→Prop)(x:X):K:=if G x then 1 else 0
theorem actual_stationary_abort {X:Type}(D:EventModel K X)
 (G:X→Prop)(p:X→K)(n:Nat)(b sig dim:K)
 (hp:∀x,0≤p x∧p x≤1)(hbound:b≤1)
 (hGood:∀x,G x→p x≤b)(hBudget:(n:K)*b≤1/2)
 (hMass:sig/(480*dim)≤D.I (region G)):
 sig/(960*dim)≤D.I (fun x=>powN (1-p x) n):=by
  have H:=D.mono (fun x=>(1/2)*region G x) (fun x=>powN (1-p x) n) (by
    intro x
    by_cases hx:G x
    · have A:=abort_probability (p x) b n (hp x).1 (hGood x hx) hBudget hbound
      simp [region,hx]
      grind
    · have A:=pow_nonneg (1-p x) (show 0≤1-p x by have q:=hp x;grind) n
      simp [region,hx]
      grind)
  rw[D.scale] at H
  exact total_abort _ _ sig dim hMass (by grind)
end NeedleAbort
#print axioms NeedleAbort.product_acceptance
#print axioms NeedleAbort.abort_probability
#print axioms NeedleAbort.good_stationary_mass
#print axioms NeedleAbort.actual_stationary_abort
