import BandSum
namespace BandDyson
open Lean.Grind BandSum
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def q (n:Nat)(V:Nat→Nat→K)(b:Nat→K)(i:Nat):K:=sum (fun j=>V i j*b j) n
def d (n:Nat)(V:Nat→Nat→K)(b:Nat→K)(i:Nat):K:=q n V b i*b i
def S (n:Nat)(V:Nat→Nat→K)(b:Nat→K)(i j:Nat):K:=V i j*(q n V b i)⁻¹*(q n V b j)⁻¹
def P (n:Nat)(V:Nat→Nat→K)(b:Nat→K)(i j:Nat):K:=S n V b i j*d n V b j
theorem normalized_square (q a b:K)(h:b=(a*a+b*b)*q):
 (q*a)*(q*a)+(q*b)*(q*b)=q*b:=by grind
theorem phase_gap_identity (x y d:K)(hd:0<d)(h:x*x+y*y=d)(hy:y=d):
 (1-(x*x-y*y)*d⁻¹)*(1-(x*x-y*y)*d⁻¹)+(2*x*y*d⁻¹)*(2*x*y*d⁻¹)=4*d:=by
 have hI:=Field.mul_inv_cancel (show d≠0 by grind)
 have h1:(x*x-y*y)*d⁻¹=1-2*y*y*d⁻¹:=by grind
 rw[h1]
 grind
theorem P_entry (n:Nat)(V:Nat→Nat→K)(b:Nat→K)(hq:∀j,j<n→0<q n V b j)(i j:Nat)(hj:j<n):
 P n V b i j=(q n V b i)⁻¹*(V i j*b j):=by
 have h:=Field.mul_inv_cancel (show q n V b j≠0 by have h:=hq j hj;grind)
 unfold P S d
 grind
theorem row_sum (n:Nat)(V:Nat→Nat→K)(b:Nat→K)(hq:∀i,i<n→0<q n V b i)(i:Nat)(hi:i<n):
 sum (P n V b i) n=1:=by
 have he:sum (P n V b i) n=sum (fun j=>(q n V b i)⁻¹*(V i j*b j)) n:=
  sum_congr _ _ n (fun j hj=>P_entry n V b hq i j hj)
 rw[he,sum_mul_left]
 change (q n V b i)⁻¹*q n V b i=1
 exact Field.inv_mul_cancel (show q n V b i≠0 by have h:=hq i hi;grind)
theorem detailed_balance (n:Nat)(V:Nat→Nat→K)(b:Nat→K)(hq:∀i,i<n→0<q n V b i)
 (hS:∀i j,i<n→j<n→V i j=V j i)(i j:Nat)(hi:i<n)(hj:j<n):
 d n V b i*P n V b i j=d n V b j*P n V b j i:=by
 rw[P_entry n V b hq i j hj,P_entry n V b hq j i hi,hS i j hi hj]
 have h1:=Field.mul_inv_cancel (show q n V b i≠0 by have h:=hq i hi;grind)
 have h2:=Field.mul_inv_cancel (show q n V b j≠0 by have h:=hq j hj;grind)
 unfold d
 grind
def imagZ (n:Nat)(V:Nat→Nat→K)(b:Nat→K)(t:K)(i:Nat):K:=
 d n V b i*(d n V b i)⁻¹-t*sum (P n V b i) n
theorem scalar_imag (n:Nat)(V:Nat→Nat→K)(b:Nat→K)(hq:∀i,i<n→0<q n V b i)
 (hb:∀i,i<n→0<b i)(t:K)(i:Nat)(hi:i<n):imagZ n V b t i=1-t:=by
 have hd:0<d n V b i:=OrderedRing.mul_pos (hq i hi) (hb i hi)
 have hD:=Field.mul_inv_cancel (show d n V b i≠0 by grind)
 unfold imagZ
 rw[hD,row_sum n V b hq i hi]
 grind
end BandDyson
#print axioms BandDyson.normalized_square
#print axioms BandDyson.phase_gap_identity
#print axioms BandDyson.row_sum
#print axioms BandDyson.detailed_balance
#print axioms BandDyson.scalar_imag

