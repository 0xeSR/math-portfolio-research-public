import BandEnergy
namespace BandBulk
open Lean.Grind BandSum
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem block_bound (a w:K)(_ha:0≤a)(hw:0≤w)(h:a*a≤2*w*a):a≤2*w:=by
 by_cases hn:a≤2*w
 · exact hn
 · exfalso
   have hpos:0<a:=by grind
   have ht:=OrderedRing.mul_pos (show 0<a-2*w by grind) hpos
   grind
theorem inverse_amgm (r ri:K)(_hr:0<r)(hi:0<ri)(hm:r*ri=1):2≤r+ri:=by
 have hsq:=BandEnergy.square_nonneg (r-1)
 have hp:=OrderedRing.mul_nonneg (show 0≤ri by grind) hsq
 have he:ri*((r-1)*(r-1))=r+ri-2:=by grind
 grind
theorem bulk_average (n:Nat)(r ri sel:Nat→K)(V:Nat→Nat→K)(e err deficit:K)
 (hr:∀i,i<n→0<r i)(hi:∀i,i<n→0<ri i)(hm:∀i,i<n→r i*ri i=1)
 (hs:∀i,i<n→0≤sel i)
 (he:∀i,i<n→sel i*(ri i+sum (fun j=>V i j*r j) n)≤sel i*(e+err))
 (hd:sum (fun j=>r j*(sel j-sum (fun i=>sel i*V i j) n)) n≤deficit):
 2*sum sel n≤(e+err)*sum sel n+deficit:=by
 have h1:sum (fun i=>2*sel i) n≤sum (fun i=>sel i*(r i+ri i)) n:=by
  apply sum_le;intro i hi'
  have ha:=inverse_amgm (r i) (ri i) (hr i hi') (hi i hi') (hm i hi')
  have hb:=OrderedRing.mul_le_mul_of_nonneg_left ha (hs i hi')
  grind
 rw[sum_mul_left] at h1
 have h2:sum (fun i=>sel i*(ri i+sum (fun j=>V i j*r j) n)) n≤sum (fun i=>sel i*(e+err)) n:=sum_le _ _ n he
 rw[sum_mul_right] at h2
 have h3:sum (fun i=>sel i*(r i+ri i)) n=
  sum (fun i=>sel i*r i) n+sum (fun i=>sel i*ri i) n:=by
  rw[←sum_add];apply sum_congr;intro i hii;grind
 rw[h3] at h1
 have h4:sum (fun i=>sel i*(ri i+sum (fun j=>V i j*r j) n)) n=
  sum (fun i=>sel i*ri i) n+sum (fun i=>sel i*sum (fun j=>V i j*r j) n) n:=by
  rw[←sum_add];apply sum_congr;intro i hii;grind
 rw[h4] at h2
 have h5:sum (fun i=>sel i*sum (fun j=>V i j*r j) n) n=
  sum (fun j=>r j*sum (fun i=>sel i*V i j) n) n:=by
  have hh:sum (fun i=>sel i*sum (fun j=>V i j*r j) n) n=
    dsum n (fun i j=>sel i*(V i j*r j)):=by
   unfold dsum;apply sum_congr;intro i hii;rw[sum_mul_left]
  rw[hh,dsum_swap];unfold dsum
  apply sum_congr;intro i hii
  rw[←sum_mul_left]
  apply sum_congr;intro j hjj;grind
 rw[h5] at h2
 have h6:sum (fun j=>r j*(sel j-sum (fun i=>sel i*V i j) n)) n=
  sum (fun i=>sel i*r i) n-sum (fun j=>r j*sum (fun i=>sel i*V i j) n) n:=by
  rw[←sum_sub];apply sum_congr;intro i hii;grind
 rw[h6] at hd
 grind
end BandBulk
#print axioms BandBulk.block_bound
#print axioms BandBulk.inverse_amgm
#print axioms BandBulk.bulk_average

