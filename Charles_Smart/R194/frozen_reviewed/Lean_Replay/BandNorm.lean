import BandEnergy
namespace BandNorm
open Lean.Grind BandSum BandFlux BandEnergy
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def applyP (n:Nat)(P:Nat→Nat→K)(f:Nat→K)(i:Nat):K:=sum (fun j=>P i j*f j) n
def sqnorm (n:Nat)(d f:Nat→K):K:=sum (fun i=>d i*f i*f i) n
theorem weighted_variance (n:Nat)(p f:Nat→K)(mu:K):
 sum (fun j=>p j*(f j-mu)*(f j-mu)) n=
 sum (fun j=>p j*f j*f j) n-2*mu*sum (fun j=>p j*f j) n+mu*mu*sum p n:=by
 induction n with
 | zero=>simp[sum];grind
 | succ n ih=>simp only[sum,ih];grind
theorem row_jensen (n:Nat)(p f:Nat→K)(hp:∀j,j<n→0≤p j)(hm:sum p n=1):
 (sum (fun j=>p j*f j) n)*(sum (fun j=>p j*f j) n)≤sum (fun j=>p j*f j*f j) n:=by
 let mu:=sum (fun j=>p j*f j) n
 have h0:0≤sum (fun j=>p j*(f j-mu)*(f j-mu)) n:=by
   apply sum_nonneg;intro j hj
   have h:=OrderedRing.mul_nonneg (hp j hj) (square_nonneg (f j-mu))
   grind
 rw[weighted_variance,hm] at h0
 change 0≤sum (fun j=>p j*f j*f j) n-2*mu*mu+mu*mu*1 at h0
 change mu*mu≤_
 grind
theorem reversible_contraction (n:Nat)(P:Nat→Nat→K)(d f:Nat→K)
 (hd:∀i,i<n→0≤d i)(hp:∀i j,i<n→j<n→0≤P i j)
 (hr:∀i,i<n→sum (P i) n=1)
 (hs:∀i j,i<n→j<n→d i*P i j=d j*P j i):
 sqnorm n d (applyP n P f)≤sqnorm n d f:=by
 unfold sqnorm
 have h1:sum (fun i=>d i*applyP n P f i*applyP n P f i) n≤
  sum (fun i=>d i*sum (fun j=>P i j*f j*f j) n) n:=by
   apply sum_le;intro i hi
   have h:=row_jensen n (P i) f (fun j hj=>hp i j hi hj) (hr i hi)
   have hh:=OrderedRing.mul_le_mul_of_nonneg_left h (hd i hi)
   unfold applyP
   grind
 have h2:sum (fun i=>d i*sum (fun j=>P i j*f j*f j) n) n=
  dsum n (fun i j=>d i*P i j*f j*f j):=by
   unfold dsum
   apply sum_congr;intro i hi
   rw[←sum_mul_left]
   apply sum_congr;intro j hj;grind
 rw[h2,dsum_swap] at h1
 have h3:dsum n (fun i j=>d j*P j i*f i*f i)=sum (fun i=>d i*f i*f i) n:=by
   unfold dsum
   apply sum_congr;intro i hi
   have h:sum (fun j=>d j*P j i*f i*f i) n=sum (fun j=>P i j*(d i*f i*f i)) n:=by
     apply sum_congr;intro j hj;rw[hs j i hj hi];grind
   rw[h,sum_mul_right,hr i hi]
   grind
 rw[h3] at h1
 exact h1
theorem complete_block_form (n:Nat)(f:Nat→K):
 dsum n (fun i j=>(f i+f j)*(f i+f j))=
 2*sum (fun _=>1) n*sum (fun i=>f i*f i) n+2*sum f n*sum f n:=by
 have h:dsum n (fun i j=>(f i+f j)*(f i+f j))=
 dsum n (fun i j=>f i*f i+f j*f j+2*(f i*f j)):=by
   apply dsum_congr;intro i j hi hj;grind
 rw[h,dsum_add,dsum_add,dsum_mul,separable]
 have h1:dsum n (fun i j=>f i*f i)=sum (fun i=>f i*f i) n*sum (fun _=>1) n:=by
   have he:dsum n (fun i j=>f i*f i)=dsum n (fun i _=>f i*f i):=rfl
   rw[he]
   have h2:dsum n (fun i _=>f i*f i)=dsum n (fun i j=>(f i*f i)*(1:K)):=by apply dsum_congr;intro i j hi hj;grind
   rw[h2,separable]
 have h2:dsum n (fun i j=>f j*f j)=sum (fun _=>1) n*sum (fun j=>f j*f j) n:=by
   have he:dsum n (fun i j=>f j*f j)=dsum n (fun _ j=>(1:K)*(f j*f j)):=by apply dsum_congr;intro i j hi hj;grind
   rw[he,separable]
 rw[h1,h2]
 grind
theorem phase_residual_bound (gap s h u:K)(hg:0<gap)(hs:0<s)
 (h1:s≤u+2*h)(h2:gap*u*u≤4*h):gap*s*s/16≤h∨s/4≤h:=by
 by_cases he:s/4≤h
 · exact Or.inr he
 · left
   have h3:s/2<u:=by grind
   have h4:0<s/2:=by grind
   have h5:=OrderedRing.mul_pos (show 0<u-s/2 by grind) (show 0<u+s/2 by grind)
   have h6:=OrderedRing.mul_pos hg h5
   grind
theorem weighted_deviation (n:Nat)(p f dev:Nat→K)(B D:K)(hB:0≤B)
 (hp:∀i,i<n→0≤p i∧p i≤B)(hd:∀i,i<n→0≤dev i∧-dev i≤f i∧f i≤dev i)
 (hD:sum dev n≤D):
 -(B*D)≤sum (fun i=>p i*f i) n∧sum (fun i=>p i*f i) n≤B*D:=by
 have h1:sum (fun i=>p i*f i) n≤sum (fun i=>B*dev i) n:=by
   apply sum_le;intro i hi
   have hA:=OrderedRing.mul_le_mul_of_nonneg_left (hd i hi).2.2 (hp i hi).1
   have hC:=OrderedRing.mul_le_mul_of_nonneg_right (hp i hi).2 (hd i hi).1
   grind
 have h2:sum (fun i=> -(B*dev i)) n≤sum (fun i=>p i*f i) n:=by
   apply sum_le;intro i hi
   have hA:=OrderedRing.mul_le_mul_of_nonneg_left (hd i hi).2.1 (hp i hi).1
   have hC:=OrderedRing.mul_le_mul_of_nonneg_right (hp i hi).2 (hd i hi).1
   grind
 rw[sum_mul_left] at h1
 rw[sum_neg,sum_mul_left] at h2
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left hD hB
 grind
theorem row_reconstruction (n:Nat)(p g dev:Nat→K)(mu src eta t B D A x:K)
 (hB:0≤B)(ht:0≤t)(ht1:t≤1)(hEta:eta=1-t)
 (hp:∀i,i<n→0≤p i∧p i≤B)(hr:sum p n=1)
 (hdev:∀i,i<n→0≤dev i∧-dev i≤g i-mu∧g i-mu≤dev i)(hD:sum dev n≤D)
 (hsrc:0≤src∧src≤A)(hm:0≤eta*mu∧eta*mu≤A)
 (he:x=src+t*sum (fun i=>p i*g i) n):
 -(A+B*D)≤x-mu∧x-mu≤A+B*D:=by
 have h1:=weighted_deviation n p (fun i=>g i-mu) dev B D hB hp hdev hD
 have hS:sum (fun i=>p i*(g i-mu)) n=sum (fun i=>p i*g i) n-mu:=by
   have heq:sum (fun i=>p i*(g i-mu)) n=sum (fun i=>p i*g i-p i*mu) n:=by apply sum_congr;intro i hi;grind
   rw[heq,sum_sub,sum_mul_right,hr]
   grind
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1.1 ht
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left h1.2 ht
 have hn:0≤sum dev n:=sum_nonneg _ _ (fun i hi=>(hdev i hi).1)
 have hN:0≤D:=by grind
 have hP:=OrderedRing.mul_nonneg hB hN
 have h4:=OrderedRing.mul_le_mul_of_nonneg_right ht1 hP
 rw[hS] at h2 h3
 have hEq:x-mu=(src-eta*mu)+t*(sum (fun i=>p i*g i) n-mu):=by grind
 rw[hEq]
 grind
theorem peak_average (n:Nat)(A:Nat→Bool)(d g:Nat→K)(dmin m peak osc total:K)
 (hdmin:0≤dmin)(hm:0≤m)(hcount:m≤count n A)
 (hd:∀i,i<n→dmin≤d i)(hg:∀i,i<n→0≤g i)
 (hO:∀i,i<n→A i=true→peak-osc≤g i)
 (hT:sum (fun i=>d i*g i) n≤total):
 dmin*m*(peak-osc)≤total:=by
 have hPos:∀i,i<n→0≤d i*g i:=by intro i hi;exact OrderedRing.mul_nonneg (by have h:=hd i hi;grind) (hg i hi)
 have hMass:=sum_nonneg _ _ hPos
 by_cases he:0≤peak-osc
 · have h1:sum (sel A (fun _=>dmin*(peak-osc))) n≤sum (fun i=>d i*g i) n:=by
     apply sum_le;intro i hi
     unfold sel
     by_cases hA:A i=true
     · rw[if_pos hA]
       have h2:=OrderedRing.mul_le_mul_of_nonneg_left (hO i hi hA) hdmin
       have h3:=OrderedRing.mul_le_mul_of_nonneg_right (hd i hi) (hg i hi)
       grind
     · rw[if_neg hA];exact hPos i hi
   have h2:sum (sel A (fun _=>dmin*(peak-osc))) n=dmin*(peak-osc)*count n A:=by
     unfold count
     rw[←sum_mul_left]
     apply sum_congr;intro i hi
     unfold sel
     cases hA:A i <;> simp_all <;> grind
   rw[h2] at h1
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left hcount (OrderedRing.mul_nonneg hdmin he)
   grind
 · have h1:=OrderedRing.mul_nonneg hdmin hm
   have h2:=OrderedRing.mul_nonpos_of_nonneg_of_nonpos h1 (show peak-osc≤0 by grind)
   grind
end BandNorm
#print axioms BandNorm.row_reconstruction
#print axioms BandNorm.peak_average
#print axioms BandNorm.reversible_contraction
#print axioms BandNorm.complete_block_form
#print axioms BandNorm.phase_residual_bound

