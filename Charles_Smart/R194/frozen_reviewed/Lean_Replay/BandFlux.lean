import BandSum
namespace BandFlux
open Lean.Grind BandSum
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def sel (A:Nat→Bool)(f:Nat→K)(i:Nat):K:=if A i then f i else 0
def cross (n:Nat)(A B:Nat→Bool)(f:Nat→Nat→K):K:=dsum n (fun i j=>if A i && B j then f i j else 0)
def flux (n:Nat)(A:Nat→Bool)(c:Nat→Nat→K)(g:Nat→K):K:=cross n A (fun j=>!A j) (fun i j=>c i j*(g i-g j))
theorem cut_internal_zero (n:Nat)(A:Nat→Bool)(c:Nat→Nat→K)(g:Nat→K)
 (hs:∀i j,i<n→j<n→c i j=c j i):cross n A A (fun i j=>c i j*(g i-g j))=0:=by
 unfold cross
 apply antisymmetric_zero
 intro i j hi hj
 change (if A j && A i then c j i*(g j-g i) else 0)= -(if A i&&A j then c i j*(g i-g j) else 0)
 rw[hs i j hi hj]
 cases hA:A i <;> cases hB:A j <;> simp_all <;> grind
theorem row_cut (n:Nat)(A:Nat→Bool)(c:Nat→Nat→K)(g:Nat→K)
 (hs:∀i j,i<n→j<n→c i j=c j i):
 sum (sel A (fun i=>sum (fun j=>c i j*(g i-g j)) n)) n=flux n A c g:=by
 have h0:sum (sel A (fun i=>sum (fun j=>c i j*(g i-g j)) n)) n=
   dsum n (fun i j=>if A i then c i j*(g i-g j) else 0):=by
   unfold dsum
   apply sum_congr
   intro i hi
   unfold sel
   cases h:A i
   · simp[h,sum_zero]
   · simp[h]
 rw[h0]
 have he:dsum n (fun i j=>if A i then c i j*(g i-g j) else 0)=
  dsum n (fun i j=>(if A i&&A j then c i j*(g i-g j) else 0)+(if A i&&(!A j) then c i j*(g i-g j) else 0)):=by
   apply dsum_congr
   intro i j hi hj
   cases hA:A i <;> cases hB:A j <;> simp_all <;> grind
 rw[he,dsum_add]
 change cross n A A _+flux n A c g=flux n A c g
 rw[cut_internal_zero n A c g hs]
 grind
theorem cut_balance (n:Nat)(A:Nat→Bool)(c:Nat→Nat→K)(d g f:Nat→K)(eta t:K)
 (hs:∀i j,i<n→j<n→c i j=c j i)
 (hEq:∀i,i<n→eta*d i*g i+t*sum (fun j=>c i j*(g i-g j)) n=f i):
 eta*sum (sel A (fun i=>d i*g i)) n+t*flux n A c g=sum (sel A f) n:=by
 have h1:=sum_congr (sel A (fun i=>eta*d i*g i+t*sum (fun j=>c i j*(g i-g j)) n)) (sel A f) n (by intro i hi;unfold sel;change (if A i then eta*d i*g i+t*sum (fun j=>c i j*(g i-g j)) n else 0)=(if A i then f i else 0);rw[hEq i hi])
 have h2:sum (sel A (fun i=>eta*d i*g i+t*sum (fun j=>c i j*(g i-g j)) n)) n=
   sum (fun i=>eta*sel A (fun i=>d i*g i) i+t*sel A (fun i=>sum (fun j=>c i j*(g i-g j)) n) i) n:=by
   apply sum_congr
   intro i hi
   unfold sel
   cases h:A i <;> simp_all <;> grind
 rw[h2,sum_add,sum_mul_left,sum_mul_left,row_cut n A c g hs] at h1
 exact h1
theorem nonnegative_sel_sum (n:Nat)(A:Nat→Bool)(f:Nat→K)(h:∀i,i<n→0≤f i):0≤sum (sel A f) n:=by
 apply sum_nonneg
 intro i hi
 unfold sel
 cases hA:A i <;> simp_all <;> exact h i hi
theorem cut_flux_bound (n:Nat)(A:Nat→Bool)(c:Nat→Nat→K)(d g f:Nat→K)(eta t:K)
 (hs:∀i j,i<n→j<n→c i j=c j i)
 (hEq:∀i,i<n→eta*d i*g i+t*sum (fun j=>c i j*(g i-g j)) n=f i)
 (hd:∀i,i<n→0≤d i)(hg:∀i,i<n→0≤g i)(hf:∀i,i<n→0≤f i)(hM:sum f n≤1)
 (he:0≤eta)(ht:1≤2*t)(hc:∀i j,i<n→j<n→0≤c i j)
 (hCut:∀i j,i<n→j<n→A i=true→A j=false→g j≤g i):
 flux n A c g≤2:=by
 have hB:=cut_balance n A c d g f eta t hs hEq
 have hn:=nonnegative_sel_sum n A (fun i=>d i*g i) (by intro i hi;exact OrderedRing.mul_nonneg (hd i hi) (hg i hi))
 have h0:=OrderedRing.mul_nonneg he hn
 have hF:sum (sel A f) n≤sum f n:=by
   apply sum_le
   intro i hi
   unfold sel
   cases hA:A i <;> simp_all <;> exact hf i hi
 have hp:0≤flux n A c g:=by
   unfold flux cross
   apply dsum_nonneg
   intro i j hi hj
   cases hA:A i <;> cases hB:A j <;> simp_all
   exact OrderedRing.mul_nonneg (hc i j hi hj) (by have h:=hCut i j hi hj hA hB;grind)
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right ht hp
 grind
def count (n:Nat)(A:Nat→Bool):K:=sum (sel A (fun _=>1)) n
def excess (n:Nat)(A:Nat→Bool)(g:Nat→K)(mu:K):K:=sum (sel A (fun i=>g i-mu)) n
def deficit (n:Nat)(A:Nat→Bool)(g:Nat→K)(mu:K):K:=sum (sel A (fun i=>mu-g i)) n
theorem separable (n:Nat)(a b:Nat→K):dsum n (fun i j=>a i*b j)=sum a n*sum b n:=by
 unfold dsum
 have h:sum (fun i=>sum (fun j=>a i*b j) n) n=sum (fun i=>a i*sum b n) n:=by
   apply sum_congr;intro i hi;exact sum_mul_left _ _ _
 rw[h,sum_mul_right]
theorem pair_diff (n:Nat)(A B:Nat→Bool)(g:Nat→K)(mu:K):
 cross n A B (fun i j=>g i-g j)=excess n A g mu*count n B+count n A*deficit n B g mu:=by
 unfold cross excess count deficit
 have h:dsum n (fun i j=>if A i&&B j then g i-g j else 0)=
 dsum n (fun i j=>sel A (fun i=>g i-mu) i*sel B (fun _=>1) j+
 sel A (fun _=>1) i*sel B (fun j=>mu-g j) j):=by
   apply dsum_congr
   intro i j hi hj
   unfold sel
   cases hA:A i <;> cases hB:B j <;> simp_all <;> grind
 rw[h,dsum_add,separable,separable]
theorem median_cross_lower (n:Nat)(A B:Nat→Bool)(c:Nat→Nat→K)(g:Nat→K)(mu l:K)
 (hA:∀i,i<n→A i=true→mu≤g i)(hB:∀j,j<n→B j=true→g j≤mu)
 (hc:∀i j,i<n→j<n→A i=true→B j=true→l≤c i j):
 l*(excess n A g mu*count n B+count n A*deficit n B g mu)≤cross n A B (fun i j=>c i j*(g i-g j)):=by
 rw[←pair_diff n A B g mu]
 unfold cross
 rw[←dsum_mul]
 apply dsum_le
 intro i j hi hj
 have hp:A i=true→B j=true→l*(g i-g j)≤c i j*(g i-g j):=by
   intro ha hb
   have hD:0≤g i-g j:=by have h1:=hA i hi ha;have h2:=hB j hj hb;grind
   exact OrderedRing.mul_le_mul_of_nonneg_right (hc i j hi hj ha hb) hD
 cases hA':A i <;> cases hB':B j <;> simp_all <;> grind
theorem partial_flux (n:Nat)(U A B:Nat→Bool)(c:Nat→Nat→K)(g:Nat→K)
 (hA:∀i,i<n→A i=true→U i=true)(hB:∀j,j<n→B j=true→U j=false)
 (hc:∀i j,i<n→j<n→0≤c i j)
 (hCut:∀i j,i<n→j<n→U i=true→U j=false→g j≤g i):
 cross n A B (fun i j=>c i j*(g i-g j))≤flux n U c g:=by
 unfold cross flux
 apply dsum_le
 intro i j hi hj
 have hp:U i=true→U j=false→0≤c i j*(g i-g j):=by
   intro hu hv
   exact OrderedRing.mul_nonneg (hc i j hi hj) (by have h:=hCut i j hi hj hu hv;grind)
 cases h1:A i <;> cases h2:B j <;> cases h3:U i <;> cases h4:U j <;> simp_all <;> grind
theorem selected_nonneg (n:Nat)(A:Nat→Bool)(f:Nat→K)(h:∀i,i<n→A i=true→0≤f i):0≤sum (sel A f) n:=by
 apply sum_nonneg
 intro i hi
 unfold sel
 cases he:A i <;> simp_all <;> grind
theorem median_bound (n:Nat)(U A B:Nat→Bool)(c:Nat→Nat→K)(g:Nat→K)(mu l m:K)
 (hl:0≤l)(hmA:m≤count n A)(hmB:m≤count n B)
 (hA:∀i,i<n→A i=true→mu≤g i)(hB:∀j,j<n→B j=true→g j≤mu)
 (hc:∀i j,i<n→j<n→A i=true→B j=true→l≤c i j)
 (hU:∀i,i<n→A i=true→U i=true)(hV:∀j,j<n→B j=true→U j=false)
 (hC:∀i j,i<n→j<n→0≤c i j)
 (hCut:∀i j,i<n→j<n→U i=true→U j=false→g j≤g i)
 (hFlux:flux n U c g≤2):l*m*(excess n A g mu+deficit n B g mu)≤2:=by
 have h1:=median_cross_lower n A B c g mu l hA hB hc
 have h2:=partial_flux n U A B c g hU hV hC hCut
 have hE:0≤excess n A g mu:=selected_nonneg n A _ (by intro i hi he;have h:=hA i hi he;grind)
 have hD:0≤deficit n B g mu:=selected_nonneg n B _ (by intro i hi he;have h:=hB i hi he;grind)
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left hmB hE
 have h4:=OrderedRing.mul_le_mul_of_nonneg_right hmA hD
 have h5:excess n A g mu*m+m*deficit n B g mu≤excess n A g mu*count n B+count n A*deficit n B g mu:=by grind
 have h6:=OrderedRing.mul_le_mul_of_nonneg_left h5 hl
 have he:l*(excess n A g mu*m+m*deficit n B g mu)=l*m*(excess n A g mu+deficit n B g mu):=by grind
 rw[he] at h6
 grind
end BandFlux
#print axioms BandFlux.median_bound
#print axioms BandFlux.cut_balance
#print axioms BandFlux.cut_flux_bound
#print axioms BandFlux.median_cross_lower
#print axioms BandFlux.partial_flux

