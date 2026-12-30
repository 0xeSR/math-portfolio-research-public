import SandpileWalk
namespace SandpileMass
open Lean.Grind SandpileField SandpileGrid SandpileWalk
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
def sumN : Nat→(Nat→K)→K
| 0,_=>0
| j+1,f=>sumN j f+f j
theorem sum_zero (f:Nat→K):sumN 0 f=0:=rfl
theorem sum_succ (j:Nat)(f:Nat→K):sumN (j+1) f=sumN j f+f j:=rfl
theorem sum_head (j:Nat)(f:Nat→K):sumN (j+1) f=f 0+sumN j (fun i=>f (i+1)):=by
 induction j with
 | zero=>simp only[sum_succ,sum_zero];grind
 | succ j ih=>rw[sum_succ,ih,sum_succ];grind
theorem sum_congr (j:Nat)(f g:Nat→K)(h:∀i,i<j→f i=g i):sumN j f=sumN j g:=by
 induction j with
 | zero=>rfl
 | succ j ih=>rw[sum_succ,sum_succ,ih (fun i hi=>h i (by omega)),h j (by omega)]
theorem sum_add (j:Nat)(f g:Nat→K):sumN j (fun i=>f i+g i)=sumN j f+sumN j g:=by
 induction j with
 | zero=>simp only[sum_zero];grind
 | succ j ih=>simp only[sum_succ,ih];grind
theorem sum_scale (j:Nat)(a:K)(f:Nat→K):sumN j (fun i=>a*f i)=a*sumN j f:=by
 induction j with
 | zero=>simp only[sum_zero];grind
 | succ j ih=>simp only[sum_succ,ih];grind
theorem sum_le (j:Nat)(f g:Nat→K)(h:∀i,i<j→f i≤g i):sumN j f≤sumN j g:=by
 induction j with
 | zero=>simp only[sum_zero];grind
 | succ j ih=>rw[sum_succ,sum_succ];have h1:=ih (fun i hi=>h i (by omega));have h2:=h j (by omega);grind
theorem sum_const (j:Nat)(a:K):sumN j (fun _=>a)=n j*a:=by
 induction j with
 | zero=>rw[sum_zero,n_zero];grind
 | succ j ih=>rw[sum_succ,ih,n_succ];grind
theorem sum_nonneg (j:Nat)(f:Nat→K)(h:∀i,i<j→0≤f i):0≤sumN j f:=by
 have h1:=sum_le j (fun _=>0) f h
 rw[sum_const] at h1;grind
theorem telescope (j k:Nat)(f:Nat→K):sumN j (fun i=>f (k+i)-f (k+i+1))=f k-f (k+j):=by
 induction j with
 | zero=>rw[sum_zero];grind
 | succ j ih=>rw[sum_succ,ih,show k+(j+1)=k+j+1 by omega];grind
theorem parity_sum (t N:Nat)(F:Nat→K):
 sumN N (fun i=>if (t+i)%2=0 then F ((t+i)/2) else 0)=
 sumN ((t+N+1)/2-(t+1)/2) (fun i=>F ((t+1)/2+i)):=by
 induction N with
 | zero=>
   have h:(t+0+1)/2-(t+1)/2=0:=by omega
   rw[h];rfl
 | succ N ih=>
   rw[sum_succ,ih]
   by_cases hp:(t+N)%2=0
   · have he:(t+(N+1)+1)/2-(t+1)/2=((t+N+1)/2-(t+1)/2)+1:=by omega
     have hidx:(t+1)/2+((t+N+1)/2-(t+1)/2)=(t+N)/2:=by omega
     rw[if_pos hp,he,sum_succ,hidx]
   · have he:(t+(N+1)+1)/2-(t+1)/2=(t+N+1)/2-(t+1)/2:=by omega
     rw[if_neg hp,he];grind
theorem sum_killed (t:Nat):sumN (t+1) (fun i=>killed (K:=K) t i)=B t ((t+1)/2):=by
 have he:=sum_congr (t+1) (fun i=>killed (K:=K) t i) (fun i=>if (t+i)%2=0 then B t ((t+i)/2)-B t ((t+i)/2+1) else 0) (fun i _=>kill_formula t i)
 rw[he,parity_sum t (t+1) (fun k=>B t k-B t (k+1))]
 have h:(t+(t+1)+1)/2=t+1:=by omega
 rw[h,telescope,show (t+1)/2+(t+1-(t+1)/2)=t+1 by omega,B_support t (t+1) (by omega)]
 grind
theorem sum_diag (t:Nat)(ht:0<t):
 sumN (t+1) (fun i=>(n i+1)*killed (K:=K) t i*killed t i)=W t ((t+1)/2):=by
 have he:=sum_congr (t+1) (fun i=>(n i+1)*killed (K:=K) t i*killed t i) (fun i=>if (t+i)%2=0 then D t ((t+i)/2) else 0) (by
   intro i hi
   rw[kill_formula]
   by_cases hp:(t+i)%2=0
   · rw[if_pos hp,if_pos hp]
     unfold D
     have h:2*((t+i)/2)=t+i:=by omega
     have hn:=congrArg (n (K:=K)) h
     rw[show 2*((t+i)/2)=(t+i)/2+(t+i)/2 by omega,n_add,n_add] at hn
     grind
   · rw[if_neg hp,if_neg hp];grind)
 rw[he,parity_sum]
 have h:(t+(t+1)+1)/2=t+1:=by omega
 rw[h]
 have hs:=sum_congr (t+1-(t+1)/2) (fun i=>D (K:=K) t ((t+1)/2+i)) (fun i=>W t ((t+1)/2+i)-W t ((t+1)/2+i+1)) (fun i _=>W_step t _ ht)
 rw[hs,telescope,show (t+1)/2+(t+1-(t+1)/2)=t+1 by omega,W_end]
 grind
#print axioms sum_zero
#print axioms sum_succ
#print axioms sum_head
#print axioms sum_congr
#print axioms sum_add
#print axioms sum_scale
#print axioms sum_le
#print axioms sum_const
#print axioms sum_nonneg
#print axioms telescope
#print axioms parity_sum
#print axioms sum_killed
#print axioms sum_diag
end SandpileMass

