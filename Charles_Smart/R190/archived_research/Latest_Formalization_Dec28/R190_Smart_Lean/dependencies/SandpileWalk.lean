import SandpileGrid
namespace SandpileWalk
open Lean.Grind SandpileField SandpileGrid
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
def n (i:Nat):K := z ((i:Int))
theorem n_zero:n (K:=K) 0=0:=z_zero
theorem n_one:n (K:=K) 1=1:=z_one
theorem n_add (i j:Nat):n (K:=K) (i+j)=n i+n j:=by
 unfold n;rw[show ((i+j:Nat):Int)=(i:Int)+(j:Int) by omega,z_add]
theorem n_succ (i:Nat):n (K:=K) (i+1)=n i+1:=by rw[n_add,n_one]
theorem n_nonneg (i:Nat):0≤n (K:=K) i:=z_nonneg _ (by omega)
theorem n_pos (i:Nat)(h:0<i):0<n (K:=K) i:=z_pos _ (by omega)
theorem n_le (i j:Nat)(h:i≤j):n (K:=K) i≤n j:=z_le _ _ (by omega)
def B : Nat→Nat→K
| 0, k => if k=0 then 1 else 0
| _t+1,0=>1
| t+1,k+1=> B t k+B t (k+1)
theorem B_zero_left (k:Nat):B (K:=K) 0 k=if k=0 then 1 else 0:=rfl
theorem B_zero_right (t:Nat):B (K:=K) t 0=1:=by cases t <;> rfl
theorem B_succ (t k:Nat):B (K:=K) (t+1) (k+1)=B t k+B t (k+1):=rfl
theorem B_support (t k:Nat)(h:t<k):B (K:=K) t k=0:=by
 induction t generalizing k with
 | zero => rw[B_zero_left,if_neg (by omega)]
 | succ t ih =>
   cases k with
   | zero=>omega
   | succ k => rw[B_succ,ih k (by omega),ih (k+1) (by omega)];grind
theorem B_nonneg (t k:Nat):0≤B (K:=K) t k:=by
 induction t generalizing k with
 | zero=>rw[B_zero_left];split <;> grind
 | succ t ih =>
   cases k with
   | zero=>rw[B_zero_right];grind
   | succ k=>rw[B_succ];have h1:=ih k;have h2:=ih (k+1);grind
theorem B_last (t:Nat):B (K:=K) t t=1:=by
 induction t with
 | zero=>rfl
 | succ t ih=>rw[B_succ,ih,B_support t (t+1) (by omega)];grind
theorem B_adj (t k:Nat):B (K:=K) t (k+1)*(n k+1)=B t k*(n t-n k):=by
 induction t generalizing k with
 | zero=>
   rw[B_support 0 (k+1) (by omega),n_zero,B_zero_left]
   split
   next h=>subst k;rw[n_zero];grind
   next h=>grind
 | succ t ih =>
   cases k with
   | zero=>
     rw[B_succ,B_zero_right,B_zero_right,n_zero,n_succ]
     have h:=ih 0
     rw[B_zero_right,n_zero] at h
     grind
   | succ k=>
     rw[B_succ,B_succ,n_succ,n_succ]
     have h1:=ih k
     have h2:=ih (k+1)
     rw[n_succ] at h2
     have h3: B (K:=K) t (k+1)*(n k+1)=B t k*(n t-n k):=h1
     grind
def killed : Nat→Nat→K
| 0,i=>if i=0 then 1 else 0
| t+1,0=>killed t 1
| t+1,i+1=>killed t i+killed t (i+2)
theorem kill_zero (i:Nat):killed (K:=K) 0 i=if i=0 then 1 else 0:=rfl
theorem kill_step0 (t:Nat):killed (K:=K) (t+1) 0=killed t 1:=rfl
theorem kill_step (t i:Nat):killed (K:=K) (t+1) (i+1)=killed t i+killed t (i+2):=rfl
theorem kill_nonneg (t i:Nat):0≤killed (K:=K) t i:=by
 induction t generalizing i with
 | zero=>rw[kill_zero];split <;> grind
 | succ t ih=>cases i with
   | zero=>rw[kill_step0];exact ih 1
   | succ i=>rw[kill_step];have h1:=ih i;have h2:=ih (i+2);grind
theorem kill_support (t i:Nat)(hi:t<i):killed (K:=K) t i=0:=by
 induction t generalizing i with
 | zero=>rw[kill_zero,if_neg (by omega)]
 | succ t ih=>cases i with
   | zero=>omega
   | succ i=>rw[kill_step,ih i (by omega),ih (i+2) (by omega)];grind
theorem B_middle (t j:Nat)(ht:t=2*j+1):B (K:=K) t j=B t (j+1):=by
 have hn:n (K:=K) t=n j+n j+1:=by rw[ht,show 2*j+1=j+j+1 by omega,n_succ,n_add]
 have h:=B_adj (K:=K) t j
 rw[hn] at h
 have h1:n (K:=K) j+1≠0:=by have h:=n_nonneg (K:=K) j;grind
 have h2:=Field.mul_inv_cancel h1
 have e:B (K:=K) t (j+1)*(n j+1)=B t j*(n j+1):=by grind
 have ee:=congrArg (fun v:K=>v*(n j+1)⁻¹) e
 have e1:B (K:=K) t (j+1)*(n j+1)*(n j+1)⁻¹=B t (j+1)*((n j+1)*(n j+1)⁻¹):=by grind
 have e2:B (K:=K) t j*(n j+1)*(n j+1)⁻¹=B t j*((n j+1)*(n j+1)⁻¹):=by grind
 change B t (j+1)*(n j+1)*(n j+1)⁻¹=B t j*(n j+1)*(n j+1)⁻¹ at ee
 rw[e1,e2,h2] at ee
 grind
theorem kill_formula (t i:Nat):
 killed (K:=K) t i=if (t+i)%2=0 then B t ((t+i)/2)-B t ((t+i)/2+1) else 0:=by
 induction t generalizing i with
 | zero=>
   rw[kill_zero]
   by_cases hi:i=0
   · subst i
     rw[if_pos rfl,if_pos rfl,B_zero_right,B_support 0 1 (by omega)];grind
   · rw[if_neg hi]
     split
     next hp=>rw[B_support 0 _ (by omega),B_support 0 _ (by omega)];grind
     next=>rfl
 | succ t ih=>
   cases i with
   | zero=>
     rw[kill_step0,ih]
     by_cases hp:(t+1)%2=0
     · have he:(t+1+0)%2=0:=by omega
       rw[if_pos hp,if_pos he,show (t+1+0)/2=(t+1)/2 by omega]
       let j:=t/2
       have hj:t=2*j+1:=by dsimp[j];omega
       have he:(t+1)/2=j+1:=by dsimp[j];omega
       rw[he,B_succ,B_succ,B_middle t j hj]
       grind
     · rw[if_neg hp,if_neg (by omega)]
   | succ i=>
     rw[kill_step,ih,ih]
     by_cases hp:(t+i)%2=0
     · have hp2:(t+(i+2))%2=0:=by omega
       have hp3:(t+1+(i+1))%2=0:=by omega
       rw[if_pos hp,if_pos hp2,if_pos hp3,
         show (t+(i+2))/2=(t+i)/2+1 by omega,
         show (t+1+(i+1))/2=(t+i)/2+1 by omega,B_succ,B_succ]
       grind
     · rw[if_neg hp,if_neg (by omega),if_neg (by omega)];grind
def D (t k:Nat):K:=(2*n k-n t+1)*(B t k-B t (k+1))*(B t k-B t (k+1))
def W (t k:Nat):K:=((2*n k-n t)*(2*n k-n t)+n t)*B t k*B t k*(n t)⁻¹
theorem W_step (t k:Nat)(ht:0<t):D (K:=K) t k=W t k-W t (k+1):=by
 have htP:=n_pos (K:=K) t ht
 have htN:n (K:=K) t≠0:=by grind
 have hi:=Field.mul_inv_cancel htN
 have hB:=B_adj (K:=K) t k
 unfold D W
 rw[n_succ]
 let T:=n (K:=K) t
 let J:=n (K:=K) k
 let A:=B (K:=K) t k
 let E:=B (K:=K) t (k+1)
 change (2*J-T+1)*(A-E)*(A-E)=((2*J-T)*(2*J-T)+T)*A*A*T⁻¹-((2*(J+1)-T)*(2*(J+1)-T)+T)*E*E*T⁻¹
 have hEq: ((2*J-T)*(2*J-T)+T)*A*A-((2*(J+1)-T)*(2*(J+1)-T)+T)*E*E-T*(2*J-T+1)*(A-E)*(A-E)
   =2*(A*(T-J)-E*(J+1))*(-A*(2*J-T)+E*(2*J-T+2)):=by grind
 have h0:A*(T-J)-E*(J+1)=0:=by dsimp[A,E,T,J];grind
 rw[h0] at hEq
 have he:((2*J-T)*(2*J-T)+T)*A*A-((2*(J+1)-T)*(2*(J+1)-T)+T)*E*E=T*(2*J-T+1)*(A-E)*(A-E):=by grind
 have he1:=congrArg (fun v:K=>v*T⁻¹) he
 change (((2*J-T)*(2*J-T)+T)*A*A-((2*(J+1)-T)*(2*(J+1)-T)+T)*E*E)*T⁻¹=T*(2*J-T+1)*(A-E)*(A-E)*T⁻¹ at he1
 have hI:T*T⁻¹=1:=hi
 have he2:T*(2*J-T+1)*(A-E)*(A-E)*T⁻¹=(T*T⁻¹)*((2*J-T+1)*(A-E)*(A-E)):=by grind
 rw[he2,hI] at he1
 grind
theorem W_end (t:Nat):W (K:=K) t (t+1)=0:=by unfold W;rw[B_support _ _ (by omega)];grind
theorem W_ge_square (t k:Nat)(ht:0<t):B (K:=K) t k*B t k≤W t k:=by
 have hp:=n_pos (K:=K) t ht
 have hi:=Field.mul_inv_cancel (show n (K:=K) t≠0 by grind)
 have hInv:=inv_pos _ hp
 have h1:=sq_nonneg (2*n (K:=K) k-n t)
 have h2:=sq_nonneg (B (K:=K) t k)
 have h3:=OrderedRing.mul_nonneg h1 h2
 have h4:=OrderedRing.mul_nonneg h3 (show 0≤(n (K:=K) t)⁻¹ by grind)
 unfold W
 have he:((2*n (K:=K) k-n t)*(2*n k-n t)+n t)*B t k*B t k*(n t)⁻¹ =
   (2*n k-n t)*(2*n k-n t)*(B t k*B t k)*(n t)⁻¹+(n t*(n t)⁻¹)*(B t k*B t k):=by grind
 rw[he,hi]
 grind
#print axioms n_zero
#print axioms n_one
#print axioms n_add
#print axioms n_succ
#print axioms n_nonneg
#print axioms n_pos
#print axioms n_le
#print axioms B_zero_left
#print axioms B_zero_right
#print axioms B_succ
#print axioms B_support
#print axioms B_nonneg
#print axioms B_last
#print axioms B_adj
#print axioms kill_zero
#print axioms kill_step0
#print axioms kill_step
#print axioms kill_nonneg
#print axioms kill_support
#print axioms B_middle
#print axioms kill_formula
#print axioms W_step
#print axioms W_end
#print axioms W_ge_square
end SandpileWalk

