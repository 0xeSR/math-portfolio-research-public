import SandpileOccupation
namespace SandpileSurvival
open Lean.Grind SandpileField SandpileGrid SandpileWalk SandpileMass SandpileOccupation
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
def S (j:Nat):K:=B (2*j) j*p4 j
theorem central_next (j:Nat): (n j+1)*B (K:=K) (2*(j+1)) (j+1)=2*(2*n j+1)*B (2*j) j:=by
 rw[show 2*(j+1)=2*j+1+1 by omega,B_succ]
 have hm:=B_middle (K:=K) (2*j+1) j rfl
 rw[hm,B_succ]
 have ha:=B_adj (K:=K) (2*j) j
 have hc:n (K:=K) (2*j)=2*n j:=by rw[show 2*j=j+j by omega,n_add];grind
 rw[hc] at ha
 grind
theorem S_step (j:Nat):(2*n j+2)*S (K:=K) (j+1)=(2*n j+1)*S j:=by
 unfold S
 rw[p4_step]
 have h:=central_next (K:=K) j
 have hi:=Field.mul_inv_cancel (show (4:K)≠0 by grind)
 have hh:=congrArg (fun v:K=>2*v*p4 j*4⁻¹) h
 change 2*((n j+1)*B (2*(j+1)) (j+1))*p4 j*4⁻¹=2*(2*(2*n j+1)*B (2*j) j)*p4 j*4⁻¹ at hh
 have he:(2:K)*(2*(2*n j+1)*B (2*j) j)*p4 j*4⁻¹=(4*4⁻¹)*((2*n j+1)*B (2*j) j*p4 j):=by grind
 rw[he,hi] at hh
 grind
theorem S_nonneg (j:Nat):0≤S (K:=K) j:=by
 unfold S
 exact OrderedRing.mul_nonneg (B_nonneg _ _) (by have h:=p4_pos (K:=K) j;grind)
theorem S_lower (j:Nat):1≤(4*n j+1)*S (K:=K) j*S j:=by
 induction j with
 | zero=>unfold S;rw[n_zero,show 2*0=0 by omega,B_zero_right,p4_zero];grind
 | succ j ih =>
   rw[n_succ]
   let N:=n (K:=K) j
   let A:=S (K:=K) j
   let E:=S (K:=K) (j+1)
   let D:=2*N+2
   have hD:0<D:=by dsimp[D,N];have h:=n_nonneg (K:=K) j;grind
   have hD2:0<D*D:=OrderedRing.mul_pos hD hD
   have hS:D*E=(2*N+1)*A:=S_step j
   have hSq:=congrArg (fun x:K=>x*x) hS
   have hEq:(4*(N+1)+1)*(2*N+1)*(2*N+1)=(4*N+1)*D*D+1:=by dsimp[D];grind
   have hI:1≤(4*N+1)*A*A:=ih
   have hMul:=OrderedRing.mul_le_mul_of_nonneg_right hI (show 0≤D*D by grind)
   have hEq2:=congrArg (fun v:K=>v*A*A) hEq
   have hSq2:=congrArg (fun v:K=>(4*(N+1)+1)*v) hSq
   have hA:=sq_nonneg A
   change 1≤(4*(N+1)+1)*E*E
   by_cases h:1≤(4*(N+1)+1)*E*E
   · exact h
   · have hn:(4*(N+1)+1)*E*E<1:=by grind
     have hh:=OrderedRing.mul_lt_mul_of_pos_right hn hD2
     change (4*(N+1)+1)*E*E*(D*D)<1*(D*D) at hh
     -- Rearrange both weighted squares explicitly.
     have hEq3:(4*(N+1)+1)*E*E*(D*D)=(4*(N+1)+1)*(D*E*(D*E)):=by grind
     rw[hEq3,hSq2] at hh
     grind
theorem sum_split (a b:Nat)(f:Nat→K):sumN (a+b) f=sumN a f+sumN b (fun i=>f (a+i)):=by
 induction b with
 | zero=>rw[show a+0=a by omega,sum_zero];grind
 | succ b ih=>rw[show a+(b+1)=a+b+1 by omega,sum_succ,ih,sum_succ];grind
theorem block_lower (N:Nat)(hN:0<N):
 (8:K)⁻¹≤sumN N (fun i=>S (K:=K) (N+i)*S (N+i)):=by
 have hn:=n_pos (K:=K) N hN
 have h8:0<(8:K)*n N:=by grind
 have hinv:=inv_pos _ h8
 let C:K:=((8:K)*n N)⁻¹
 have hCan:(8:K)*n N*C=1:=Field.mul_inv_cancel (by grind)
 have hPoint:∀i,i<N→C≤S (K:=K) (N+i)*S (N+i):=by
   intro i hi
   have hNi:=n_le (K:=K) (i+1) N (by omega)
   rw[n_succ] at hNi
   have hN1:=n_le (K:=K) 1 N (by omega)
   rw[n_one] at hN1
   have hBound:4*n (K:=K) (N+i)+1≤8*n N:=by rw[n_add];grind
   have hS:=S_lower (K:=K) (N+i)
   have hq:=sq_nonneg (S (K:=K) (N+i))
   have hMul:=OrderedRing.mul_le_mul_of_nonneg_right hBound hq
   by_cases hp:C≤S (K:=K) (N+i)*S (N+i)
   · exact hp
   · have hh:=OrderedRing.mul_lt_mul_of_pos_left (show S (K:=K) (N+i)*S (N+i)<C by grind) h8
     grind
 have hSum:=sum_le N (fun _=>C) (fun i=>S (K:=K) (N+i)*S (N+i)) hPoint
 rw[sum_const] at hSum
 have hInv8:=Field.mul_inv_cancel (show (8:K)≠0 by grind)
 have he:n (K:=K) N*C=(8:K)⁻¹:=by
   have e:=congrArg (fun v:K=>v*(8:K)⁻¹) hCan
   change 8*n N*C*(8:K)⁻¹=1*(8:K)⁻¹ at e
   have he':8*n (K:=K) N*C*(8:K)⁻¹=(8*8⁻¹)*(n N*C):=by grind
   rw[he',hInv8] at e;grind
 rwa[he] at hSum
def dyad : Nat→Nat
| 0=>1
| j+1=>2*dyad j
theorem dyad_pos (j:Nat):0<dyad j:=by induction j with | zero=>decide | succ j ih=>change 0<2*dyad j;omega
theorem dyad_growth (j:Nat):
 n (K:=K) j*(8:K)⁻¹≤sumN (dyad j) (fun i=>S (K:=K) i*S i):=by
 induction j with
 | zero=>
   rw[n_zero]
   have h:=sum_nonneg (dyad 0) (fun i=>S (K:=K) i*S i) (fun i _=>sq_nonneg _)
   grind
 | succ j ih=>
   change n (K:=K) (j+1)*(8:K)⁻¹≤sumN (2*dyad j) (fun i=>S (K:=K) i*S i)
   rw[show 2*dyad j=dyad j+dyad j by omega,sum_split,n_succ]
   have h:=block_lower (K:=K) (dyad j) (dyad_pos j)
   grind
#print axioms central_next
#print axioms S_step
#print axioms S_nonneg
#print axioms S_lower
#print axioms sum_split
#print axioms block_lower
#print axioms dyad_pos
#print axioms dyad_growth
end SandpileSurvival

