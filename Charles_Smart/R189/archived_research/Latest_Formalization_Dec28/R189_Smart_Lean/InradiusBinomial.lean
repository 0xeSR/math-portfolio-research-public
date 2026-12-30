import SandpileSurvival
namespace InradiusBinomial
open Lean.Grind SandpileField SandpileGrid SandpileWalk SandpileMass SandpileOccupation SandpileSurvival
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
theorem adjacent_left (t k:Nat)(h:2*k+1≤t):B (K:=K) t k≤B t (k+1):=by
 have hA:=B_adj (K:=K) t k
 have hN:=n_le (K:=K) (2*k+1) t h
 have hEq:n (K:=K) (2*k+1)=2*n k+1:=by rw[show 2*k+1=k+k+1 by omega,n_succ,n_add];grind
 rw[hEq] at hN
 have h0:=B_nonneg (K:=K) t k
 have hP:0<n (K:=K) k+1:=by have h:=n_nonneg (K:=K) k;grind
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left (show n (K:=K) k+1≤n t-n k by grind) h0
 by_cases he:B (K:=K) t k≤B t (k+1)
 · exact he
 · have h2:=OrderedRing.mul_lt_mul_of_pos_right (show B (K:=K) t (k+1)<B t k by grind) hP
   grind
theorem adjacent_right (t k:Nat)(h:t≤2*k+1):B (K:=K) t (k+1)≤B t k:=by
 have hA:=B_adj (K:=K) t k
 have hN:=n_le (K:=K) t (2*k+1) h
 have hEq:n (K:=K) (2*k+1)=2*n k+1:=by rw[show 2*k+1=k+k+1 by omega,n_succ,n_add];grind
 rw[hEq] at hN
 have h0:=B_nonneg (K:=K) t k
 have hP:0<n (K:=K) k+1:=by have h:=n_nonneg (K:=K) k;grind
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left (show n (K:=K) t-n k≤n k+1 by grind) h0
 by_cases he:B (K:=K) t (k+1)≤B t k
 · exact he
 · have h2:=OrderedRing.mul_lt_mul_of_pos_right (show B (K:=K) t k<B t (k+1) by grind) hP
   grind
theorem central_max (t k:Nat):B (K:=K) t k≤B t ((t+1)/2):=by
 let m:Nat:=(t+1)/2
 by_cases h:k≤m
 · have hAll:∀j:Nat,j≤m→B (K:=K) t j≤B t m:=by
     intro j hj
     have hd:∃r:Nat,j+r=m:=⟨m-j,by omega⟩
     obtain ⟨r,hr⟩:=hd
     have hInd:∀r:Nat,∀j:Nat,j+r=m→B (K:=K) t j≤B t m:=by
       intro r
       induction r with
       | zero=>
         intro j hj
         have he:j=m:=by omega
         rw[he];grind
       | succ r ih=>
         intro j hj
         have h1:=ih (j+1) (by omega)
         have h2:=adjacent_left (K:=K) t j (by dsimp[m] at *;omega)
         grind
     exact hInd r j hr
   exact hAll k h
 · have hInd:∀r:Nat,B (K:=K) t (m+r)≤B t m:=by
     intro r
     induction r with
     | zero=>rw[Nat.add_zero];grind
     | succ r ih=>
       have h2:=adjacent_right (K:=K) t (m+r) (by dsimp[m];omega)
       have he:m+(r+1)=m+r+1:=by omega
       rw[he]
       grind
   have he:k=m+(k-m):=by omega
   rw[he]
   exact hInd _
def p2 : Nat→K
 |0=>1
 |t+1=>p2 t*2⁻¹
theorem p2_pos (t:Nat):0<p2 (K:=K) t:=by
 induction t with
 | zero=>change 0<(1:K);grind
 | succ t ih=>exact OrderedRing.mul_pos ih (inv_pos _ (by grind))
theorem p2_even (n:Nat):p2 (K:=K) (2*n)=p4 n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   rw[show 2*(n+1)=2*n+1+1 by omega]
   change p2 (2*n)*(2:K)⁻¹*2⁻¹=p4 n*4⁻¹
   rw[ih]
   have h2:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
   have h4:=Field.mul_inv_cancel (show (4:K)≠0 by grind)
   have he:(2:K)⁻¹*2⁻¹=4⁻¹:=by
     have h:(4:K)*(2:K)⁻¹*2⁻¹=1:=by grind
     have hh:=congrArg (fun v:K=>v*(4:K)⁻¹) h
     change 4*2⁻¹*2⁻¹*4⁻¹=1*(4:K)⁻¹ at hh
     grind
   grind
theorem S_upper (j:Nat):(n (K:=K) j+1)*S j*S j≤1:=by
 induction j with
 | zero=>unfold S;rw[n_zero,show 2*0=0 by omega,B_zero_right,p4_zero];grind
 | succ j ih=>
   rw[n_succ]
   let N:=n (K:=K) j
   let A:=S (K:=K) j
   let B':=S (K:=K) (j+1)
   let D:=2*N+2
   have hN:0≤N:=n_nonneg j
   have hD:0<D:=by dsimp[D];grind
   have hD2:=OrderedRing.mul_pos hD hD
   have hS:D*B'=(2*N+1)*A:=S_step j
   have hSq:=congrArg (fun x:K=>x*x) hS
   have hI:(N+1)*A*A≤1:=ih
   have hPoly:(N+2)*(2*N+1)*(2*N+1)≤(N+1)*D*D:=by dsimp[D];grind
   have hA:=sq_nonneg A
   have hP:=OrderedRing.mul_le_mul_of_nonneg_right hPoly hA
   have hM:=OrderedRing.mul_le_mul_of_nonneg_right hI (show 0≤D*D by grind)
   change (N+1+1)*B'*B'≤1
   by_cases h:(N+1+1)*B'*B'≤1
   · exact h
   · have hp:=OrderedRing.mul_lt_mul_of_pos_right (show 1<(N+1+1)*B'*B' by grind) hD2
     have hEq:(N+1+1)*B'*B'*(D*D)=(N+2)*(D*B'*(D*B')):=by grind
     have hSq2:=congrArg (fun v:K=>(N+2)*v) hSq
     rw[hEq,hSq2] at hp
     grind
def centralProb (t:Nat):K:=p2 t*B t ((t+1)/2)
theorem central_nonneg (t:Nat):0≤centralProb (K:=K) t:=by
 unfold centralProb
 exact OrderedRing.mul_nonneg (by have h:=p2_pos (K:=K) t;grind) (B_nonneg _ _)
theorem central_even (j:Nat):centralProb (K:=K) (2*j)=S j:=by
 unfold centralProb S
 rw[p2_even,show (2*j+1)/2=j by omega];grind
theorem central_odd_le (j:Nat):centralProb (K:=K) (2*j+1)≤S j:=by
 unfold centralProb S
 rw[show (2*j+1+1)/2=j+1 by omega,B_succ]
 change p2 (2*j)*(2:K)⁻¹*(B (2*j) j+B (2*j) (j+1))≤B (2*j) j*p4 j
 rw[p2_even]
 have hB:=central_max (K:=K) (2*j) (j+1)
 rw[show (2*j+1)/2=j by omega] at hB
 have hp:=p4_pos (K:=K) j
 have hI:=inv_pos (2:K) (by grind)
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left (show B (K:=K) (2*j) j+B (2*j) (j+1)≤2*B (2*j) j by grind)
   (show 0≤p4 (K:=K) j*(2:K)⁻¹ from OrderedRing.mul_nonneg (by grind) (by grind))
 have hCan:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
 grind
theorem central_square (t:Nat):(n (K:=K) t+1)*centralProb t*centralProb t≤2:=by
 let j:=t/2
 by_cases h:t%2=0
 · have he:t=2*j:=by dsimp[j];omega
   rw[he,central_even]
   have hn:n (K:=K) (2*j)=2*n j:=by rw[show 2*j=j+j by omega,n_add];grind
   rw[hn]
   have hI:=S_upper (K:=K) j
   have hs:=sq_nonneg (S (K:=K) j)
   grind
 · have he:t=2*j+1:=by dsimp[j];omega
   rw[he]
   have hn:n (K:=K) (2*j+1)=2*n j+1:=by rw[show 2*j+1=j+j+1 by omega,n_succ,n_add];grind
   rw[hn]
   have hC:=central_odd_le (K:=K) j
   have hSq:=square_mono _ _ (central_nonneg (K:=K) (2*j+1)) hC
   have hN:=n_nonneg (K:=K) j
   have hM:=OrderedRing.mul_le_mul_of_nonneg_left hSq (show 0≤2*n (K:=K) j+1+1 by grind)
   have hI:=S_upper (K:=K) j
   grind
#print axioms adjacent_left
#print axioms adjacent_right
#print axioms central_max
#print axioms p2_pos
#print axioms p2_even
#print axioms S_upper
#print axioms central_nonneg
#print axioms central_even
#print axioms central_odd_le
#print axioms central_square
end InradiusBinomial

