import InradiusAxisExpect
namespace InradiusProjection
open Lean.Grind SandpileField SandpileGrid SandpileWalk InradiusBinomial InradiusOneAxis InradiusAxisExpect
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
def recip (m:Nat):K:=(n m+1)⁻¹
theorem recip_pos (m:Nat):0<recip (K:=K) m:=by unfold recip;exact inv_pos _ (by have h:=n_nonneg (K:=K) m;grind)
theorem recip_step (m:Nat):recip (K:=K) (m+1)≤recip m-recip m*recip m*(2:K)⁻¹:=by
 let A:=n (K:=K) m+1
 let B:=A+1
 have hN:=n_nonneg (K:=K) m
 have hA:0<A:=by dsimp[A];grind
 have hB:0<B:=by dsimp[B];grind
 have hAi:=inv_pos _ hA
 have hBi:=inv_pos _ hB
 have hAC:=Field.mul_inv_cancel (show A≠0 by grind)
 have hBC:=Field.mul_inv_cancel (show B≠0 by grind)
 have h2:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
 have h2i:=inv_pos (2:K) (by grind)
 have hBound:B≤2*A:=by dsimp[A,B];grind
 have hP:=OrderedRing.mul_le_mul_of_nonneg_right hBound (show 0≤A⁻¹*B⁻¹ from OrderedRing.mul_nonneg (by grind) (by grind))
 have hP1:B*(A⁻¹*B⁻¹)=A⁻¹:=by
   have h:B*(A⁻¹*B⁻¹)=(B*B⁻¹)*A⁻¹:=by grind
   rw[h,hBC];grind
 have hP2:2*A*(A⁻¹*B⁻¹)=2*B⁻¹:=by
   have h:2*A*(A⁻¹*B⁻¹)=2*(A*A⁻¹)*B⁻¹:=by grind
   rw[h,hAC];grind
 rw[hP1,hP2] at hP
 have hHalf:=OrderedRing.mul_le_mul_of_nonneg_right hP (show 0≤(2:K)⁻¹ by grind)
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left (show A⁻¹*(2:K)⁻¹≤B⁻¹ by grind) (show 0≤A⁻¹ by grind)
 have hDiff:A⁻¹-B⁻¹=A⁻¹*B⁻¹:=by
   have h1:(B-A)*A⁻¹*B⁻¹=(B*B⁻¹)*A⁻¹-(A*A⁻¹)*B⁻¹:=by grind
   rw[hAC,hBC] at h1
   have he:B-A=1:=by dsimp[B];grind
   rw[he] at h1
   grind
 unfold recip
 rw[n_succ]
 change B⁻¹≤A⁻¹-A⁻¹*A⁻¹*(2:K)⁻¹
 grind
def meanRecip (d:Nat)(i:Fin d)(N:Nat):K:=expect d N (fun xs=>recip (countAxis i xs))
theorem mean_pos (d:Nat)(hd:0<d)(i:Fin d)(N:Nat):0<meanRecip (K:=K) d i N:=
 expect_pos d hd N _ (fun _xs=>recip_pos _)
theorem mean_decay (d:Nat)(hd:0<d)(i:Fin d)(N:Nat):
 meanRecip (K:=K) d i (N+1)≤meanRecip d i N-(n d)⁻¹*(2:K)⁻¹*meanRecip d i N*meanRecip d i N:=by
 unfold meanRecip
 rw[count_expect_step d hd N i (recip (K:=K))]
 let f:List (Fin d)→K:=fun xs=>recip (countAxis i xs)
 let A:=expect d N f
 let B:K:=expect d N (fun xs=>recip (countAxis i xs+1))
 have hE:=expect_le d hd N (fun xs=>recip (K:=K) (countAxis i xs+1))
   (fun xs=>f xs-(2:K)⁻¹*(f xs*f xs)) (by intro xs;have h:=recip_step (K:=K) (countAxis i xs);dsimp[f];grind)
 rw[expect_sub,expect_scale] at hE
 have hJ:=jensen_square d hd N f
 have hI:=inv_pos _ (n_pos (K:=K) d hd)
 have h2:=inv_pos (2:K) (by grind)
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left hJ (show 0≤(2:K)⁻¹ by grind)
 have hB:B≤A-(2:K)⁻¹*A*A:=by dsimp[A,B];grind
 have hM2:=OrderedRing.mul_le_mul_of_nonneg_left hB (show 0≤(n (K:=K) d)⁻¹ by grind)
 change (n (K:=K) d)⁻¹*B+(1-(n d)⁻¹)*A≤A-(n d)⁻¹*(2:K)⁻¹*A*A
 grind
theorem inv_growth (x y c:K)(hx:0<x)(hy:0<y)(hc:0<c)(h:y≤x-c*x*x):x⁻¹+c≤y⁻¹:=by
 have hxI:=inv_pos _ hx
 have hyI:=inv_pos _ hy
 have hxc:=Field.mul_inv_cancel (show x≠0 by grind)
 have hyc:=Field.mul_inv_cancel (show y≠0 by grind)
 have hPos:=OrderedRing.mul_pos hc hx
 have hc2:=OrderedRing.mul_nonneg (show 0≤c*x by grind) (show 0≤x by grind)
 have hLeak:=OrderedRing.mul_le_mul_of_nonneg_left (show y≤x by grind) (show 0≤c*x by grind)
 have hB:y+c*x*y≤x:=by grind
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right hB (show 0≤x⁻¹*y⁻¹ from OrderedRing.mul_nonneg (by grind) (by grind))
 have hE1:(y+c*x*y)*(x⁻¹*y⁻¹)=x⁻¹+c:=by
   have he:(y+c*x*y)*(x⁻¹*y⁻¹)=(y*y⁻¹)*x⁻¹+c*(x*x⁻¹)*(y*y⁻¹):=by grind
   rw[he,hxc,hyc];grind
 have hE2:x*(x⁻¹*y⁻¹)=y⁻¹:=by
   have he:x*(x⁻¹*y⁻¹)=(x*x⁻¹)*y⁻¹:=by grind
   rw[he,hxc];grind
 rwa[hE1,hE2] at hM
theorem mean_inverse_lower (d:Nat)(hd:0<d)(i:Fin d)(N:Nat):
 1+n (K:=K) N*(n d)⁻¹*(2:K)⁻¹≤(meanRecip (K:=K) d i N)⁻¹:=by
 induction N with
 | zero=>
   change (1:K)+n 0*(n d)⁻¹*(2:K)⁻¹≤((n 0+1:K)⁻¹)⁻¹
   rw[n_zero]
   have h:((0:K)+1)=1:=by grind
   rw[h]
   have hi:((1:K)⁻¹)⁻¹=1:=by have h:=Field.mul_inv_cancel (show (1:K)≠0 by grind);grind
   rw[hi];grind
 | succ N ih=>
   rw[n_succ]
   have hdI:=inv_pos _ (n_pos (K:=K) d hd)
   have hI2:=inv_pos (2:K) (by grind)
   have hC:=OrderedRing.mul_pos hdI hI2
   have h:=inv_growth (meanRecip (K:=K) d i N) (meanRecip d i (N+1)) _ (mean_pos d hd i N) (mean_pos d hd i (N+1)) hC (mean_decay d hd i N)
   grind
theorem mean_bound (d:Nat)(hd:0<d)(i:Fin d)(N:Nat):
 (n (K:=K) N+1)*meanRecip (K:=K) d i N≤2*n d:=by
 let A:=meanRecip (K:=K) d i N
 have hA:0<A:=mean_pos d hd i N
 have hI:=mean_inverse_lower (K:=K) d hd i N
 have hCanA:=Field.mul_inv_cancel (show A≠0 by grind)
 have hD:=n_pos (K:=K) d hd
 have hCanD:=Field.mul_inv_cancel (show n (K:=K) d≠0 by grind)
 have h2:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
 have hD1:=n_le (K:=K) 1 d (by omega)
 rw[n_one] at hD1
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right hI (show 0≤A by grind)
 have hR:(meanRecip (K:=K) d i N)⁻¹*A=1:=by change A⁻¹*A=1;grind
 rw[hR] at hM
 have hM2:=OrderedRing.mul_le_mul_of_nonneg_right hM (show 0≤2*n (K:=K) d by grind)
 have hEq:(1+n (K:=K) N*(n d)⁻¹*(2:K)⁻¹)*A*(2*n d)=A*(2*n d)+n N*A:=by
   have he:(1+n (K:=K) N*(n d)⁻¹*(2:K)⁻¹)*A*(2*n d)=A*(2*n d)+n N*A*(n d*(n d)⁻¹)*(2*2⁻¹):=by grind
   rw[he,hCanD,h2];grind
 rw[hEq] at hM2
 have hA2:=OrderedRing.mul_le_mul_of_nonneg_right (show (1:K)≤2*n (K:=K) d by grind) (show 0≤A by grind)
 change (n N+1)*A≤2*n d
 grind
noncomputable def projectionMass {d:Nat}(p:Fin d→K)(N:Nat)(x:K):K:=
 expect d N (fun xs=>walk p xs delta x)
theorem projection_square {d:Nat}(hd:0<d)(p:Fin d→K)(i:Fin d)(hi:p i≠0)(N:Nat)(x:K):
 0≤projectionMass p N x∧(n N+1)*projectionMass p N x*projectionMass p N x≤4*n d:=by
 let A:=projectionMass p N x
 let f:List (Fin d)→K:=fun xs=>centralProb (countAxis i xs)
 let B:=expect d N f
 have h0:0≤A:=expect_nonneg d hd N _ (fun xs=>(projected_word_bound p i hi xs x).1)
 have hAB:A≤B:=expect_le d hd N _ _ (fun xs=>(projected_word_bound p i hi xs x).2)
 have hSq:=square_mono A B h0 hAB
 have hJ:=jensen_square d hd N f
 have hC:∀xs:List (Fin d),f xs*f xs≤2*recip (K:=K) (countAxis i xs):=by
   intro xs
   let m:=countAxis i xs
   have h:=central_square (K:=K) m
   have hPos:0<n (K:=K) m+1:=by have h:=n_nonneg (K:=K) m;grind
   have hI:=inv_pos _ hPos
   have hCan:=Field.mul_inv_cancel (show n (K:=K) m+1≠0 by grind)
   have hM:=OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤(n (K:=K) m+1)⁻¹ by grind)
   change centralProb (K:=K) m*centralProb m≤2*(n m+1)⁻¹
   have he:(n (K:=K) m+1)*centralProb m*centralProb m*(n m+1)⁻¹=((n m+1)*(n m+1)⁻¹)*(centralProb m*centralProb m):=by grind
   rw[he,hCan] at hM
   grind
 have hE:=expect_le d hd N (fun xs=>f xs*f xs) (fun xs=>2*recip (K:=K) (countAxis i xs)) hC
 rw[expect_scale] at hE
 have hR: A*A≤2*meanRecip (K:=K) d i N:=by unfold meanRecip;dsimp[B] at hSq;grind
 have hN:=n_nonneg (K:=K) N
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left hR (show 0≤n (K:=K) N+1 by grind)
 have hB:=mean_bound (K:=K) d hd i N
 exact ⟨h0,by change (n N+1)*A*A≤4*n d;grind⟩
#print axioms recip_pos
#print axioms recip_step
#print axioms mean_pos
#print axioms mean_decay
#print axioms inv_growth
#print axioms mean_inverse_lower
#print axioms mean_bound
#print axioms projection_square
end InradiusProjection

