import InradiusVectorWalk
import InradiusExact
namespace InradiusProjectionSeries
open Lean.Grind SandpileField SandpileGrid SandpileWalk SandpileMass DictionaryFinite InradiusDirection InradiusRestricted InradiusAxisExpect InradiusOneAxis InradiusProjection InradiusVectorWalk InradiusExact SmartMatrixLimit SmartRealCompactness SmartSupConvolution
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
noncomputable def rootSeq (sup:SupExists (K:=K))(j:Nat):K:=Classical.choose (sqrt_pos sup (n (j+1)) (n_pos (K:=K) _ (by omega)))
theorem root_spec (sup:SupExists (K:=K))(j:Nat):
 0<rootSeq sup j∧rootSeq sup j*rootSeq sup j=n (j+1):=Classical.choose_spec (sqrt_pos sup (n (j+1)) (n_pos (K:=K) _ (by omega)))
theorem root_initial (sup:SupExists (K:=K)):rootSeq sup 0=1:=by
 have h:=root_spec sup 0
 rw[n_one] at h
 have hFact:(rootSeq sup 0-1)*(rootSeq sup 0+1)=0:=by grind
 have hPos:0<rootSeq sup 0+1:=by grind
 have hC:=Field.mul_inv_cancel (show rootSeq sup 0+1≠0 by grind)
 grind
theorem root_weight (a b:K)(ha:0<a)(hb:0<b)(ha1:1≤a*a)(h:b*b=a*a+1):
 (a*a*b)⁻¹≤3*(a⁻¹-b⁻¹):=by
 have hA:0<a*a:=OrderedRing.mul_pos ha ha
 have hab:0<a*b:=OrderedRing.mul_pos ha hb
 have hB:0<a*a*b:=OrderedRing.mul_pos hA hb
 have hC:0<a+b:=by grind
 have hP:0<a*a*b*(a+b):=OrderedRing.mul_pos hB hC
 have hca:=Field.mul_inv_cancel (show a≠0 by grind)
 have hcb:=Field.mul_inv_cancel (show b≠0 by grind)
 have hcd:=Field.mul_inv_cancel (show a*a*b≠0 by grind)
 have hab2:b≤2*a:=by
   by_cases hc:b≤2*a
   · exact hc
   · have h1:0<b-2*a:=by grind
     have h2:0<b+2*a:=by grind
     have hm:=OrderedRing.mul_pos h1 h2
     grind
 have hM:a+b≤3*a:=by grind
 have hL:(a*a*b)⁻¹*(a*a*b*(a+b))=a+b:=by
   have he:(a*a*b)⁻¹*(a*a*b*(a+b))=((a*a*b)*(a*a*b)⁻¹)*(a+b):=by grind
   rw[he,hcd];grind
 have hR:3*(a⁻¹-b⁻¹)*(a*a*b*(a+b))=3*a:=by
   have he:3*(a⁻¹-b⁻¹)*(a*a*b*(a+b))=3*a*(b*(a*a⁻¹)-a*(b*b⁻¹))*(a+b):=by grind
   rw[he,hca,hcb]
   grind
 by_cases hn:(a*a*b)⁻¹≤3*(a⁻¹-b⁻¹)
 · exact hn
 · have hh:=OrderedRing.mul_lt_mul_of_pos_right (show 3*(a⁻¹-b⁻¹)<(a*a*b)⁻¹ by grind) hP
   rw[hR,hL] at hh
   grind
theorem weighted_projection_bound {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(p:Fin d→K)(i:Fin d)(hi:p i≠0)(j:Nat)(x:K):
 (n (j+1))⁻¹*projectionMass p (j+1) x≤6*n d*((rootSeq sup j)⁻¹-(rootSeq sup (j+1))⁻¹):=by
 let a:=rootSeq sup j
 let b:=rootSeq sup (j+1)
 let P:=projectionMass p (j+1) x
 have ha:0<a:=(root_spec sup j).1
 have hb:0<b:=(root_spec sup (j+1)).1
 have hA:a*a=n (j+1):=(root_spec sup j).2
 have hB:b*b=n (j+1+1):=(root_spec sup (j+1)).2
 rw[n_succ,←hA] at hB
 have ha1:1≤a*a:=by rw[hA];have h:=n_le (K:=K) 1 (j+1) (by omega);rwa[n_one] at h
 have hD1:=n_le (K:=K) 1 d (by omega)
 rw[n_one] at hD1
 have hD:=n_pos (K:=K) d hd
 have hP:0≤P:=(projection_square hd p i hi (j+1) x).1
 have hPS: (n (j+1)+1)*P*P≤4*n d:=(projection_square hd p i hi (j+1) x).2
 have hSQ:(b*P)*(b*P)≤4*n d:=by
   have he:(b*P)*(b*P)=(b*b)*P*P:=by grind
   rw[he,hB,hA]
   exact hPS
 have hPD:0≤b*P:=OrderedRing.mul_nonneg (by grind) hP
 have hDprod:=OrderedRing.mul_nonneg (show 0≤n (K:=K) d-1 by grind) (show 0≤4*n (K:=K) d by grind)
 have hS:b*P≤2*n d:=by
   by_cases hn:b*P≤2*n d
   · exact hn
   · have h1:=OrderedRing.mul_pos (show 0<b*P-2*n d by grind) (show 0<b*P+2*n d by grind)
     grind
 have hbI:=inv_pos _ hb
 have haI:=inv_pos _ (OrderedRing.mul_pos ha ha)
 have hbC:=Field.mul_inv_cancel (show b≠0 by grind)
 have haC:=Field.mul_inv_cancel (show a*a≠0 by grind)
 have hC:=Field.mul_inv_cancel (show a*a*b≠0 by have h:=OrderedRing.mul_pos (OrderedRing.mul_pos ha ha) hb;grind)
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right hS (show 0≤b⁻¹ by grind)
 have hE:b*P*b⁻¹=P:=by grind
 rw[hE] at hM
 have hM2:=OrderedRing.mul_le_mul_of_nonneg_left hM (show 0≤(a*a)⁻¹ by grind)
 have hProd:(a*a)⁻¹*b⁻¹=(a*a*b)⁻¹:=by
   have he:(a*a)⁻¹*b⁻¹*(a*a*b)=(a*a*(a*a)⁻¹)*(b*b⁻¹):=by grind
   rw[haC,hbC] at he
   grind
 have hW:=root_weight a b ha hb ha1 hB
 have hM3:=OrderedRing.mul_le_mul_of_nonneg_left hW (show 0≤2*n (K:=K) d by grind)
 have e1:(a*a)⁻¹*(2*n d*b⁻¹)=2*n d*((a*a)⁻¹*b⁻¹):=by grind
 rw[e1,hProd] at hM2
 have e2:2*n d*(3*(a⁻¹-b⁻¹))=6*n d*(a⁻¹-b⁻¹):=by grind
 rw[e2] at hM3
 change (n (j+1))⁻¹*P≤6*n d*(a⁻¹-b⁻¹)
 rw[←hA]
 exact Std.IsPreorder.le_trans _ _ _ hM2 hM3
theorem sum_projection_bound {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(p:Fin d→K)(i:Fin d)(hi:p i≠0)(N:Nat)(x:K):
 sumN N (fun j=>(n (j+1))⁻¹*projectionMass p (j+1) x)≤6*n d:=by
 have h:sumN N (fun j=>(n (j+1))⁻¹*projectionMass p (j+1) x)≤
    sumN N (fun j=>6*n d*((rootSeq sup j)⁻¹-(rootSeq sup (j+1))⁻¹)):=by
   apply SandpileMass.sum_le
   intro j hj
   exact weighted_projection_bound sup hd p i hi j x
 rw[sum_scale] at h
 have he:=telescope (K:=K) N 0 (fun j=>(rootSeq sup j)⁻¹)
 simp only [Nat.zero_add] at he
 rw[he,root_initial] at h
 have hI:=inv_pos _ (root_spec sup N).1
 have h1:((1:K)⁻¹)=1:=by have h:=Field.mul_inv_cancel (show (1:K)≠0 by grind);grind
 rw[h1] at h
 have hD:=n_nonneg (K:=K) d
 have hM:=OrderedRing.mul_nonneg (show 0≤6*n (K:=K) d by grind) (show 0≤(rootSeq sup N)⁻¹ by grind)
 grind
#print axioms root_spec
#print axioms root_initial
#print axioms root_weight
#print axioms weighted_projection_bound
#print axioms sum_projection_bound
end InradiusProjectionSeries

