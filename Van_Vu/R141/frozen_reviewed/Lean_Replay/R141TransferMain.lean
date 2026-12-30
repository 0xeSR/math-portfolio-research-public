import R141HullLocalization
namespace R141TransferMain
open Lean.Grind R141Admissible R141AdmissibleCoupling R141L2 R141Standardize R141Wasserstein
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def fixedSample {Ω:Type}(F:Nat→Ω→K)(n:Nat)(ω:Nat×Ω):K:=F n ω.2
def randomSample {Ω:Type}(F:Nat→Ω→K)(ω:Nat×Ω):K:=F ω.1 ω.2
theorem fixed_random_clt_transfer {Ω:Type}
 (P:Expectation Ω K)(PC:Expectation Nat K)(PJ:Expectation (Nat×Ω) K)
 (F:Nat→Ω→K)(hvalid:∀i,P.valid (F i))(hF:∀i ω,0≤F i ω∧F i ω≤1)
 (cutoff n:Nat)(hn:cutoff≤n)
 (d b:K)(hd0:0≤d)(hb0:0≤b)
 (hd:∀i,cutoff≤i→P.E (fun ω=>increment F i ω*increment F i ω)≤d)
 (hb:∀i l,cutoff≤i→i<l→P.E (fun ω=>increment F i ω*increment F l ω)≤b)
 (hCV:PC.valid (diffSecond P F n))
 (hL:PC.valid (fun j=>(R141AdmissibleCoupling.distance n j:K)))
 (hT:PC.valid (tail cutoff))
 (M1 M2 eps δ sf sg v c C B:K)
 (hm1:PC.E (fun j=>(R141AdmissibleCoupling.distance n j:K))≤M1)
 (hm2:PC.E (fun j=>(R141AdmissibleCoupling.distance n j:K)*(R141AdmissibleCoupling.distance n j:K))≤M2)
 (ht:PC.E (tail cutoff)≤eps)
 (hδ:0≤δ)(hδsq:d*M1+b*M2+eps≤δ*δ)
 (hff:PJ.valid (fixedSample F n))(hgg:PJ.valid (randomSample F))
 -- Independent sample count and the common sequence (product integral).
 (hProd:second PJ (fun ω=>fixedSample F n ω-randomSample F ω)=PC.E (diffSecond P F n))
 (hsf:0≤sf)(hsg:0<sg)(hsmall:2*δ≤sg)
 (hfvar:sdSq PJ (fixedSample F n)=sf*sf)(hgvar:sdSq PJ (randomSample F)=sg*sg)
 (hc:0≤c)(hv:0≤v)(hvarl:c*v≤sg*sg)(hvaru:sg*sg≤C*v)
 (G:(K→K)→K)
 (hgood:∀h,LipschitzOne h→PJ.valid (fun ω=>h (standardized PJ (fixedSample F n) sf ω))∧
                       PJ.valid (fun ω=>h (standardized PJ (randomSample F) sg ω)))
 (hPoisson:∀h,LipschitzOne h→PJ.E (fun ω=>h (standardized PJ (randomSample F) sg ω))-G h≤B∧
     G h-PJ.E (fun ω=>h (standardized PJ (randomSample F) sg ω))≤B):
 (c*v≤4*(sf*sf)∧sf*sf≤4*C*v)∧
 ∀h,LipschitzOne h→PJ.E (fun ω=>h (standardized PJ (fixedSample F n) sf ω))-G h≤B+2*δ*sg⁻¹∧
 G h-PJ.E (fun ω=>h (standardized PJ (fixedSample F n) sf ω))≤B+2*δ*sg⁻¹:=by
 have hh:=random_count_second_moment P PC F hvalid hF cutoff n hn d b hd0 hb0 hd hb hCV hL hT M1 M2 eps hm1 hm2 ht
 have hdiff:second PJ (fun ω=>fixedSample F n ω-randomSample F ω)≤δ*δ:=by rw[hProd];grind
 have hsd:=sd_difference PJ _ _ hff hgg δ sf sg hδ hsf (by grind) hfvar hgvar hdiff
 have hsf':0<sf:=by grind
 refine ⟨variance_matching_transfer PJ _ _ hff hgg δ sf sg v c C hδ hsf (by grind) hfvar hgvar hdiff hsmall hc hv hvarl hvaru,?_⟩
 exact gaussian_test_transfer PJ _ _ hff hgg δ sf sg B hδ hsf' hsg hfvar hgvar hdiff G hgood hPoisson
theorem depoissonized_relative_bound (δ σ t V C c r u D:K)
 (hδ:0≤δ)(hσ:0<σ)(_ht:0<t)(hV:0<V)(_hC:0≤C)(_hc:0<c)
 (hr:0≤r)(hu:0≤u)(hD:0≤D)
 (hsigma:c*(t*t)*V≤σ*σ)
 (hδsq:δ*δ≤C*(t*t)*V*(r*r+u*u))
 (hDsq:C≤D*D*c):
 δ*σ⁻¹≤D*(r+u):=by
 have hru:=OrderedRing.mul_nonneg hr hu
 have hsum:0≤r*r+u*u:=by have h1:=sq_nonneg r;have h2:=sq_nonneg u;unfold sq at *;grind
 have hsum_le:r*r+u*u≤(r+u)*(r+u):=by grind
 have htV:=OrderedRing.mul_nonneg (sq_nonneg t) (show 0≤V by grind)
 unfold sq at htV
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hDsq htV
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right h1 hsum
 have he1:C*(t*t*V)*(r*r+u*u)=C*(t*t)*V*(r*r+u*u):=by grind
 have he2:D*D*c*(t*t*V)*(r*r+u*u)=D*D*(r*r+u*u)*(c*(t*t)*V):=by grind
 rw[he1,he2] at h2
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left hsigma (OrderedRing.mul_nonneg (sq_nonneg D) hsum)
 unfold sq at h3
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left hsum_le (sq_nonneg D)
 unfold sq at h4
 have h5:=OrderedRing.mul_le_mul_of_nonneg_right h4 (sq_nonneg σ)
 unfold sq at h5
 have hsq:δ*δ≤D*D*((r+u)*(r+u))*(σ*σ):=by grind
 have hpos:0≤σ⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hcan:σ*σ⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hm:=OrderedRing.mul_le_mul_of_nonneg_right hsq (sq_nonneg σ⁻¹)
 unfold sq at hm
 have he3:δ*δ*(σ⁻¹*σ⁻¹)=(δ*σ⁻¹)*(δ*σ⁻¹):=by grind
 have he4:D*D*((r+u)*(r+u))*(σ*σ)*(σ⁻¹*σ⁻¹)=(D*(r+u))*(D*(r+u)):=by grind
 rw[he3,he4] at hm
 exact nonneg_root_le _ _ (OrderedRing.mul_nonneg hδ hpos) (OrderedRing.mul_nonneg hD (by grind)) hm
theorem Poisson_stein_scale_bound (σ t V vhalf vpow c C1 C2 normA normB:K)
 (hσ:0<σ)(ht:0<t)(_hV:0<V)(hvhalf:0<vhalf)(hvpow:0≤vpow)(hc:0<c)
 (hC1:0≤C1)(hC2:0≤C2)(hA:0≤normA)(_hB:0≤normB)
 (hhalf:vhalf*vhalf=V)
 (hvar:c*(t*t)*V≤σ*σ)
 (hA2:normA≤C1*t*vhalf)(hB2:normB≤C2*t*vpow):
 normB*normA*(σ*σ)⁻¹≤(C1*C2)*c⁻¹*(vpow*vhalf⁻¹):=by
 have htp:0≤t:=by grind
 have hprod1:=OrderedRing.mul_le_mul_of_nonneg_right hB2 hA
 have hprod2:=OrderedRing.mul_le_mul_of_nonneg_left hA2 (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hC2 htp) hvpow)
 have hprod:normB*normA≤C1*C2*(t*t)*vhalf*vpow:=by grind
 have hσsq:0<σ*σ:=OrderedRing.mul_pos hσ hσ
 have hcInv:0≤c⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hvInv:0≤vhalf⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hco:0≤C1*C2*c⁻¹*(vpow*vhalf⁻¹):=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hC1 hC2) hcInv) (OrderedRing.mul_nonneg hvpow hvInv)
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hvar hco
 have hcInvEq:c*c⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hvInvEq:vhalf*vhalf⁻¹=1:=Field.mul_inv_cancel (by grind)
 have he:C1*C2*c⁻¹*(vpow*vhalf⁻¹)*(c*(t*t)*V)=C1*C2*(t*t)*vhalf*vpow:=by rw[←hhalf];grind
 rw[he] at hmul
 apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hσsq).1
 have hcan:(σ*σ)*(σ*σ)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have heal:normB*normA*(σ*σ)⁻¹*(σ*σ)=normB*normA:=by grind
 rw[heal]
 grind
end R141TransferMain
#print axioms R141TransferMain.fixed_random_clt_transfer
#print axioms R141TransferMain.depoissonized_relative_bound
#print axioms R141TransferMain.Poisson_stein_scale_bound
