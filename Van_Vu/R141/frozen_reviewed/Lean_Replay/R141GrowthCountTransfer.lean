
import R141LocalCountTransfer
namespace R141GrowthCountTransfer
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked SmartMatrixLimit SmartCompactSequence SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141Admissible R141AdmissibleCoupling R141L2 R141Standardize R141Wasserstein R141TransferMain R141LocalCountTransfer
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem count_growth_depoissonization {Ω:Type}(sup:SupExists (K:=K))(P:Expectation Ω K)
 (F:Nat→Ω→K)(hvalid:∀i,P.valid (F i))(hF:∀i ω,0≤F i ω∧F i ω≤1)
 (n:Nat)(d b:K)(hd:0≤d)(hb:0≤b)
 (hGrowth:∀j,¬2*j<n→diffSecond P F n j≤((distance n j:Nat):K)*d+(((distance n j:Nat):K)*((distance n j:Nat):K))*b):
 ∃D:K,0≤D∧D*D≤(n:K)∧
 PoissonExpectation sup (n:K) (diffSecond P F n)≤d*D+b*(n:K)+2*power (4*(5:K)⁻¹) (n/2):=by
 have hBound:∀j,bounded 1 (diffSecond P F n j):=by
   intro j
   have hHi:=diffSecond_le_one P F hvalid hF n j
   have hV:=domain_sub P.toDomain _ _ (hvalid n) (hvalid j)
   have hLo:=R141L2.second_nonnegative P (fun ω=>F n ω-F j ω) hV
   change 0≤diffSecond P F n j at hLo
   unfold bounded;grind
 apply count_mixture_transfer sup n d b hd hb _ hBound
 intro j
 by_cases h:2*j<n
 · rw[if_pos h]
   have h1:=OrderedRing.mul_nonneg (nat_nonnegative (K:=K) (distance n j)) hd
   have h2:=OrderedRing.mul_nonneg (sq_nonneg ((distance n j:Nat):K)) hb
   unfold sq at h2
   have hB:diffSecond P F n j≤1:=(hBound j).2
   grind
 · rw[if_neg h]
   have hh:=hGrowth j h
   grind
theorem actual_growth_joint_fixed_size_transfer {Ω:Type}(sup:SupExists (K:=K))(P:Expectation Ω K)
 (F:Nat→Ω→K)(hF:∀i ω,0≤F i ω∧F i ω≤1)(hvalid:∀i,P.valid (F i))
 (hTestValid:∀h,LipschitzOne h→∀i mu s,P.valid (fun ω=>h (s⁻¹*(F i ω-mu))))
 (n:Nat)(d b M δ sf sg v c C B:K)(hd:0≤d)(hb:0≤b)(hM:0≤M)(hM2:(n:K)≤M*M)
 (hGrowth:∀j,¬2*j<n→diffSecond P F n j≤((distance n j:Nat):K)*d+(((distance n j:Nat):K)*((distance n j:Nat):K))*b)
 (hδ:0≤δ)(hδsq:d*M+b*(n:K)+2*power (4*(5:K)⁻¹) (n/2)≤δ*δ)
 (hsf:0≤sf)(hsg:0<sg)(hsmall:2*δ≤sg)
 (hfvar:sdSq (localJointCountExpectation sup P (n:K) (nat_nonnegative n)) (fixedSample F n)=sf*sf)
 (hgvar:sdSq (localJointCountExpectation sup P (n:K) (nat_nonnegative n)) (randomSample F)=sg*sg)
 (hc:0≤c)(hv:0≤v)(hvarl:c*v≤sg*sg)(hvaru:sg*sg≤C*v)(G:(K→K)→K)
 (hPoisson:∀h,LipschitzOne h→
    (localJointCountExpectation sup P (n:K) (nat_nonnegative n)).E (fun ω=>h (standardized (localJointCountExpectation sup P (n:K) (nat_nonnegative n)) (randomSample F) sg ω))-G h≤B∧
    G h-(localJointCountExpectation sup P (n:K) (nat_nonnegative n)).E (fun ω=>h (standardized (localJointCountExpectation sup P (n:K) (nat_nonnegative n)) (randomSample F) sg ω))≤B):
 (c*v≤4*(sf*sf)∧sf*sf≤4*C*v)∧
 ∀h,LipschitzOne h→
    (localJointCountExpectation sup P (n:K) (nat_nonnegative n)).E (fun ω=>h (standardized (localJointCountExpectation sup P (n:K) (nat_nonnegative n)) (fixedSample F n) sf ω))-G h≤B+2*δ*sg⁻¹∧
    G h-(localJointCountExpectation sup P (n:K) (nat_nonnegative n)).E (fun ω=>h (standardized (localJointCountExpectation sup P (n:K) (nat_nonnegative n)) (fixedSample F n) sf ω))≤B+2*δ*sg⁻¹:=by
 let PJ:=localJointCountExpectation sup P (n:K) (nat_nonnegative n)
 let f:=fixedSample F n
 let g:=randomSample F
 obtain ⟨D,hD,hD2,hDpoisson⟩:=count_growth_depoissonization sup P F hvalid hF n d b hd hb hGrowth
 have hDM:D≤M:=nonneg_root_le _ _ hD hM (by grind)
 have hProd:second PJ (fun ω=>fixedSample F n ω-randomSample F ω)=PoissonExpectation sup (n:K) (diffSecond P F n):=rfl
 have hdiff:second PJ (fun ω=>f ω-g ω)≤δ*δ:=by
   change second (localJointCountExpectation sup P (n:K) (nat_nonnegative n)) (fun ω=>fixedSample F n ω-randomSample F ω)≤δ*δ
   rw[hProd]
   have hh:=OrderedRing.mul_le_mul_of_nonneg_left hDM hd
   grind
 have hf:PJ.valid f:=by
   refine ⟨⟨1,by grind,?_⟩,fun _=>hvalid n⟩;intro ω;have h:=hF n ω.2;unfold f fixedSample bounded;grind
 have hg:PJ.valid g:=by
   refine ⟨⟨1,by grind,?_⟩,hvalid⟩;intro ω;have h:=hF ω.1 ω.2;unfold g randomSample bounded;grind
 have hsf':0<sf:=by
   have hsd:=sd_difference PJ f g hf hg δ sf sg hδ hsf (by grind) hfvar hgvar hdiff
   grind
 have hgood:∀h,LipschitzOne h→PJ.valid (fun ω=>h (standardized PJ f sf ω))∧PJ.valid (fun ω=>h (standardized PJ g sg ω)):=by
   intro h hLip
   have hfstd:PJ.valid (standardized PJ f sf):=PJ.scale sf⁻¹ _ (center_valid PJ f hf)
   have hgstd:PJ.valid (standardized PJ g sg):=PJ.scale sg⁻¹ _ (center_valid PJ g hg)
   refine ⟨⟨lip_uniform_bounded _ hfstd.1 h hLip,?_⟩,⟨lip_uniform_bounded _ hgstd.1 h hLip,?_⟩⟩
   · intro j
     exact hTestValid h hLip n (PJ.E f) sf
   · intro j
     exact hTestValid h hLip j (PJ.E g) sg
 exact ⟨variance_matching_transfer PJ f g hf hg δ sf sg v c C hδ hsf (by grind) hfvar hgvar hdiff hsmall hc hv hvarl hvaru,
   gaussian_test_transfer PJ f g hf hg δ sf sg B hδ hsf' hsg hfvar hgvar hdiff G hgood hPoisson⟩
end R141GrowthCountTransfer
#print axioms R141GrowthCountTransfer.actual_growth_joint_fixed_size_transfer


