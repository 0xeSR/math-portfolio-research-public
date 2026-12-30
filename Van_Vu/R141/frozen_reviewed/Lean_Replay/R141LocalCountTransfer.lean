
import R141ActualDePoissonization
namespace R141LocalCountTransfer
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked SmartMatrixLimit SmartCompactSequence SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141Admissible R141AdmissibleCoupling R141L2 R141Standardize R141Wasserstein R141TransferMain
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem expected_bounded_valid {Ω:Type}(P:Expectation Ω K)(f:Ω→K)(hf:P.valid f)(M:K)(_hM:0≤M)(h:∀x,bounded M (f x)):
 bounded M (P.E f):=by
 constructor
 · have h1:=P.monotone (fun _=> -M) f (P.const _) hf (fun x=>(h x).1)
   rwa[E_const P] at h1
 · have h1:=P.monotone f (fun _=>M) hf (P.const _) (fun x=>(h x).2)
   rwa[E_const P] at h1
def jointSectionDomain {Ω:Type}(P:Expectation Ω K):Domain (Nat×Ω) K where
 valid:=fun f=>UniformlyBounded f∧∀j,P.valid (fun ω=>f (j,ω))
 const:=fun c=>⟨ub_const c,fun _=>P.const c⟩
 add:=fun f g hf hg=>⟨ub_add f g hf.1 hg.1,fun j=>P.add _ _ (hf.2 j) (hg.2 j)⟩
 scale:=fun c f hf=>⟨ub_scale c f hf.1,fun j=>P.scale _ _ (hf.2 j)⟩
 mul:=fun f g hf hg=>⟨ub_mul f g hf.1 hg.1,fun j=>P.mul _ _ (hf.2 j) (hg.2 j)⟩
noncomputable def localJointCountExpectation {Ω:Type}(sup:SupExists (K:=K))(P:Expectation Ω K)
 (lam:K)(hlam:0≤lam):Expectation (Nat×Ω) K where
 toDomain:=jointSectionDomain P
 E:=jointCountValue sup P lam
 linear_add:=by
   intro f g hf hg
   obtain ⟨⟨M,hM,hfB⟩,hf⟩:=hf
   obtain ⟨⟨N,hN,hgB⟩,hg⟩:=hg
   have hF:∀j,bounded M (P.E (fun ω=>f (j,ω))):=fun j=>expected_bounded_valid P _ (hf j) M hM (fun ω=>hfB (j,ω))
   have hG:∀j,bounded N (P.E (fun ω=>g (j,ω))):=fun j=>expected_bounded_valid P _ (hg j) N hN (fun ω=>hgB (j,ω))
   unfold jointCountValue
   have he:(fun j=>P.E (fun ω=>f (j,ω)+g (j,ω)))=(fun j=>P.E (fun ω=>f (j,ω))+P.E (fun ω=>g (j,ω))):=by
     funext j;exact P.linear_add _ _ (hf j) (hg j)
   rw[he,expectation_add_any sup lam M N hlam hM hN _ _ hF hG]
 linear_scale:=by
   intro c f hf
   obtain ⟨⟨M,hM,hfB⟩,hf⟩:=hf
   have hF:∀j,bounded M (P.E (fun ω=>f (j,ω))):=fun j=>expected_bounded_valid P _ (hf j) M hM (fun ω=>hfB (j,ω))
   unfold jointCountValue
   have he:(fun j=>P.E (fun ω=>c*f (j,ω)))=(fun j=>c*P.E (fun ω=>f (j,ω))):=by
     funext j;exact P.linear_scale _ _ (hf j)
   rw[he,poisson_expectation_scale sup lam M c hlam hM _ hF]
 monotone:=by
   intro f g hf hg hfg
   obtain ⟨⟨M,hM,hfB⟩,hf⟩:=hf
   obtain ⟨⟨N,hN,hgB⟩,hg⟩:=hg
   unfold jointCountValue
   apply poisson_expectation_mono sup lam (M+N) hlam (by grind)
   · intro j;exact bound_relax _ _ _ (expected_bounded_valid P _ (hf j) M hM (fun ω=>hfB (j,ω))) (by grind)
   · intro j;exact bound_relax _ _ _ (expected_bounded_valid P _ (hg j) N hN (fun ω=>hgB (j,ω))) (by grind)
   · intro j;exact P.monotone _ _ (hf j) (hg j) (fun ω=>hfg (j,ω))
 norm:=by
   unfold jointCountValue
   have he:(fun _:Nat=>P.E (fun _=>1))=(fun _=>1):=funext (fun _=>P.norm)
   rw[he];exact poisson_expectation_const sup lam 1 hlam
end R141LocalCountTransfer
#print axioms R141LocalCountTransfer.localJointCountExpectation

namespace R141LocalCountTransfer
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked SmartMatrixLimit SmartCompactSequence SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141Admissible R141AdmissibleCoupling R141L2 R141Standardize R141Wasserstein R141TransferMain
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem actual_local_joint_fixed_size_transfer {Ω:Type}(sup:SupExists (K:=K))(P:Expectation Ω K)
 (F:Nat→Ω→K)(hF:∀i ω,0≤F i ω∧F i ω≤1)(hvalid:∀i,P.valid (F i))
 (hTestValid:∀h,LipschitzOne h→∀i mu s,P.valid (fun ω=>h (s⁻¹*(F i ω-mu))))
 (n:Nat)(d b M δ sf sg v c C B:K)(hd:0≤d)(hb:0≤b)(hM:0≤M)(hM2:(n:K)≤M*M)
 (hDiag:∀i,(n+1)/2≤i→P.E (fun ω=>increment F i ω*increment F i ω)≤d)
 (hCross:∀i l,(n+1)/2≤i→i<l→P.E (fun ω=>increment F i ω*increment F l ω)≤b)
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
 obtain ⟨D,hD,hD2,hDpoisson⟩:=actual_count_depoissonization sup P F hvalid hF n d b hd hb hDiag hCross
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
end R141LocalCountTransfer
#print axioms R141LocalCountTransfer.actual_local_joint_fixed_size_transfer

