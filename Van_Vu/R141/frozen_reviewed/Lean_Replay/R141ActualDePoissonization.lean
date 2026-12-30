import R141PoissonCountMomentsTail
import R141TransferMain
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141Admissible R141AdmissibleCoupling
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem distance_cast_mag (n j:Nat):(R141AdmissibleCoupling.distance n j:K)=mag ((j:K)-(n:K)):=by
 unfold R141AdmissibleCoupling.distance mag
 by_cases h:n≤j
 · rw[if_pos h]
   have h1:=nat_le (K:=K) h
   rw[if_pos (by grind)]
   have he:n+(j-n)=j:=by omega
   have hC:=congrArg (fun k:Nat=>(k:K)) he
   rw[Semiring.natCast_add] at hC
   grind
 · rw[if_neg h]
   have h1:=nat_le (K:=K) (show j≤n by omega)
   have he:j+(n-j)=n:=by omega
   have hC:=congrArg (fun k:Nat=>(k:K)) he
   rw[Semiring.natCast_add] at hC
   split
   · next h' =>grind
   · grind
theorem count_mixture_transfer (sup:SupExists (K:=K))(n:Nat)(d b:K)(_hd:0≤d)(_hb:0≤b)
 (f:Nat→K)(hf:∀k,bounded 1 (f k))
 (hPoint:∀j,f j≤((R141AdmissibleCoupling.distance n j:Nat):K)*d+
    (((R141AdmissibleCoupling.distance n j:Nat):K)*((R141AdmissibleCoupling.distance n j:Nat):K))*b+(if 2*j<n then 1 else 0)):
 ∃D:K,0≤D∧D*D≤(n:K)∧
 PoissonExpectation sup (n:K) f≤d*D+b*(n:K)+2*power (4*(5:K)⁻¹) (n/2):=by
 let lam:K:=(n:K)
 have hlam:0≤lam:=nat_nonnegative n
 obtain ⟨D,hD,hD2,hDConv⟩:=poisson_count_absolute_deviation sup lam hlam
 refine ⟨D,hD,hD2,?_⟩
 let t:Nat→K:=fun j=>if 2*j<n then 1 else 0
 have ht:∀j,bounded 1 (t j):=by intro j;unfold t bounded;split <;> grind
 let E:=SeriesValue sup lam (fun _=>1)
 have hE:1≤E:=partition_ge_one sup lam hlam
 have hI:0≤E⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hF:=series_value_conv sup lam 1 hlam (by grind) f hf
 have hFC:=conv_mul _ (fun _=>E⁻¹) _ _ hF (conv_const _)
 have heF:(fun k=>poissonPoly lam f k*E⁻¹)=(fun k=>poissonPoly lam f k/E):=by funext k;grind
 rw[heF] at hFC
 have hT:=series_value_conv sup lam 1 hlam (by grind) t ht
 have hTC:=conv_mul _ (fun _=>E⁻¹) _ _ hT (conv_const _)
 have heT:(fun k=>poissonPoly lam t k*E⁻¹)=(fun k=>poissonPoly lam t k/E):=by funext k;grind
 rw[heT] at hTC
 have hVar:=poisson_count_variance sup lam hlam
 have hUpper:∀k,poissonPoly lam f k/E≤d*(countAbsPoly lam k/E)+b*(countCenteredPoly lam k/E)+poissonPoly lam t k/E:=by
   intro k
   have hSum:=R141Packing.sum_le (fun i:Fin k=>weight lam i.val*f i.val)
      (fun i=>weight lam i.val*(d*mag ((i.val:K)-lam)+b*(((i.val:K)-lam)*((i.val:K)-lam))+t i.val))
      (fun i=>by
        have h:=hPoint i.val
        rw[distance_cast_mag n i.val,mag_sq] at h
        have he:f i.val≤d*mag ((i.val:K)-lam)+b*(((i.val:K)-lam)*((i.val:K)-lam))+t i.val:=by unfold lam t;grind
        exact OrderedRing.mul_le_mul_of_nonneg_left he (weight_nonneg lam hlam i.val))
   have he:(fun i:Fin k=>weight lam i.val*(d*mag ((i.val:K)-lam)+b*(((i.val:K)-lam)*((i.val:K)-lam))+t i.val))=
      (fun i=>d*(weight lam i.val*mag ((i.val:K)-lam))+b*(weight lam i.val*(((i.val:K)-lam)*((i.val:K)-lam)))+weight lam i.val*t i.val):=by funext i;grind
   rw[he,R141Polar.sumV_add,R141Polar.sumV_add,R141Polar.sumV_scale,R141Polar.sumV_scale] at hSum
   change poissonPoly lam f k≤d*countAbsPoly lam k+b*countCenteredPoly lam k+poissonPoly lam t k at hSum
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hSum hI
   grind
 have hR:=conv_add _ _ _ _ (conv_add _ _ _ _ (conv_mul (fun _=>d) _ _ _ (conv_const _) hDConv)
   (conv_mul (fun _=>b) _ _ _ (conv_const _) hVar)) hTC
 have h:=conv_le _ _ _ _ hFC hR hUpper
 have hTail:=half_count_lower_tail sup n
 change PoissonExpectation sup lam t≤2*power (4*(5:K)⁻¹) (n/2) at hTail
 unfold PoissonExpectation at hTail ⊢
 grind
theorem actual_count_depoissonization {Ω:Type}(sup:SupExists (K:=K))(P:Expectation Ω K)
 (F:Nat→Ω→K)(hvalid:∀i,P.valid (F i))(hF:∀i ω,0≤F i ω∧F i ω≤1)
 (n:Nat)(d b:K)(hd:0≤d)(hb:0≤b)
 (hDiag:∀i,(n+1)/2≤i→P.E (fun ω=>increment F i ω*increment F i ω)≤d)
 (hCross:∀i l,(n+1)/2≤i→i<l→P.E (fun ω=>increment F i ω*increment F l ω)≤b):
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
 have h:=diffSecond_global P F hvalid hF ((n+1)/2) n j (by omega) d b hd hb hDiag hCross
 have he:tail (K:=K) ((n+1)/2) j=(if 2*j<n then 1 else 0):=by
   unfold tail
   by_cases hj:2*j<n
   · rw[if_pos hj,if_pos (by omega)]
   · rw[if_neg hj,if_neg (by omega)]
 rwa[he] at h
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.actual_count_depoissonization
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141Admissible R141AdmissibleCoupling R141L2 R141Standardize R141Wasserstein R141TransferMain
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem expected_bounded {Ω:Type}(P:Expectation Ω K)(hDom:∀f,UniformlyBounded f→P.valid f)(f:Ω→K)(M:K)(hM:0≤M)
 (hf:∀ω,bounded M (f ω)):bounded M (P.E f):=by
 have h:=hDom f ⟨M,hM,hf⟩
 have hlo:=P.monotone (fun _=> -M) f (P.const _) h (fun ω=>(hf ω).1)
 have hhi:=P.monotone f (fun _=>M) h (P.const _) (fun ω=>(hf ω).2)
 rw[E_const P] at hlo hhi
 exact ⟨hlo,hhi⟩
noncomputable def jointCountValue {Ω:Type}(sup:SupExists (K:=K))(P:Expectation Ω K)(lam:K)(F:Nat×Ω→K):K:=
 PoissonExpectation sup lam (fun j=>P.E (fun ω=>F (j,ω)))
noncomputable def jointCountExpectation {Ω:Type}(sup:SupExists (K:=K))(P:Expectation Ω K)
 (hDom:∀f,UniformlyBounded f→P.valid f)(lam:K)(hlam:0≤lam):Expectation (Nat×Ω) K where
 toDomain:=boundedDomain _
 E:=jointCountValue sup P lam
 linear_add:=by
   intro f g hf hg
   obtain ⟨M,hM,hf⟩:=hf;obtain ⟨N,hN,hg⟩:=hg
   have hF:∀j,bounded M (P.E (fun ω=>f (j,ω))):=fun j=>expected_bounded P hDom _ M hM (fun ω=>hf (j,ω))
   have hG:∀j,bounded N (P.E (fun ω=>g (j,ω))):=fun j=>expected_bounded P hDom _ N hN (fun ω=>hg (j,ω))
   unfold jointCountValue
   have he:(fun j=>P.E (fun ω=>f (j,ω)+g (j,ω)))=(fun j=>P.E (fun ω=>f (j,ω))+P.E (fun ω=>g (j,ω))):=by
     funext j
     exact P.linear_add _ _ (hDom _ ⟨M,hM,fun ω=>hf (j,ω)⟩) (hDom _ ⟨N,hN,fun ω=>hg (j,ω)⟩)
   rw[he,expectation_add_any sup lam M N hlam hM hN _ _ hF hG]
 linear_scale:=by
   intro c f hf
   obtain ⟨M,hM,hf⟩:=hf
   have hF:∀j,bounded M (P.E (fun ω=>f (j,ω))):=fun j=>expected_bounded P hDom _ M hM (fun ω=>hf (j,ω))
   unfold jointCountValue
   have he:(fun j=>P.E (fun ω=>c*f (j,ω)))=(fun j=>c*P.E (fun ω=>f (j,ω))):=by
     funext j;exact P.linear_scale _ _ (hDom _ ⟨M,hM,fun ω=>hf (j,ω)⟩)
   rw[he,poisson_expectation_scale sup lam M c hlam hM _ hF]
 monotone:=by
   intro f g hf hg hfg
   obtain ⟨M,hM,hf⟩:=hf;obtain ⟨N,hN,hg⟩:=hg
   unfold jointCountValue
   apply poisson_expectation_mono sup lam (M+N) hlam (by grind)
   · intro j;exact bound_relax _ _ _ (expected_bounded P hDom _ M hM (fun ω=>hf (j,ω))) (by grind)
   · intro j;exact bound_relax _ _ _ (expected_bounded P hDom _ N hN (fun ω=>hg (j,ω))) (by grind)
   · intro j
     exact P.monotone _ _ (hDom _ ⟨M,hM,fun ω=>hf (j,ω)⟩) (hDom _ ⟨N,hN,fun ω=>hg (j,ω)⟩) (fun ω=>hfg (j,ω))
 norm:=by
   unfold jointCountValue
   have he:(fun _:Nat=>P.E (fun _=>1))=(fun _=>1):=funext (fun _=>P.norm)
   rw[he];exact poisson_expectation_const sup lam 1 hlam
theorem joint_count_exact_squared {Ω:Type}(sup:SupExists (K:=K))(P:Expectation Ω K)
 (hDom:∀f,UniformlyBounded f→P.valid f)(F:Nat→Ω→K)(n:Nat):
 second (jointCountExpectation sup P hDom (n:K) (nat_nonnegative n))
    (fun ω=>fixedSample F n ω-randomSample F ω)=PoissonExpectation sup (n:K) (diffSecond P F n):=rfl
theorem lip_uniform_bounded {Ω:Type}(f:Ω→K)(hf:UniformlyBounded f)(h:K→K)(hLip:LipschitzOne h):
 UniformlyBounded (fun ω=>h (f ω)):=by
 obtain ⟨M,hM,hf⟩:=hf
 let B:=mag (h 0)+M
 refine ⟨B,by have h:=mag_nonneg (h 0);unfold B;grind,?_⟩
 intro ω
 have hm:=mag_le (f ω) M (hf ω)
 have hLip0:=hLip (f ω) 0
 have hL:(h (f ω)-h 0)*(h (f ω)-h 0)≤(f ω)*(f ω):=by grind
 have hSq:mag (h (f ω)-h 0)*mag (h (f ω)-h 0)≤mag (f ω)*mag (f ω):=by rw[mag_sq,mag_sq];exact hL
 have hs:=nonneg_root_le _ _ (mag_nonneg _) (mag_nonneg _) hSq
 have hBound:=bound_relax _ _ _ (mag_bound (h (f ω)-h 0)) (show mag (h (f ω)-h 0)≤M by grind)
 have hh:=bound_add _ _ _ _ hBound (mag_bound (h 0))
 unfold Bound bounded B at *;grind
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.jointCountExpectation
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141Admissible R141AdmissibleCoupling R141L2 R141Standardize R141Wasserstein R141TransferMain
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem joint_fixed_marginal {Ω:Type}(sup:SupExists (K:=K))(P:Expectation Ω K)
 (hDom:∀f,UniformlyBounded f→P.valid f)(n:Nat)(F:Nat→Ω→K):
 (jointCountExpectation sup P hDom (n:K) (nat_nonnegative n)).E (fixedSample F n)=P.E (F n):=by
 change PoissonExpectation sup (n:K) (fun _=>P.E (F n))=P.E (F n)
 exact poisson_expectation_const sup (n:K) _ (nat_nonnegative n)
theorem actual_joint_fixed_size_transfer {Ω:Type}(sup:SupExists (K:=K))(P:Expectation Ω K)
 (hDom:∀f,UniformlyBounded f→P.valid f)(F:Nat→Ω→K)(hF:∀i ω,0≤F i ω∧F i ω≤1)
 (n:Nat)(d b M δ sf sg v c C B:K)(hd:0≤d)(hb:0≤b)(hM:0≤M)(hM2:(n:K)≤M*M)
 (hDiag:∀i,(n+1)/2≤i→P.E (fun ω=>increment F i ω*increment F i ω)≤d)
 (hCross:∀i l,(n+1)/2≤i→i<l→P.E (fun ω=>increment F i ω*increment F l ω)≤b)
 (hδ:0≤δ)(hδsq:d*M+b*(n:K)+2*power (4*(5:K)⁻¹) (n/2)≤δ*δ)
 (hsf:0≤sf)(hsg:0<sg)(hsmall:2*δ≤sg)
 (hfvar:sdSq (jointCountExpectation sup P hDom (n:K) (nat_nonnegative n)) (fixedSample F n)=sf*sf)
 (hgvar:sdSq (jointCountExpectation sup P hDom (n:K) (nat_nonnegative n)) (randomSample F)=sg*sg)
 (hc:0≤c)(hv:0≤v)(hvarl:c*v≤sg*sg)(hvaru:sg*sg≤C*v)(G:(K→K)→K)
 (hPoisson:∀h,LipschitzOne h→
    (jointCountExpectation sup P hDom (n:K) (nat_nonnegative n)).E (fun ω=>h (standardized (jointCountExpectation sup P hDom (n:K) (nat_nonnegative n)) (randomSample F) sg ω))-G h≤B∧
    G h-(jointCountExpectation sup P hDom (n:K) (nat_nonnegative n)).E (fun ω=>h (standardized (jointCountExpectation sup P hDom (n:K) (nat_nonnegative n)) (randomSample F) sg ω))≤B):
 (c*v≤4*(sf*sf)∧sf*sf≤4*C*v)∧
 ∀h,LipschitzOne h→
    (jointCountExpectation sup P hDom (n:K) (nat_nonnegative n)).E (fun ω=>h (standardized (jointCountExpectation sup P hDom (n:K) (nat_nonnegative n)) (fixedSample F n) sf ω))-G h≤B+2*δ*sg⁻¹∧
    G h-(jointCountExpectation sup P hDom (n:K) (nat_nonnegative n)).E (fun ω=>h (standardized (jointCountExpectation sup P hDom (n:K) (nat_nonnegative n)) (fixedSample F n) sf ω))≤B+2*δ*sg⁻¹:=by
 let PJ:=jointCountExpectation sup P hDom (n:K) (nat_nonnegative n)
 let f:=fixedSample F n
 let g:=randomSample F
 have hvalid:∀i,P.valid (F i):=by
   intro i;apply hDom
   refine ⟨1,by grind,?_⟩
   intro ω;have h:=hF i ω;unfold bounded;grind
 obtain ⟨D,hD,hD2,hDpoisson⟩:=actual_count_depoissonization sup P F hvalid hF n d b hd hb hDiag hCross
 have hDM:D≤M:=nonneg_root_le _ _ hD hM (by grind)
 have hProd:=joint_count_exact_squared sup P hDom F n
 have hdiff:second PJ (fun ω=>f ω-g ω)≤δ*δ:=by
   change second (jointCountExpectation sup P hDom (n:K) (nat_nonnegative n)) (fun ω=>fixedSample F n ω-randomSample F ω)≤δ*δ
   rw[hProd]
   have hh:=OrderedRing.mul_le_mul_of_nonneg_left hDM hd
   grind
 have hf:PJ.valid f:=by
   refine ⟨1,by grind,?_⟩;intro ω;have h:=hF n ω.2;unfold f fixedSample bounded;grind
 have hg:PJ.valid g:=by
   refine ⟨1,by grind,?_⟩;intro ω;have h:=hF ω.1 ω.2;unfold g randomSample bounded;grind
 have hsf':0<sf:=by
   have hsd:=sd_difference PJ f g hf hg δ sf sg hδ hsf (by grind) hfvar hgvar hdiff
   grind
 have hgood:∀h,LipschitzOne h→PJ.valid (fun ω=>h (standardized PJ f sf ω))∧PJ.valid (fun ω=>h (standardized PJ g sg ω)):=by
   intro h hLip
   have hfstd:PJ.valid (standardized PJ f sf):=PJ.scale sf⁻¹ _ (center_valid PJ f hf)
   have hgstd:PJ.valid (standardized PJ g sg):=PJ.scale sg⁻¹ _ (center_valid PJ g hg)
   exact ⟨lip_uniform_bounded _ hfstd h hLip,lip_uniform_bounded _ hgstd h hLip⟩
 exact ⟨variance_matching_transfer PJ f g hf hg δ sf sg v c C hδ hsf (by grind) hfvar hgvar hdiff hsmall hc hv hvarl hvaru,
   gaussian_test_transfer PJ f g hf hg δ sf sg B hδ hsf' hsg hfvar hgvar hdiff G hgood hPoisson⟩
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.actual_joint_fixed_size_transfer
