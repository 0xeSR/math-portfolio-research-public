import R141GrowthCountTransfer
import R141NestedSamples
import R141QuantizedMarkIntegral
import R141UniformRateAlgebra
import R141StandardizedHullLimit
namespace R141CylinderCountTransfer
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141QuantizedMarks R141NestedSamples R141AdmissibleCoupling R141Standardize R141Wasserstein R141TransferMain R141LocalCountTransfer R141GrowthCountTransfer R141PositiveRoots R141ActualHullNormal R141UniformRateAlgebra R141StandardizedHullLimit
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def prefixSequence {X:Type}(s:Nat→X)(n:Nat):Fin n→X:=fun i=>s i.val
theorem prefix_sequence_nested {X:Type}(s:Nat→X)(r k:Nat):
 prefixTuple r k (prefixSequence s (k+r))=prefixSequence s r:=by
 induction r generalizing s with
 |zero=>funext i;exact Fin.elim0 i
 |succ r ih=>
   change prepend (s 0) (prefixTuple r k (prefixSequence (fun i=>s (i+1)) (k+r)))=prefixSequence s (r+1)
   rw[ih]
   funext i;refine Fin.cases ?_ (fun j=>?_) i <;> rfl
def growthSquare {X:Type}(G:(n:Nat)→(Fin n→X)→K)(r k:Nat)(xs:Fin (k+r)→X):K:=
 (G (k+r) xs-G r (prefixTuple r k xs))*(G (k+r) xs-G r (prefixTuple r k xs))
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
structure HullCylinderLaw {X:Type}(P:Expectation X K)(Q:Expectation (Nat→X) K)(G:(n:Nat)→(Fin n→X)→K):Prop where
 mean_valid:∀n,Q.valid (fun s=>G n (prefixSequence s n))
 mean_equal:∀n,Q.E (fun s=>G n (prefixSequence s n))=tupleAverage P n (G n)
 square_equal:∀n,Q.E (fun s=>G n (prefixSequence s n)*G n (prefixSequence s n))=tupleAverage P n (fun xs=>G n xs*G n xs)
 growth_equal:∀r k,Q.E (fun s=>growthSquare G r k (prefixSequence s (k+r)))=tupleAverage P (k+r) (growthSquare G r k)
 test_valid:∀h,LipschitzOne h→∀n μ σ,Q.valid (fun s=>h (σ⁻¹*(G n (prefixSequence s n)-μ)))
 test_equal:∀h,LipschitzOne h→∀n μ σ,Q.E (fun s=>h (σ⁻¹*(G n (prefixSequence s n)-μ)))=tupleAverage P n (fun xs=>h (σ⁻¹*(G n xs-μ)))
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cylinder_growth_diff {X:Type}(P:Expectation X K)(Q:Expectation (Nat→X) K)(G:(n:Nat)→(Fin n→X)→K)(L:HullCylinderLaw P Q G)(n j:Nat):
 let F:=fun n s=>G n (prefixSequence s n)
 let r:=min n j
 let k:=distance n j
 diffSecond Q F n j=tupleAverage P (k+r) (growthSquare G r k):=by
 dsimp
 let F:=fun n s=>G n (prefixSequence s n)
 by_cases h:n≤j
 · have hmin:min n j=n:=Nat.min_eq_left h
   have hdist:distance n j=j-n:=by unfold distance;rw[if_pos h]
   rw[hmin,hdist]
   rw[←L.growth_equal n (j-n)]
   unfold diffSecond
   congr 1;funext s
   unfold growthSquare
   rw[prefix_sequence_nested]
   have he:j-n+n=j:=by omega
   have hseq:G (j-n+n) (prefixSequence s (j-n+n))=G j (prefixSequence s j):=by rw[he]
   rw[hseq]
   grind
 · have hj:j≤n:=by omega
   have hmin:min n j=j:=Nat.min_eq_right hj
   have hdist:distance n j=n-j:=by unfold distance;rw[if_neg h]
   rw[hmin,hdist]
   rw[←L.growth_equal j (n-j)]
   unfold diffSecond
   congr 1;funext s
   unfold growthSquare
   rw[prefix_sequence_nested]
   have he:n-j+j=n:=by omega
   have hseq:G (n-j+j) (prefixSequence s (n-j+j))=G n (prefixSequence s n):=by rw[he]
   rw[hseq]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cylinder_growth_global {X:Type}(P:Expectation X K)(Q:Expectation (Nat→X) K)(G:(n:Nat)→(Fin n→X)→K)(L:HullCylinderLaw P Q G)(n:Nat)(D B:K)
 (hGrowth:∀r k,n≤2*r→tupleAverage P (k+r) (growthSquare G r k)≤(k:K)*D+(k:K)*(k:K)*B):
 let F:=fun n s=>G n (prefixSequence s n)
 ∀j,¬2*j<n→diffSecond Q F n j≤((distance n j:Nat):K)*D+(((distance n j:Nat):K)*((distance n j:Nat):K))*B:=by
 dsimp
 intro j hj
 rw[cylinder_growth_diff P Q G L n j]
 have hmin:n≤2*min n j:=by omega
 exact hGrowth _ _ hmin
noncomputable def tupleMean {X:Type}(P:Expectation X K)(G:(n:Nat)→(Fin n→X)→K)(n:Nat):K:=tupleAverage P n (G n)
noncomputable def tupleVar {X:Type}(P:Expectation X K)(G:(n:Nat)→(Fin n→X)→K)(n:Nat):K:=
 tupleAverage P n (fun xs=>G n xs*G n xs)-tupleMean P G n*tupleMean P G n
noncomputable def poissonTupleMean {X:Type}(sup:SupExists (K:=K))(P:Expectation X K)(G:(n:Nat)→(Fin n→X)→K)(n:Nat):K:=
 PoissonExpectation sup (n:K) (tupleMean P G)
noncomputable def poissonTupleVar {X:Type}(sup:SupExists (K:=K))(P:Expectation X K)(G:(n:Nat)→(Fin n→X)→K)(n:Nat):K:=
 PoissonExpectation sup (n:K) (fun j=>tupleAverage P j (fun xs=>G j xs*G j xs))-poissonTupleMean sup P G n*poissonTupleMean sup P G n
theorem local_count_fixed_marginal {Ω:Type}(sup:SupExists (K:=K))(Q:Expectation Ω K)(n:Nat)(f:Ω→K):
 (localJointCountExpectation sup Q (n:K) (nat_nonnegative n)).E (fun z=>f z.2)=Q.E f:=by
 change PoissonExpectation sup (n:K) (fun _=>Q.E f)=Q.E f
 exact poisson_expectation_const sup (n:K) _ (nat_nonnegative n)
theorem cylinder_joint_laws {X:Type}(sup:SupExists (K:=K))(P:Expectation X K)(Q:Expectation (Nat→X) K)
 (G:(n:Nat)→(Fin n→X)→K)(L:HullCylinderLaw P Q G)(n:Nat)
 (hG:∀j xs,0≤G j xs∧G j xs≤1):
 let PJ:=localJointCountExpectation sup Q (n:K) (nat_nonnegative n)
 let F:=fun j s=>G j (prefixSequence s j)
 let f:=fixedSample F n
 let g:=randomSample F
 PJ.valid f∧PJ.valid g ∧ PJ.E f=tupleMean P G n ∧ PJ.E g=poissonTupleMean sup P G n ∧
 sdSq PJ f=tupleVar P G n ∧ sdSq PJ g=poissonTupleVar sup P G n :=by
 dsimp
 let PJ:=localJointCountExpectation sup Q (n:K) (nat_nonnegative n)
 let F:=fun j s=>G j (prefixSequence s j)
 let f:=fixedSample F n
 let g:=randomSample F
 have hf:PJ.valid f:=by
   refine ⟨⟨1,by grind,?_⟩,fun _=>L.mean_valid n⟩
   intro z
   have h:=hG n (prefixSequence z.2 n)
   unfold f fixedSample F bounded;grind
 have hg:PJ.valid g:=by
   refine ⟨⟨1,by grind,?_⟩,L.mean_valid⟩
   intro z
   have h:=hG z.1 (prefixSequence z.2 z.1)
   unfold g randomSample F bounded;grind
 have hfm:PJ.E f=tupleMean P G n:=by
   change PJ.E (fun z=>G n (prefixSequence z.2 n))=_
   unfold PJ
   rw[local_count_fixed_marginal sup Q n (fun s=>G n (prefixSequence s n))]
   exact L.mean_equal n
 have hgm:PJ.E g=poissonTupleMean sup P G n:=by
   change PoissonExpectation sup (n:K) (fun j=>Q.E (fun s=>G j (prefixSequence s j)))=_
   rw[funext L.mean_equal]
   rfl
 have hfs:second PJ f=tupleAverage P n (fun xs=>G n xs*G n xs):=by
   change PJ.E (fun z=>G n (prefixSequence z.2 n)*G n (prefixSequence z.2 n))=_
   unfold PJ
   rw[local_count_fixed_marginal sup Q n (fun s=>G n (prefixSequence s n)*G n (prefixSequence s n))]
   exact L.square_equal n
 have hgs:second PJ g=PoissonExpectation sup (n:K) (fun j=>tupleAverage P j (fun xs=>G j xs*G j xs)):=by
   change PoissonExpectation sup (n:K) (fun j=>Q.E (fun s=>G j (prefixSequence s j)*G j (prefixSequence s j)))=_
   rw[funext L.square_equal]
 have hfvar:sdSq PJ f=tupleVar P G n:=by
   rw[←R141PoissonCovariance.covariance_variance PJ f hf]
   change second PJ f-PJ.E f*PJ.E f=_
   rw[hfs,hfm]
   rfl
 have hgvar:sdSq PJ g=poissonTupleVar sup P G n:=by
   rw[←R141PoissonCovariance.covariance_variance PJ g hg]
   change second PJ g-PJ.E g*PJ.E g=_
   rw[hgs,hgm]
   rfl
 exact ⟨hf,hg,hfm,hgm,hfvar,hgvar⟩
theorem cylinder_joint_test_laws {X:Type}(sup:SupExists (K:=K))(P:Expectation X K)(Q:Expectation (Nat→X) K)
 (G:(n:Nat)→(Fin n→X)→K)(L:HullCylinderLaw P Q G)(n:Nat)(h:K→K)(hLip:LipschitzOne h)(μ σ:K):
 let PJ:=localJointCountExpectation sup Q (n:K) (nat_nonnegative n)
 let F:=fun j s=>G j (prefixSequence s j)
 let f:=fixedSample F n
 let g:=randomSample F
 PJ.E (fun z=>h (σ⁻¹*(f z-μ)))=tupleAverage P n (fun xs=>h (σ⁻¹*(G n xs-μ)))∧
 PJ.E (fun z=>h (σ⁻¹*(g z-μ)))=PoissonExpectation sup (n:K) (fun j=>tupleAverage P j (fun xs=>h (σ⁻¹*(G j xs-μ)))):=by
 dsimp
 constructor
 · change (localJointCountExpectation sup Q (n:K) (nat_nonnegative n)).E (fun z=>h (σ⁻¹*(G n (prefixSequence z.2 n)-μ)))=_
   rw[local_count_fixed_marginal sup Q n (fun s=>h (σ⁻¹*(G n (prefixSequence s n)-μ)))]
   exact L.test_equal h hLip n μ σ
 · change PoissonExpectation sup (n:K) (fun j=>Q.E (fun s=>h (σ⁻¹*(G j (prefixSequence s j)-μ))))=_
   rw[funext (fun j=>L.test_equal h hLip j μ σ)]
theorem actual_cylinder_fixed_normal_transfer {X:Type}(sup:SupExists (K:=K))(P:Expectation X K)(Q:Expectation (Nat→X) K)
 (G:(n:Nat)→(Fin n→X)→K)(L:HullCylinderLaw P Q G)(n:Nat)
 (hG:∀j xs,0≤G j xs∧G j xs≤1)
 (D B M δ v c C R:K)(hD:0≤D)(hB:0≤B)(hM:0≤M)(hM2:(n:K)≤M*M)
 (hGrowth:∀r k,n≤2*r→tupleAverage P (k+r) (growthSquare G r k)≤(k:K)*D+(k:K)*(k:K)*B)
 (hδ:0≤δ)(hδsq:D*M+B*(n:K)+2*power (4*(5:K)⁻¹) (n/2)≤δ*δ)
 (hV:0<poissonTupleVar sup P G n)
 (hsmall:2*δ≤posRoot sup 2 (poissonTupleVar sup P G n))
 (hc:0≤c)(hv:0≤v)(hvarl:c*v≤poissonTupleVar sup P G n)(hvaru:poissonTupleVar sup P G n≤C*v)
 (Gauss:(K→K)→K)
 (hPoisson:∀h,LipschitzOne h→Bound R
   (PoissonExpectation sup (n:K) (fun j=>tupleAverage P j (fun xs=>h ((posRoot sup 2 (poissonTupleVar sup P G n))⁻¹*(G j xs-poissonTupleMean sup P G n))))-Gauss h)):
 let sf:=posRoot sup 2 (tupleVar P G n)
 let sg:=posRoot sup 2 (poissonTupleVar sup P G n)
 (c*v≤4*tupleVar P G n∧tupleVar P G n≤4*C*v)∧
 ∀h,LipschitzOne h→Bound (R+2*δ*sg⁻¹) (tupleAverage P n (fun xs=>h (sf⁻¹*(G n xs-tupleMean P G n)))-Gauss h):=by
 dsimp
 let PJ:=localJointCountExpectation sup Q (n:K) (nat_nonnegative n)
 let F:=fun j s=>G j (prefixSequence s j)
 let f:=fixedSample F n
 let g:=randomSample F
 let sf:=posRoot sup 2 (tupleVar P G n)
 let sg:=posRoot sup 2 (poissonTupleVar sup P G n)
 obtain ⟨hf,hg,hfm,hgm,hfv,hgv⟩:=cylinder_joint_laws sup P Q G L n hG
 have hfV:0≤tupleVar P G n:=by
   have h:=second_nonnegative PJ (centered PJ f) (center_valid PJ f hf)
   change 0≤sdSq PJ f at h
   rwa[hfv] at h
 obtain ⟨hsf,hSF⟩:=root_two_square sup _ hfV
 obtain ⟨hsg,hSG⟩:=positive_root_square_eq sup _ hV
 have hPo':∀h,LipschitzOne h→PJ.E (fun z=>h (standardized PJ g sg z))-Gauss h≤R∧Gauss h-PJ.E (fun z=>h (standardized PJ g sg z))≤R:=by
   intro h hLip
   have hT: PJ.E (fun z=>h (standardized PJ g sg z))=PoissonExpectation sup (n:K) (fun j=>tupleAverage P j (fun xs=>h (sg⁻¹*(G j xs-poissonTupleMean sup P G n)))):=by
     unfold standardized centered
     rw[hgm]
     exact (cylinder_joint_test_laws sup P Q G L n h hLip (poissonTupleMean sup P G n) sg).2
   rw[hT]
   have h:=hPoisson h hLip
   unfold Bound at h
   grind
 have hTrans:=actual_growth_joint_fixed_size_transfer sup Q F (fun j s=>hG j _) L.mean_valid L.test_valid n D B M δ sf sg v c C R hD hB hM hM2
    (cylinder_growth_global P Q G L n D B hGrowth) hδ hδsq hsf hsg hsmall (by rw[hfv];exact hSF.symm) (by rw[hgv];exact hSG.symm)
    hc hv (by rw[hSG];exact hvarl) (by rw[hSG];exact hvaru) Gauss hPo'
 rw[hSF] at hTrans
 refine ⟨hTrans.1,?_⟩
 intro h hLip
 have hT:PJ.E (fun z=>h (standardized PJ f sf z))=tupleAverage P n (fun xs=>h (sf⁻¹*(G n xs-tupleMean P G n))):=by
   unfold standardized centered
   rw[hfm]
   exact (cylinder_joint_test_laws sup P Q G L n h hLip (tupleMean P G n) sf).1
 have H:=hTrans.2 h hLip
 change PJ.E (fun z=>h (standardized PJ f sf z))-Gauss h≤R+2*δ*sg⁻¹∧Gauss h-PJ.E (fun z=>h (standardized PJ f sf z))≤R+2*δ*sg⁻¹ at H
 rw[hT] at H
 unfold Bound
 grind
end R141CylinderCountTransfer
#print axioms R141CylinderCountTransfer.cylinder_growth_global

#print axioms R141CylinderCountTransfer.actual_cylinder_fixed_normal_transfer

