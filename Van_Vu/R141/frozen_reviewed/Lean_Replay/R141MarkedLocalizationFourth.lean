
import R141ScaleExponential
import R141LocalizationMoments
namespace R141MarkedLocalizationFourth
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141RealExponential R141ScaleExponential R141MarkedEmptiness R141PoissonMarked R141Admissible R141L2 R141Polar R141Packing R141HullContinuity R141QuantizedMarks R141CapSignatureQuantization R141LocalizationMoments R141Stein
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem exp_quarter_weight (sup:SupExists (K:=K))(q:K)(hq:1≤q)(a:K):
 q*expReal sup (-a)≤((q*expReal sup (-a/4))*(q*expReal sup (-a/4)))*((q*expReal sup (-a/4))*(q*expReal sup (-a/4))):=by
 let b:=expReal sup (-a/4)
 have hb:0<b:=exp_positive sup _
 have h4:expReal sup (-a)=b*b*(b*b):=by
   have hc:(-a/4)+(-a/4)=-a/2:=by grind
   have hd:(-a/2)+(-a/2)=-a:=by grind
   have h1:=exp_add sup (-a/4) (-a/4)
   rw[hc] at h1
   have h2:=exp_add sup (-a/2) (-a/2)
   rw[hd,h1] at h2
   exact h2
 have hq2:q≤q*q:=by have h:=OrderedRing.mul_le_mul_of_nonneg_right hq (show 0≤q by grind);grind
 have hq3:1≤q*q:=by grind
 have hq4:q*q≤q*q*(q*q):=by have h:=OrderedRing.mul_le_mul_of_nonneg_right hq3 (show 0≤q*q by exact sq_nonneg q);grind
 have hq5:q≤q*q*(q*q):=Std.le_trans hq2 hq4
 have hb4:0≤b*b*(b*b):=sq_nonneg (b*b)
 have h:=OrderedRing.mul_le_mul_of_nonneg_right hq5 hb4
 rw[h4]
 change q*(b*b*(b*b))≤(q*b*(q*b))*(q*b*(q*b))
 grind
theorem actual_marked_localization_fourth {X:Type}{m n q:Nat}
 (sup:SupExists (K:=K))(p:Fin m→K)(r:Fin m→X)(hp:sumV p=1)(hp0:∀i,0≤p i)(L:K)(hL:0≤L)
 (hq:0<q)(E:Fin n→Fin q→X→Prop)(a c:Fin n→K)(ha:∀i,0≤a i)(hc:∀i,0≤c i)
 (hRate:∀i j,a i≤hitMass p r (E i j)*L)
 (f:(X→Prop)→K)
 (hf:UniformlyBounded f)
 (hBound:∀z,f z*f z≤sumV (fun i=>c i*indicator (fun z=>∃j,NoHit (E i j) z) z)*sumV (fun i=>c i*indicator (fun z=>∃j,NoHit (E i j) z) z)):
 let P:=markedExpectation sup p (fun z i=>stateInsert z (r i)) (fun _=>False) hp hp0 L hL
 let w:=fun i=>c i*((q:K)*expReal sup (-a i/4))
 fourth P f≤(sumV w*sumV w)*(sumV w*sumV w):=by
 dsimp
 let P:=markedExpectation sup p (fun z i=>stateInsert z (r i)) (fun _=>False) hp hp0 L hL
 let S:Fin n→(X→Prop)→Prop:=fun i z=>∃j,NoHit (E i j) z
 let Q:Fin n→K:=fun i=>(q:K)*expReal sup (-a i/4)
 have hqK:1≤(q:K):=by cases q with |zero=>omega |succ q=>have h:=nat_nonnegative (K:=K) q;grind
 have hQ:∀i,0≤Q i:=fun i=>OrderedRing.mul_nonneg (by grind) (Std.le_of_lt (exp_positive sup _))
 have hProb:∀i,P.E (indicator (S i))≤(Q i*Q i)*(Q i*Q i):=by
   intro i
   have h:=marked_test_union_empty_bound sup p r hp hp0 L hL (E i) (a i) (ha i) (hRate i)
   exact Std.le_trans h (exp_quarter_weight sup (q:K) hqK (a i))
 exact empty_event_envelope_fourth P S (fun i=>indicator_ub _) c Q hc hQ hProb f hf hBound
end R141MarkedLocalizationFourth
#print axioms R141MarkedLocalizationFourth.exp_quarter_weight
#print axioms R141MarkedLocalizationFourth.actual_marked_localization_fourth

