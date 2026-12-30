import R141ActualHullLocalization
namespace R141FixedMarkedEvents
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141ReachableMarkBounds R141PoissonMarked R141PoissonCovariance R141MarkedEmptiness R141ScaleExponential R141ScaleLocalization R141CapSupport R141RealExponential R141MarkedLocalizationFourth R141Stein R141ActualHullLocalization
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem iterStep_const_fixed {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(hp:sumV p=1)(n:Nat)(c:K):
 iterStep (markStep p ins) n (fun _=>c)=(fun _=>c):=by
 induction n with
 |zero=>rfl
 |succ n ih=>simp only[iterStep,ih];exact markStep_const p ins hp c
noncomputable def fixedExpectation {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:sumV p=1)(hp0:∀i,0≤p i)(n:Nat):Expectation S K where
 toDomain:=boundedDomain S
 E:=fun f=>iterStep (markStep p ins) n f s
 linear_add:=by intro f g hf hg;rw[iterStep_add]
 linear_scale:=by intro c f hf;rw[iterStep_scale]
 monotone:=by intro f g hf hg h;exact iterStep_mono p ins hp0 n f g h s
 norm:=by rw[iterStep_const_fixed p ins hp n 1]
theorem fixed_nohit_exp (sup:SupExists (K:=K)){X:Type}{m:Nat}(p:Fin m→K)(r:Fin m→X)
 (hp:sumV p=1)(hp0:∀i,0≤p i)(n:Nat)(E:X→Prop)(rate:K)(hr:rate≤(n:K)*hitMass p r E):
 iterStep (markStep p (fun S i=>stateInsert S (r i))) n (indicator (NoHit E)) (fun _=>False)≤expReal sup (-rate):=by
 rw[nohit_fixed_count p r E hp n]
 have he0:indicator (K:=K) (NoHit E) (fun _=>False)=1:=ind_eq_one _ _ (fun _ h=>False.elim h)
 change power (1-hitMass p r E) n*indicator (NoHit E) (fun _=>False)≤_
 rw[he0]
 have he1:power (1-hitMass p r E) n*1=power (1-hitMass p r E) n:=by grind
 rw[he1]
 obtain ⟨h0,h1⟩:=hit_mass_range p r E hp hp0
 have h:=fixed_empty_le_poisson_rate sup (hitMass p r E) h0 h1 n
 have hn:0≤(n:K)*hitMass p r E:=OrderedRing.mul_nonneg (nat_nonnegative _) h0
 have he:expReal sup ((n:K)*hitMass p r E)=SeriesValue sup ((n:K)*hitMass p r E) (fun _=>1):=by unfold expReal;rw[if_pos hn]
 rw[←he,←exp_neg] at h
 have hRate:-(n:K)*hitMass p r E≤ -rate:=by grind
 have he':-((n:K)*hitMass p r E)=-(n:K)*hitMass p r E:=by grind
 rw[he'] at h
 exact Std.le_trans h (exp_monotone sup _ _ hRate)
theorem fixed_event_union {S:Type}{m q:Nat}(p:Fin m→K)(hp:sumV p=1)(hp0:∀i,0≤p i)
 (ins:S→Fin m→S)(s:S)(n:Nat)(E:Fin q→S→Prop):
 iterStep (markStep p ins) n (indicator (fun z=>∃i,E i z)) s≤sumV (fun i=>iterStep (markStep p ins) n (indicator (E i)) s):=by
 let P:=fixedExpectation p ins s hp hp0 n
 have hF:∀i,P.valid (indicator (E i)):=fun i=>indicator_ub _
 have hSum:=finite_sum_valid P.toDomain (fun i=>indicator (E i)) hF
 have hPt:∀z,indicator (K:=K) (fun z=>∃i,E i z) z≤sumV (fun i=>indicator (E i) z):=by
   intro z
   classical
   by_cases h:∃i,E i z
   · obtain ⟨i,hi⟩:=h
     rw[ind_eq_one _ _ ⟨i,hi⟩]
     have h:=sum_ge_term (fun j=>indicator (K:=K) (E j) z) (fun _=>ind_pos _ _) i
     rw[ind_eq_one _ _ hi] at h
     exact h
   · rw[ind_eq_zero (fun z=>∃i,E i z) z h]
     exact nonneg_sum _ (fun _=>ind_pos _ _)
 have h:=P.monotone _ _ (indicator_ub _) hSum hPt
 rw[expectation_finite_sum P _ hF] at h
 exact h
theorem fixed_test_union_empty_bound (sup:SupExists (K:=K)){X:Type}{m q:Nat}(p:Fin m→K)(r:Fin m→X)
 (hp:sumV p=1)(hp0:∀i,0≤p i)(n:Nat)(T:Fin q→X→Prop)(rate:K)(hTest:∀i,rate≤(n:K)*hitMass p r (T i)):
 iterStep (markStep p (fun S i=>stateInsert S (r i))) n (indicator (fun S=>∃i,NoHit (T i) S)) (fun _=>False)≤(q:K)*expReal sup (-rate):=by
 have hU:=fixed_event_union p hp hp0 (fun S i=>stateInsert S (r i)) (fun _=>False) n (fun i S=>NoHit (T i) S)
 have hS:=R141Packing.sum_le (fun i=>iterStep (markStep p (fun S j=>stateInsert S (r j))) n (indicator (NoHit (T i))) (fun _=>False)) (fun _=>expReal sup (-rate)) (fun i=>fixed_nohit_exp sup p r hp hp0 n (T i) rate (hTest i))
 rw[sum_const] at hS
 exact Std.le_trans hU hS
theorem actual_fixed_scale_empty_weights (sup:SupExists (K:=K)){d m q J N:Nat}{M:AffineVolumeModel d K}{A:V (K:=K) d→Prop}{t:K}
 (net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)
 (p:Fin N→K)(marks:Fin N→V (K:=K) d)(hp:sumV p=1)(hp0:∀i,0≤p i)
 (n:Nat)(hq:0<q)(rate:Fin m→K)(topRate:K)(_ha:∀i,0≤rate i)(_hTop:0≤topRate)
 (hTest:∀i k,rate i≤(n:K)*hitMass p marks (net.test i k))
 (hTopRate:∀i,net.level i=J→topRate≤rate i):
 let ins:=fun z i=>stateInsert z (marks i)
 let w:=fun i=>if net.level i=0 then (1:K) else (q:K)*expReal sup (-rate i/4)
 let wTop:=((m+1:Nat):K)*(q:K)*expReal sup (-topRate/4)
 (∀i,0≤w i)∧0≤wTop∧
 (∀i,iterStep (markStep p ins) n (indicator (fun S=>activeCap net S i)) (fun _=>False)≤(w i*w i)*(w i*w i))∧
 iterStep (markStep p ins) n (indicator (topEvent net)) (fun _=>False)≤(wTop*wTop)*(wTop*wTop):=by
 dsimp
 classical
 let ins:=fun z i=>stateInsert z (marks i)
 let w:=fun i=>if net.level i=0 then (1:K) else (q:K)*expReal sup (-rate i/4)
 let wTop:=((m+1:Nat):K)*(q:K)*expReal sup (-topRate/4)
 have hqK:1≤(q:K):=by cases q with |zero=>omega |succ q=>have h:=nat_nonnegative (K:=K) q;grind
 have hmK:1≤((m+1:Nat):K):=by have h:=nat_nonnegative (K:=K) m;grind
 have hw:∀i,0≤w i:=by intro i;unfold w;split;grind;exact OrderedRing.mul_nonneg (by grind) (Std.le_of_lt (exp_positive sup _))
 have hmQ:1≤((m+1:Nat):K)*(q:K):=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hmK (show 0≤(q:K) by grind)
   grind
 refine ⟨hw,OrderedRing.mul_nonneg (by grind) (Std.le_of_lt (exp_positive sup _)),?_,?_⟩
 · intro i
   by_cases h:net.level i=0
   · have he:(fun S=>activeCap net S i)=(fun _:V (K:=K) d→Prop=>True):=by funext S;apply propext;unfold activeCap;grind
     rw[he,if_pos h]
     have hInd:indicator (K:=K) (fun _:V (K:=K) d→Prop=>True)=(fun _=>1):=by funext S;exact ind_eq_one _ _ True.intro
     rw[hInd,iterStep_const_fixed p ins hp n]
     grind
   · have he:(fun S=>activeCap net S i)=(fun S=>∃k:Fin q,NoHit (net.test i k) S):=by
       funext S;apply propext;constructor
       · intro hA;rcases hA with he|he
         · exact False.elim (h he)
         · exact he
       · intro hE;exact Or.inr hE
     rw[he,if_neg h]
     exact Std.le_trans (fixed_test_union_empty_bound sup p marks hp hp0 n (net.test i) (rate i) (hTest i)) (exp_quarter_weight sup (q:K) hqK (rate i))
 · let E:Fin m→(V (K:=K) d→Prop)→Prop:=fun i S=>net.level i=J∧∃k:Fin q,NoHit (net.test i k) S
   have he:topEvent net=(fun S=>∃i,E i S):=rfl
   rw[he]
   have hUnion:=fixed_event_union p hp hp0 ins (fun _=>False) n E
   have hR:∀i,iterStep (markStep p ins) n (indicator (E i)) (fun _=>False)≤(q:K)*expReal sup (-topRate):=by
     intro i
     by_cases h:net.level i=J
     · have he:E i=(fun S=>∃k:Fin q,NoHit (net.test i k) S):=by funext S;apply propext;unfold E;grind
       rw[he]
       exact fixed_test_union_empty_bound sup p marks hp hp0 n (net.test i) topRate (fun k=>Std.le_trans (hTopRate i h) (hTest i k))
     · have he:E i=(fun _=>False):=by funext S;apply propext;unfold E;grind
       rw[he]
       have hInd:indicator (K:=K) (fun _:V (K:=K) d→Prop=>False)=(fun _=>0):=by funext S;exact ind_eq_zero _ _ (fun h=>h)
       rw[hInd,iterStep_const_fixed p ins hp n]
       exact OrderedRing.mul_nonneg (by grind) (Std.le_of_lt (exp_positive sup _))
   have hS:=R141Packing.sum_le (fun i=>iterStep (markStep p ins) n (indicator (E i)) (fun _=>False)) (fun _=>(q:K)*expReal sup (-topRate)) hR
   rw[sum_const] at hS
   have hL0:0≤(q:K)*expReal sup (-topRate):=OrderedRing.mul_nonneg (by grind) (Std.le_of_lt (exp_positive sup _))
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show (m:K)≤((m+1:Nat):K) by grind) hL0
   have h2:=exp_quarter_weight sup (((m+1:Nat):K)*(q:K)) hmQ topRate
   have h3:((m+1:Nat):K)*((q:K)*expReal sup (-topRate))=((m+1:Nat):K)*(q:K)*expReal sup (-topRate):=by grind
   rw[h3] at h1
   exact Std.le_trans hUnion (Std.le_trans hS (Std.le_trans h1 h2))

end R141FixedMarkedEvents
#print axioms R141FixedMarkedEvents.actual_fixed_scale_empty_weights

