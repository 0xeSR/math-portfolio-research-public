import R141ExactSignatureBudgets
import R141PoissonCountMomentsTail
namespace R141MarkedEmptiness
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked R141QuantizedMarks R141HullContinuity R141CapSignatureQuantization SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem power_nonneg (a:K)(ha:0≤a)(n:Nat):0≤power a n:=by
 induction n with
 |zero=>unfold power;grind
 |succ n ih=>simp only[power];exact OrderedRing.mul_nonneg ha ih
theorem poisson_pgf (sup:SupExists (K:=K))(lam q:K)(hlam:0≤lam)(hq:0≤q)(hq1:q≤1):
 PoissonExpectation sup lam (fun k=>power q k)=
    SeriesValue sup (q*lam) (fun _=>1)/SeriesValue sup lam (fun _=>1):=by
 have hφ:∀k,bounded 1 (power q k):=by
   intro k
   have hu:=power_monotone q 1 hq hq1 k
   rw[power_one] at hu
   have h0:=power_nonneg q hq k
   unfold bounded;grind
 have h1:=series_value_conv sup lam 1 hlam (by grind) _ hφ
 have h2:=series_value_conv sup (q*lam) 1 (OrderedRing.mul_nonneg hq hlam) (by grind) (fun _=>1) (fun _=>by unfold bounded;grind)
 have he:poissonPoly lam (fun k=>power q k)=poissonPoly (q*lam) (fun _=>1):=by
   funext n;unfold poissonPoly
   congr 1;funext k
   have hh:=power_weight_thin q lam k;grind
 rw[he] at h1
 have hh:=conv_unique _ _ _ h1 h2
 unfold PoissonExpectation;rw[hh]
theorem poisson_pgf_no_hit (sup:SupExists (K:=K))(lam p:K)(hlam:0≤lam)(hp:0≤p)(hp1:p≤1):
 PoissonExpectation sup lam (fun k=>power (1-p) k)=(SeriesValue sup (p*lam) (fun _=>1))⁻¹:=by
 rw[poisson_pgf sup lam (1-p) hlam (by grind) (by grind)]
 let A:=SeriesValue sup ((1-p)*lam) (fun _=>1)
 let B:=SeriesValue sup (p*lam) (fun _=>1)
 have hA:1≤A:=partition_ge_one sup _ (OrderedRing.mul_nonneg (by grind) hlam)
 have hB:1≤B:=partition_ge_one sup _ (OrderedRing.mul_nonneg hp hlam)
 have hP:=poisson_partition_add sup ((1-p)*lam) (p*lam) (OrderedRing.mul_nonneg (by grind) hlam) (OrderedRing.mul_nonneg hp hlam)
 have he:(1-p)*lam+p*lam=lam:=by grind
 rw[he] at hP
 change SeriesValue sup lam (fun _=>1)=A*B at hP
 rw[hP]
 change A/(A*B)=B⁻¹
 have ha:=Field.mul_inv_cancel (show A≠0 by grind)
 have hb:=Field.mul_inv_cancel (show B≠0 by grind)
 have hc:=Field.mul_inv_cancel (show A*B≠0 by grind)
 grind
def NoHit {X:Type}(E:X→Prop)(S:X→Prop):Prop:=∀x,S x→¬E x
noncomputable def hitMass {X:Type}{m:Nat}(p:Fin m→K)(r:Fin m→X)(E:X→Prop):K:=
 R141Polar.sumV (fun i=>p i*indicator E (r i))
theorem hit_mass_range {X:Type}{m:Nat}(p:Fin m→K)(r:Fin m→X)(E:X→Prop)(hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i):
 0≤hitMass p r E∧hitMass p r E≤1:=by
 unfold hitMass
 have hlo:=R141Packing.sum_le (fun _:Fin m=>(0:K)) (fun i=>p i*indicator E (r i)) (fun i=>OrderedRing.mul_nonneg (hp0 i) (ind_pos _ _))
 have hhi:=R141Packing.sum_le (fun i=>p i*indicator E (r i)) p (fun i=>by
   have h:indicator (K:=K) E (r i)≤1:=by unfold indicator;split <;> grind
   have hh:=OrderedRing.mul_le_mul_of_nonneg_left h (hp0 i);grind)
 rw[R141Packing.sum_zero] at hlo;rw[hp] at hhi
 exact ⟨hlo,hhi⟩
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem nohit_step {X:Type}{m:Nat}(p:Fin m→K)(r:Fin m→X)(E:X→Prop)(hp:R141Polar.sumV p=1):
 markStep p (fun z i=>stateInsert z (r i)) (indicator (NoHit E))=
   (fun z=>(1-hitMass p r E)*indicator (NoHit E) z):=by
 classical
 funext S
 unfold markStep
 have h:∀i,NoHit E (stateInsert S (r i))↔NoHit E S∧¬E (r i):=by
   intro i
   constructor
   · intro h
     exact ⟨fun x hx=>h x (Or.inl hx),h (r i) (Or.inr rfl)⟩
   · rintro ⟨hS,hE⟩ x hx
     rcases hx with hx|he
     · exact hS x hx
     · subst x;exact hE
 have hPoint:(fun i=>p i*indicator (NoHit E) (stateInsert S (r i)))=
      (fun i=>indicator (NoHit E) S*(p i*(1-indicator E (r i)))):=by
   funext i
   by_cases hS:NoHit E S <;> by_cases hE:E (r i)
   · rw[ind_eq_zero _ _ (fun h'=>((h i).mp h').2 hE),ind_eq_one _ _ hS,ind_eq_one _ _ hE];grind
   · rw[ind_eq_one _ _ ((h i).mpr ⟨hS,hE⟩),ind_eq_one _ _ hS,ind_eq_zero _ _ hE];grind
   · rw[ind_eq_zero _ _ (fun h'=>hS ((h i).mp h').1),ind_eq_zero _ _ hS];grind
   · rw[ind_eq_zero _ _ (fun h'=>hS ((h i).mp h').1),ind_eq_zero _ _ hS];grind
 rw[hPoint,R141Polar.sumV_scale]
 have he:(fun i=>p i*(1-indicator E (r i)))=(fun i=>p i+(-1)*(p i*indicator E (r i))):=by funext i;grind
 rw[he,R141Polar.sumV_add,R141Polar.sumV_scale,hp]
 unfold hitMass;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem nohit_fixed_count {X:Type}{m:Nat}(p:Fin m→K)(r:Fin m→X)(E:X→Prop)(hp:R141Polar.sumV p=1)(n:Nat):
 iterStep (markStep p (fun z i=>stateInsert z (r i))) n (indicator (NoHit E))=
   (fun z=>power (1-hitMass p r E) n*indicator (NoHit E) z):=by
 induction n with
 |zero=>funext z;unfold iterStep power;grind
 |succ n ih=>
   simp only[iterStep]
   rw[ih,markStep_scale,nohit_step p r E hp]
   funext z
   change power (1-hitMass p r E) n*((1-hitMass p r E)*indicator (NoHit E) z)=(1-hitMass p r E)*power (1-hitMass p r E) n*indicator (NoHit E) z
   grind
theorem nohit_poisson {X:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(r:Fin m→X)(E:X→Prop)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(lam:K)(hlam:0≤lam):
 markedSingle sup p (fun z i=>stateInsert z (r i)) (fun _=>False) lam (indicator (NoHit E))=
   (SeriesValue sup (hitMass p r E*lam) (fun _=>1))⁻¹:=by
 unfold markedSingle
 have he:(fun n=>iterStep (markStep p (fun z i=>stateInsert z (r i))) n (indicator (NoHit E)) (fun _=>False))=
      (fun k=>power (1-hitMass p r E) k):=by
   funext n
   rw[nohit_fixed_count p r E hp n]
   change power (1-hitMass p r E) n*indicator (NoHit E) (fun _:X=>False)=power (1-hitMass p r E) n
   rw[ind_eq_one (NoHit E) (fun _:X=>False) (fun _ h=>False.elim h)]
   grind
 rw[he]
 exact poisson_pgf_no_hit sup lam _ hlam (hit_mass_range p r E hp hp0).1 (hit_mass_range p r E hp hp0).2
theorem signature_nohit_probability {X:Type}{m:Nat}(sup:SupExists (K:=K))(P:Expectation X K)(q:X→Fin m)(r:Fin m→X)
 (hQ:∀i,P.valid (fiberInd q i))(E:X→Prop)(hE:∀x,E (r (q x))↔E x)(lam:K)(hlam:0≤lam):
 markedSingle sup (pushWeight P q) (fun z i=>stateInsert z (r i)) (fun _=>False) lam (indicator (NoHit E))=
   (SeriesValue sup (P.E (indicator E)*lam) (fun _=>1))⁻¹:=by
 have hI:∀x,indicator (K:=K) E (r (q x))=indicator E x:=by
   intro x
   by_cases h:E x
   · rw[ind_eq_one _ _ ((hE x).mpr h),ind_eq_one _ _ h]
   · rw[ind_eq_zero _ _ (fun h'=>h ((hE x).mp h')),ind_eq_zero _ _ h]
 have he: P.E (indicator E)=hitMass (pushWeight P q) r E:=
   (invariant_pushforward P q r hQ (indicator E) hI).2
 rw[nohit_poisson sup _ r E (push_weights_sum P q hQ) (push_weight_nonneg P q hQ) lam hlam,←he]
end R141MarkedEmptiness
#print axioms R141MarkedEmptiness.nohit_fixed_count
#print axioms R141MarkedEmptiness.nohit_poisson
#print axioms R141MarkedEmptiness.signature_nohit_probability
namespace R141MarkedEmptiness
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked R141QuantizedMarks R141HullContinuity R141CapSignatureQuantization SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem partition_multiple (sup:SupExists (K:=K))(p:K)(hp:0≤p)(n:Nat):
 SeriesValue sup ((n:K)*p) (fun _=>1)=power (SeriesValue sup p (fun _=>1)) n:=by
 induction n with
 |zero=>
   have h:=partition_nat_power sup 0
   have he:((0:Nat):K)*p=((0:Nat):K):=by grind
   rw[he,h];rfl
 |succ n ih=>
   have he:((n+1:Nat):K)*p=(n:K)*p+p:=by grind
   rw[he,poisson_partition_add sup ((n:K)*p) p (OrderedRing.mul_nonneg (nat_nonnegative n) hp) hp,ih]
   simp only[power];grind
theorem inverse_power_eq (x:K)(hx:x≠0)(n:Nat):power x⁻¹ n=(power x n)⁻¹:=by
 have hc:=Field.mul_inv_cancel hx
 have h:=power_product x x⁻¹ n
 rw[hc,power_one] at h
 have hNZ:power x n≠0:=by
   intro h';rw[h'] at h;grind
 have hd:=Field.mul_inv_cancel hNZ
 grind
theorem partition_bernoulli (sup:SupExists (K:=K))(p:K)(hp:0≤p)(hp1:p≤1):
 1-p≤(SeriesValue sup p (fun _=>1))⁻¹:=by
 have hRec:∀n,poissonPoly p (fun _=>1) (n+1)≤1+p*poissonPoly p (fun _=>1) n:=by
   intro n
   unfold poissonPoly
   rw[series_shift]
   have h:=R141Packing.sum_le (fun i:Fin n=>weight p (i.val+1)*1) (fun i=>p*(weight p i.val*1)) (fun i=>by
     have h1:=weight_recur p i.val
     have hcast:1≤((i.val+1:Nat):K):=by have h:=nat_nonnegative (K:=K) i.val;grind
     have hW:=weight_nonneg p hp (i.val+1)
     have h2:=OrderedRing.mul_le_mul_of_nonneg_right hcast hW
     grind)
   rw[R141Polar.sumV_scale] at h
   change series (fun i=>weight p (i+1)*1) n≤p*series (fun i=>weight p i*1) n at h
   change (1:K)*1+series (fun i=>weight p (i+1)*1) n≤1+p*series (fun i=>weight p i*1) n
   grind
 have hFin:∀n,(1-p)*poissonPoly p (fun _=>1) n≤1:=by
   intro n;induction n with
   |zero=>change (1-p)*(0:K)≤1;grind
   |succ n ih=>
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left (hRec n) (show 0≤1-p by grind)
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left ih hp
     grind
 let Z:=SeriesValue sup p (fun _=>1)
 have hZ:1≤Z:=partition_ge_one sup p hp
 have hC:=conv_mul (fun _=>1-p) _ _ _ (conv_const _) (series_value_conv sup p 1 hp (by grind) (fun _=>1) (fun k=>by unfold bounded;grind))
 have h:=conv_le _ (fun _=>1) _ _ hC (conv_const _) hFin
 have hI:0≤Z⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hc:=Field.mul_inv_cancel (show Z≠0 by grind)
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right h hI
 have he:((1-p)*Z)*Z⁻¹=1-p:=by calc
   _=(1-p)*(Z*Z⁻¹):=by grind
   _=_:=by rw[hc];grind
 rw[he] at h1
 change 1-p≤Z⁻¹
 grind
theorem fixed_empty_le_poisson_rate (sup:SupExists (K:=K))(p:K)(hp:0≤p)(hp1:p≤1)(n:Nat):
 power (1-p) n≤(SeriesValue sup ((n:K)*p) (fun _=>1))⁻¹:=by
 have hZ:=partition_ge_one sup p hp
 have h:=power_monotone (1-p) (SeriesValue sup p (fun _=>1))⁻¹ (by grind) (partition_bernoulli sup p hp hp1) n
 rw[inverse_power_eq _ (by grind) n,←partition_multiple sup p hp n] at h
 exact h
theorem inverse_partition_geometric (sup:SupExists (K:=K))(rate:K)(m:Nat)(hm:(m:K)≤rate):
 (SeriesValue sup rate (fun _=>1))⁻¹≤power (2*(5:K)⁻¹) m:=by
 have hR:0≤rate:=by have h:=nat_nonnegative (K:=K) m;grind
 let Z:=SeriesValue sup rate (fun _=>1)
 let H:K:=5*(2:K)⁻¹
 have hH:0<H:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (by grind))
 have hMono:=partition_mono sup (m:K) rate (nat_nonnegative m) hm
 rw[partition_nat_power sup m] at hMono
 have hPow:=power_monotone H (SeriesValue sup 1 (fun _=>1)) (Std.le_of_lt hH) (partition_one_lower sup) m
 have hL:power H m≤Z:=by grind
 have hP:=power_positive H hH m
 have hZ:1≤Z:=partition_ge_one sup rate hR
 have hI:0≤Z⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hJ:0≤(power H m)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hP)
 have hC:=Field.mul_inv_cancel (show Z≠0 by grind)
 have hCp:=Field.mul_inv_cancel (show power H m≠0 by grind)
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hL hI
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right h1 hJ
 have he1:(power H m*Z⁻¹)*(power H m)⁻¹=Z⁻¹:=by calc
   _=(power H m*(power H m)⁻¹)*Z⁻¹:=by grind
   _=_:=by rw[hCp];grind
 have he2:Z*Z⁻¹*(power H m)⁻¹=(power H m)⁻¹:=by rw[hC];grind
 rw[he1,he2] at h2
 have hInv:H⁻¹=2*(5:K)⁻¹:=by
   have hc2:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have hc5:(5:K)*(5:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have hcH:=Field.mul_inv_cancel (show H≠0 by grind)
   unfold H at *
   grind
 rw[←inverse_power_eq H (by grind) m,hInv] at h2
 exact h2
end R141MarkedEmptiness
#print axioms R141MarkedEmptiness.fixed_empty_le_poisson_rate
#print axioms R141MarkedEmptiness.inverse_partition_geometric

