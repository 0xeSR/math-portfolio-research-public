import R141MarkedEmptyEvents
namespace R141MarkedOccupancy
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked R141QuantizedMarks R141HullContinuity R141CapSignatureQuantization R141MarkedEmptiness SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem hitMass_disjoint_union {X:Type}{m:Nat}(p:Fin m→K)(r:Fin m→X)(F E:X→Prop)(h:∀x,F x→¬E x):
 hitMass p r (fun x=>F x∨E x)=hitMass p r F+hitMass p r E:=by
 unfold hitMass
 have he:(fun i=>p i*indicator (fun x=>F x∨E x) (r i))=(fun i=>p i*indicator F (r i)+p i*indicator E (r i)):=by
   funext i
   by_cases hF:F (r i) <;> by_cases hE:E (r i)
   · exact False.elim (h _ hF hE)
   · rw[ind_eq_one (fun x=>F x∨E x) (r i) (Or.inl hF),ind_eq_one _ _ hF,ind_eq_zero _ _ hE];grind
   · rw[ind_eq_one (fun x=>F x∨E x) (r i) (Or.inr hE),ind_eq_zero _ _ hF,ind_eq_one _ _ hE];grind
   · rw[ind_eq_zero (fun x=>F x∨E x) (r i) (fun h=>h.elim hF hE),ind_eq_zero _ _ hF,ind_eq_zero _ _ hE];grind
 rw[he,R141Polar.sumV_add]
noncomputable def emptyProbability {X:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(r:Fin m→X)(lam:K)(F:X→Prop):K:=
 (SeriesValue sup (hitMass p r F*lam) (fun _=>1))⁻¹
theorem empty_probability_disjoint {X:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(r:Fin m→X)(lam:K)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hlam:0≤lam)(F E:X→Prop)(hDis:∀x,F x→¬E x):
 emptyProbability sup p r lam (fun x=>F x∨E x)=emptyProbability sup p r lam F*emptyProbability sup p r lam E:=by
 unfold emptyProbability
 rw[hitMass_disjoint_union p r F E hDis]
 let a:=hitMass p r F*lam
 let b:=hitMass p r E*lam
 have ha:0≤a:=OrderedRing.mul_nonneg (hit_mass_range p r F hp hp0).1 hlam
 have hb:0≤b:=OrderedRing.mul_nonneg (hit_mass_range p r E hp hp0).1 hlam
 have hEq:(hitMass p r F+hitMass p r E)*lam=a+b:=by unfold a b;grind
 rw[hEq,poisson_partition_add sup a b ha hb]
 let A:=SeriesValue sup a (fun _=>1)
 let B:=SeriesValue sup b (fun _=>1)
 have hA:1≤A:=partition_ge_one sup a ha
 have hB:1≤B:=partition_ge_one sup b hb
 have hAc:=Field.mul_inv_cancel (show A≠0 by grind)
 have hBc:=Field.mul_inv_cancel (show B≠0 by grind)
 have hCc:=Field.mul_inv_cancel (show A*B≠0 by grind)
 change (A*B)⁻¹=A⁻¹*B⁻¹
 grind
def Occupancy {X:Type}{k:Nat}(F:X→Prop)(E:Fin k→X→Prop)(S:X→Prop):Prop:=
 NoHit F S∧∀i,¬NoHit (E i) S
def prodLast {n:Nat}(a:Fin n→K):K:=match n with
 |0=>1
 |k+1=>prodLast (fun i:Fin k=>a i.castSucc)*a (Fin.last k)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem occupancy_split {X:Type}{k:Nat}(F:X→Prop)(E:Fin (k+1)→X→Prop)(S:X→Prop):
 indicator (K:=K) (Occupancy F E) S=
 indicator (Occupancy F (fun i:Fin k=>E i.castSucc)) S-
 indicator (Occupancy (fun x=>F x∨E (Fin.last k) x) (fun i:Fin k=>E i.castSucc)) S:=by
 classical
 let A:=Occupancy F (fun i:Fin k=>E i.castSucc)
 let B:=Occupancy (fun x=>F x∨E (Fin.last k) x) (fun i:Fin k=>E i.castSucc)
 have hB:B S↔A S∧NoHit (E (Fin.last k)) S:=by
   constructor
   · intro h
     exact ⟨⟨fun x hx hf=>h.1 x hx (Or.inl hf),h.2⟩,fun x hx he=>h.1 x hx (Or.inr he)⟩
   · rintro ⟨h,hE⟩
     exact ⟨fun x hx he=>he.elim (h.1 x hx) (hE x hx),h.2⟩
 have hFull:Occupancy F E S↔A S∧¬NoHit (E (Fin.last k)) S:=by
   constructor
   · intro h
     exact ⟨⟨h.1,fun i=>h.2 i.castSucc⟩,h.2 (Fin.last k)⟩
   · rintro ⟨h,hE⟩
     refine ⟨h.1,?_⟩
     intro i
     exact Fin.lastCases (motive:=fun i=>¬NoHit (E i) S) hE h.2 i
 by_cases hA:A S <;> by_cases hE:NoHit (E (Fin.last k)) S
 · rw[ind_eq_zero _ _ (fun h=>((hFull.mp h).2 hE)),ind_eq_one _ _ hA,ind_eq_one _ _ (hB.mpr ⟨hA,hE⟩)];grind
 · rw[ind_eq_one _ _ (hFull.mpr ⟨hA,hE⟩),ind_eq_one _ _ hA,ind_eq_zero _ _ (fun h=>hE (hB.mp h).2)];grind
 · rw[ind_eq_zero _ _ (fun h=>hA (hFull.mp h).1),ind_eq_zero _ _ hA,ind_eq_zero _ _ (fun h=>hA (hB.mp h).1)];grind
 · rw[ind_eq_zero _ _ (fun h=>hA (hFull.mp h).1),ind_eq_zero _ _ hA,ind_eq_zero _ _ (fun h=>hA (hB.mp h).1)];grind
theorem occupancy_probability {X:Type}{m k:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(r:Fin m→X)(lam:K)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hlam:0≤lam)
 (F:X→Prop)(E:Fin k→X→Prop)(hFE:∀i x,F x→¬E i x)(hEE:∀i j,i≠j→∀x,E i x→¬E j x):
 markedSingle sup p (fun z i=>stateInsert z (r i)) (fun _=>False) lam (indicator (Occupancy F E))=
 emptyProbability sup p r lam F*prodLast (fun i=>1-emptyProbability sup p r lam (E i)):=by
 induction k generalizing F with
 |zero=>
   have he:Occupancy F E=NoHit F:=by
     funext S;apply propext;constructor
     · intro h;exact h.1
     · intro h;exact ⟨h,fun i=>Fin.elim0 i⟩
   rw[he,nohit_poisson sup p r F hp hp0 lam hlam]
   unfold emptyProbability prodLast;grind
 |succ k ih=>
   let Prev:=fun i:Fin k=>E i.castSucc
   let Last:=E (Fin.last k)
   let A:=Occupancy F Prev
   let B:=Occupancy (fun x=>F x∨Last x) Prev
   let P:=markedExpectation sup p (fun z i=>stateInsert z (r i)) (fun _=>False) hp hp0 lam hlam
   have hA:P.valid (indicator A):=⟨1,by grind,fun S=>by unfold indicator bounded;split <;> grind⟩
   have hB:P.valid (indicator B):=⟨1,by grind,fun S=>by unfold indicator bounded;split <;> grind⟩
   have he:indicator (K:=K) (Occupancy F E)=(fun S=>indicator A S-indicator B S):=funext (occupancy_split F E)
   have hE:=E_sub P (indicator A) (indicator B) hA hB
   rw[←he] at hE
   change markedSingle sup p (fun z i=>stateInsert z (r i)) (fun _=>False) lam (indicator (Occupancy F E))=
     markedSingle sup p (fun z i=>stateInsert z (r i)) (fun _=>False) lam (indicator A)-
     markedSingle sup p (fun z i=>stateInsert z (r i)) (fun _=>False) lam (indicator B) at hE
   have hPrev:∀i x,F x→¬Prev i x:=fun i=>hFE i.castSucc
   have hPrevDis:∀i j:Fin k,i≠j→∀x,Prev i x→¬Prev j x:=fun i j hn=>hEE i.castSucc j.castSucc (fun he=>hn (Fin.castSucc_inj.mp he))
   have hUnion:∀i x,(F x∨Last x)→¬Prev i x:=by
     intro i x h
     rcases h with h|h
     · exact hPrev i x h
     · exact hEE (Fin.last k) i.castSucc (by intro he;have hh:=congrArg Fin.val he;simp at hh;have hi:=i.isLt;omega) x h
   unfold A B at hE
   rw[ih F Prev hPrev hPrevDis,ih (fun x=>F x∨Last x) Prev hUnion hPrevDis] at hE
   rw[empty_probability_disjoint sup p r lam hp hp0 hlam F Last (hFE (Fin.last k))] at hE
   rw[hE]
   change emptyProbability sup p r lam F*prodLast (fun i=>1-emptyProbability sup p r lam (Prev i))-
      (emptyProbability sup p r lam F*emptyProbability sup p r lam Last)*prodLast (fun i=>1-emptyProbability sup p r lam (Prev i))=
      emptyProbability sup p r lam F*(prodLast (fun i=>1-emptyProbability sup p r lam (Prev i))*(1-emptyProbability sup p r lam Last))
   grind
end R141MarkedOccupancy
#print axioms R141MarkedOccupancy.occupancy_probability
namespace R141MarkedOccupancy
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PoissonMarked R141QuantizedMarks R141HullContinuity R141CapSignatureQuantization R141MarkedEmptiness SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem inverse_order (x y:K)(hx:0<x)(hxy:x≤y):y⁻¹≤x⁻¹:=by
 have hy:0<y:=by grind
 have hi:0≤y⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hy)
 have hj:0≤x⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hx)
 have hc:=Field.mul_inv_cancel (show x≠0 by grind)
 have hd:=Field.mul_inv_cancel (show y≠0 by grind)
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hxy hi
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right h1 hj
 have he1:(x*y⁻¹)*x⁻¹=y⁻¹:=by calc
   _=(x*x⁻¹)*y⁻¹:=by grind
   _=_:=by rw[hc];grind
 have he2:(y*y⁻¹)*x⁻¹=x⁻¹:=by rw[hd];grind
 rwa[he1,he2] at h2
theorem partition_ge_linear (sup:SupExists (K:=K))(x:K)(hx:0≤x):
 1+x≤SeriesValue sup x (fun _=>1):=by
 have h:=partition_partial_le sup x hx 2
 have he:poissonPoly x (fun _=>1) 2=1+x:=by
   unfold poissonPoly
   rw[series_succ,series_succ,weight_one]
   have h0:series (fun k=>weight x k*1) 0=0:=rfl
   rw[h0]
   simp only[weight];grind
 rwa[he] at h
theorem prodLast_nonneg {k:Nat}(a:Fin k→K)(h:∀i,0≤a i):0≤prodLast a:=by
 induction k with
 |zero=>unfold prodLast;grind
 |succ k ih=>simp only[prodLast];exact OrderedRing.mul_nonneg (ih _ (fun i=>h i.castSucc)) (h _)
theorem prodLast_mono {k:Nat}(a b:Fin k→K)(ha:∀i,0≤a i)(hab:∀i,a i≤b i):prodLast a≤prodLast b:=by
 induction k with
 |zero=>exact Std.le_refl _
 |succ k ih=>
   simp only[prodLast]
   have h:=ih (fun i=>a i.castSucc) (fun i=>b i.castSucc) (fun i=>ha i.castSucc) (fun i=>hab i.castSucc)
   have ha0:=prodLast_nonneg (fun i:Fin k=>a i.castSucc) (fun i=>ha i.castSucc)
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right h (ha (Fin.last k))
   have hb0:0≤prodLast (fun i:Fin k=>b i.castSucc):=by grind
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (hab (Fin.last k)) hb0
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem prodLast_constant {k:Nat}(a:K):prodLast (fun _:Fin k=>a)=power a k:=by
 induction k with
 |zero=>rfl
 |succ k ih=>simp only[prodLast,ih,power];grind
theorem occupancy_uniform_lower {X:Type}{m k:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(r:Fin m→X)(lam:K)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hlam:0≤lam)
 (F:X→Prop)(E:Fin k→X→Prop)(hFE:∀i x,F x→¬E i x)(hEE:∀i j,i≠j→∀x,E i x→¬E j x)
 (c C:K)(hc:0<c)(hC:0≤C)(hForbidden:hitMass p r F*lam≤C)(hRequired:∀i,c≤hitMass p r (E i)*lam):
 (SeriesValue sup C (fun _=>1))⁻¹*power (c/(1+c)) k≤
 markedSingle sup p (fun z i=>stateInsert z (r i)) (fun _=>False) lam (indicator (Occupancy F E)):=by
 rw[occupancy_probability sup p r lam hp hp0 hlam F E hFE hEE]
 let a:=fun i=>1-emptyProbability sup p r lam (E i)
 let u:=c/(1+c)
 have hu:0<u:=by
   have hI:0<(1+c)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   unfold u;have h:=OrderedRing.mul_pos hc hI;grind
 have hAi:∀i,u≤a i:=by
   intro i
   let rate:=hitMass p r (E i)*lam
   have hr:0≤rate:=by have h:=hRequired i;grind
   have hZ:=partition_ge_linear sup rate hr
   have hL:1+c≤SeriesValue sup rate (fun _=>1):=by have h:=hRequired i;unfold rate at *;grind
   have hh:=inverse_order (1+c) (SeriesValue sup rate (fun _=>1)) (by grind) hL
   have hcan:=Field.mul_inv_cancel (show 1+c≠0 by grind)
   have he:1-(1+c)⁻¹=u:=by unfold u;grind
   unfold a emptyProbability
   change u≤1-(SeriesValue sup rate (fun _=>1))⁻¹
   grind
 have hProd:=prodLast_mono (fun _:Fin k=>u) a (fun _=>Std.le_of_lt hu) hAi
 rw[prodLast_constant] at hProd
 have hFRate:0≤hitMass p r F*lam:=OrderedRing.mul_nonneg (hit_mass_range p r F hp hp0).1 hlam
 have hZ:=partition_ge_one sup (hitMass p r F*lam) hFRate
 have hMono:=partition_mono sup (hitMass p r F*lam) C hFRate hForbidden
 have hF:(SeriesValue sup C (fun _=>1))⁻¹≤emptyProbability sup p r lam F:=inverse_order _ _ (by grind) hMono
 have hF0:0≤(SeriesValue sup C (fun _=>1))⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by have h:=partition_ge_one sup C hC;grind)
 have hP0:0≤power u k:=power_nonneg u (Std.le_of_lt hu) k
 have hProd0:0≤prodLast a:=by grind
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hProd hF0
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right hF hProd0
 change (SeriesValue sup C (fun _=>1))⁻¹*power u k≤emptyProbability sup p r lam F*prodLast a
 grind
end R141MarkedOccupancy
#print axioms R141MarkedOccupancy.occupancy_uniform_lower

