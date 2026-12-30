
import R141ScaleLocalization
import R141ScaleCount
namespace R141ActualScaleCount
open Lean.Grind SmartRealCompactness SmartSupConvolution R141Determinant R141PoissonAnalytic R141PoissonSeries R141Polar R141Packing R141WetUpper R141HullContinuity R141CapCutVolume R141ScaleLocalization R141ScaleCount R141L2 R141Admissible R141WeightedNorm R141GreedyCapPacking
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem wet_covered_by_zero_scale (sup:SupExists (K:=K)){d m q J:Nat}
 (M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(hA:Convex A)
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (t:K)(ht:0<t)(htA:t<M.vol A)(net:ScaleNet (m:=m) (q:=q) (J:=J) M A t):
 ∀x,Wet M A t x→∃i,net.level i=0∧net.D i x:=by
 intro x hx
 obtain ⟨u,a,hx,hVol⟩:=hx
 have hNorm:u≠zeroV:=by
   intro hEq
   have hzero:∀y,dot u y=0:=by
     intro y;rw[hEq];rw[dot_comm];unfold dot zeroV
     have he:(fun i=>y i*(0:K))=(fun _=>0):=by funext i;grind
     rw[he,sum_zero]
   have ha:0≤a:=by have h:=hx.2;rw[hzero] at h;exact h
   have hE:Capped A u a=A:=by
     funext y;apply propext;constructor
     · exact fun h=>h.1
     · intro hy;refine ⟨hy,?_⟩;rw[hzero];exact ha
   rw[hE] at hVol
   grind
 have hI:∃i:Fin d,u i≠0:=by
   apply Classical.byContradiction
   intro hn;apply hNorm;funext i
   by_cases he:u i=0
   · exact he
   · exact False.elim (hn ⟨i,he⟩)
 obtain ⟨i,hi⟩:=hI
 obtain ⟨b,hb,hbV⟩:=cap_resize_up sup M A hAv hA R C hR hC hBox F MF u i hi a t ht htA hVol
 have hS:scaleHeight t 0=t:=by unfold scaleHeight power;grind
 obtain ⟨j,hj,k,hK,hD⟩:=net.cover 0 (by omega) u b (by rw[hS,hbV];grind) (by rw[hS,hbV];exact Std.le_refl _)
 exact ⟨j,hj,hD x ⟨hx.1,Std.le_trans hx.2 hb⟩⟩
theorem actual_wet_scale_count (sup:SupExists (K:=K)){d m:Nat}
 (M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hAv:M.valid A)(hA:Convex A)
 (R C:K)(hR:0≤R)(hC:0≤C)(hBox:Box R A)(F:SliceVolumeModel d K R C)(MF:SliceAgreement M R C F)
 (P:Volume (V (K:=K) d) K)
 (hAgree:∀B,M.valid B→P.valid (indicator B)∧vol P B=M.vol B)
 (t s B:K)(ht:0<t)(_htA:t<M.vol A)(hst:t≤s)(hs:0≤s)(hB:0≤B)
 (u:Fin m→V (K:=K) d)(a:Fin m→K)(D:Fin m→V (K:=K) d→Prop)
 (hWet:M.valid (Wet M A t))(hD:∀i,M.valid (D i))
 (hOrig:∀i x,Capped A (u i) (a i) x→D i x)
 (hCap:∀i,s/2≤M.vol (Capped A (u i) (a i)))
 (hNonzero:∀i,∃j:Fin d,u i j≠0)
 (hL2:P.I (fun x=>countSet (K:=K) D x*countSet D x)≤B*(m:K)*s):
 (m:K)≤4*B*M.vol (Wet M A t)*s*(t*t)⁻¹:=by
 classical
 have hSmall:∀i,∃b,b≤a i∧M.vol (Capped A (u i) b)=t/2:=by
   intro i
   obtain ⟨j,hj⟩:=hNonzero i
   obtain ⟨b,hb,hv⟩:=cap_resize_down sup M A hAv hA R C hR hC hBox F MF (u i) j hj (a i) (t/2) (by grind) (by have h:=hCap i;grind)
   exact ⟨b,hb,hv⟩
 let b:=fun i=>Classical.choose (hSmall i)
 have hb:∀i,b i≤a i∧M.vol (Capped A (u i) (b i))=t/2:=fun i=>Classical.choose_spec (hSmall i)
 let E:=fun i=>Capped A (u i) (b i)
 have hEv:∀i,M.valid (E i):=fun i=>M.cap_valid A hAv (u i) (b i)
 have hSub:∀i x,E i x→Wet M A t x∧D i x:=by
   intro i x hx
   constructor
   · exact ⟨u i,b i,hx,by have h:=(hb i).2;grind⟩
   · exact hOrig i x ⟨hx.1,Std.le_trans hx.2 (hb i).1⟩
 have hLower:∀i,t*(2:K)⁻¹≤vol P (E i):=by
   intro i;rw[(hAgree _ (hEv i)).2];exact Std.le_of_eq (by have h:=(hb i).2;grind)
 have h:=wet_scale_count P (Wet M A t) D E (hAgree _ hWet).1 (fun i=>(hAgree _ (hD i)).1) (fun i=>(hAgree _ (hEv i)).1) hSub t s B ht hs hB hLower hL2
 rw[(hAgree _ hWet).2] at h
 exact h
end R141ActualScaleCount
#print axioms R141ActualScaleCount.wet_covered_by_zero_scale
#print axioms R141ActualScaleCount.actual_wet_scale_count

namespace R141ActualScaleCount
open Lean.Grind R141Polar R141Packing R141L2 R141WeightedNorm R141Admissible R141WetUpper R141Determinant
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem lower_scale_count {X:Type}{m:Nat}(P:Volume X K)(Wet:X→Prop)(D:Fin m→X→Prop)
 (hWet:P.valid (indicator Wet))(hD:∀i,P.valid (indicator (D i)))
 (hCover:∀x,Wet x→∃i,D i x)(B t:K)(hVol:∀i,vol P (D i)≤B*t):
 vol P Wet≤(m:K)*B*t:=by
 have hF:=finite_sum_valid P.toDomain (fun i=>indicator (D i)) hD
 have hPoint:∀x,indicator (K:=K) Wet x≤sumV (fun i=>indicator (D i) x):=by
   intro x
   classical
   by_cases hx:Wet x
   · obtain ⟨i,hi⟩:=hCover x hx
     rw[ind_eq_one _ _ hx]
     have h:=R141CapSupport.sum_ge_term (fun i=>indicator (K:=K) (D i) x) (fun i=>ind_pos _ _) i
     rw[ind_eq_one _ _ hi] at h
     exact h
   · rw[ind_eq_zero _ _ hx]
     have h:=sum_le (fun _:Fin m=>(0:K)) (fun i=>indicator (D i) x) (fun i=>ind_pos _ _)
     rw[sum_zero] at h
     exact h
 have hI:=P.monotone _ _ hWet hF hPoint
 rw[finite_sum_integral P _ hD] at hI
 have h:=sum_le (fun i=>vol P (D i)) (fun _=>B*t) hVol
 rw[sum_const] at h
 unfold vol at *
 have hh:=Std.le_trans hI h
 calc
   _≤(m:K)*(B*t):=hh
   _=_:=by grind
end R141ActualScaleCount
#print axioms R141ActualScaleCount.lower_scale_count

