import R141ActualHullLocalization
namespace R141FixedGatedMoments
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141ReachableMarkBounds R141PoissonMarked R141PoissonCovariance R141MarkedEmptiness R141ScaleExponential R141ScaleLocalization R141CapSupport R141RealExponential R141MarkedLocalizationFourth R141Stein R141ActualHullLocalization R141LocalizationMoments
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem gated_second_cross {X S:Type}{m:Nat}(P:Volume X K)(Q:Expectation S K)(D:Fin m→X→Prop)
 (hD:∀i,P.valid (indicator (D i)))(hOne:P.I (fun _=>1)=1)
 (active:Fin m→S→Prop)(top:S→Prop)
 (w:Fin m→K)(wTop:K)(hw:∀i,0≤w i)(hwt:0≤wTop)
 (hActive:∀i,Q.valid (indicator (active i)))(hTop:Q.valid (indicator top))
 (hProb:∀i,Q.E (indicator (active i))≤(w i*w i)*(w i*w i))
 (hpTop:Q.E (indicator top)≤(wTop*wTop)*(wTop*wTop)):
 let g:=fun x z=>gated P D (fun i=>active i z∧D i x) (top z)
 let a:=capFirstBudget P D w wTop
 (∀x,Q.valid (g x))∧(∀x z,0≤g x z)∧
 (∀x,second Q (g x)≤a x*a x)∧(∀x y,cross Q (g x) (g y)≤a x*a y):=by
 dsimp
 let g:=fun x z=>gated P D (fun i=>active i z∧D i x) (top z)
 let a:=capFirstBudget P D w wTop
 let c:X→Fin (m+1)→K:=fun x=>Fin.lastCases 1 (fun i=>vol P (D i)*indicator (D i) x)
 let E:Fin (m+1)→S→Prop:=Fin.lastCases top active
 let w':Fin (m+1)→K:=Fin.lastCases wTop w
 have hc:∀x i,0≤c x i:=by
   intro x i;refine Fin.lastCases ?_ (fun j=>?_) i
   · unfold c;rw[Fin.lastCases_last];grind
   · unfold c;rw[Fin.lastCases_castSucc];exact OrderedRing.mul_nonneg (vol_nonneg P _ (hD j)) (ind_pos _ _)
 have hw':∀i,0≤w' i:=by
   intro i;refine Fin.lastCases ?_ (fun j=>?_) i
   · unfold w';rw[Fin.lastCases_last];exact hwt
   · unfold w';rw[Fin.lastCases_castSucc];exact hw j
 have hE:∀i,Q.valid (indicator (E i)):=by
   intro i;refine Fin.lastCases ?_ (fun j=>?_) i
   · unfold E;rw[Fin.lastCases_last];exact hTop
   · unfold E;rw[Fin.lastCases_castSucc];exact hActive j
 have hPr:∀i,Q.E (indicator (E i))≤(w' i*w' i)*(w' i*w' i):=by
   intro i;refine Fin.lastCases ?_ (fun j=>?_) i
   · unfold E w';rw[Fin.lastCases_last,Fin.lastCases_last];exact hpTop
   · unfold E w';rw[Fin.lastCases_castSucc,Fin.lastCases_castSucc];exact hProb j
 have he:∀x z,g x z=sumV (fun i=>c x i*indicator (E i) z):=by
   intro x z
   have hi:∀i,indicator (K:=K) (fun _:Unit=>D i x) ()=indicator (D i) x:=by
     intro i
     classical
     by_cases hx:D i x
     · rw[ind_eq_one (fun _:Unit=>D i x) () hx,ind_eq_one (D i) x hx]
     · rw[ind_eq_zero (fun _:Unit=>D i x) () hx,ind_eq_zero (D i) x hx]
   -- The two coefficient vectors agree by finite cases.
   unfold g
   rw[gated_event_coefficients P D active top (fun i=>D i x) z hOne]
   congr 1
 have ha:∀x,0≤a x:=(cap_budgets_nonnegative P D hD w wTop hw hwt).1
 have hg:∀x,Q.valid (g x):=by
   intro x;rw[funext (he x)]
   exact finite_sum_valid Q.toDomain _ (fun i=>Q.scale _ _ (hE i))
 have hgn:∀x z,0≤g x z:=fun x z=>by rw[he x z];exact nonneg_sum _ (fun i=>OrderedRing.mul_nonneg (hc x i) (ind_pos _ _))
 have hAc:∀x,sumV (fun i=>c x i*w' i)=a x:=by
   intro x
   change sumV (fun i:Fin m=>c x i.castSucc*w' i.castSucc)+c x (Fin.last m)*w' (Fin.last m)=_
   unfold c w' a capFirstBudget
   simp only[Fin.lastCases_castSucc,Fin.lastCases_last]
   grind
 have h4:∀x,fourth Q (g x)≤(a x*a x)*(a x*a x):=by
   intro x
   have h:=empty_event_envelope_fourth Q E hE (c x) w' (hc x) hw' hPr (g x) (hg x) (fun z=>by rw[he x z];exact Std.le_refl _)
   rw[hAc x] at h;exact h
 have h2:∀x,second Q (g x)≤a x*a x:=fun x=>second_from_fourth Q _ (hg x) _ (ha x) (h4 x)
 refine ⟨hg,hgn,h2,?_⟩
 intro x y
 exact (cross_bound Q (g x) (g y) (hg x) (hg y) (a x) (a y) (ha x) (ha y) (h2 x) (h2 y)).1
theorem gated_monotone_event {X S:Type}{m:Nat}(P:Volume X K)(D:Fin m→X→Prop)(hD:∀i,P.valid (indicator (D i)))(hOne:P.I (fun _=>1)=1)
 (active:Fin m→S→Prop)(top:S→Prop)(z z':S)
 (hAct:∀i,active i z'→active i z)(hTop:top z'→top z)(x:X):
 gated P D (fun i=>active i z'∧D i x) (top z')≤gated P D (fun i=>active i z∧D i x) (top z):=by
 unfold gated
 rw[hOne]
 have hTopI:indicator (K:=K) (fun _:Unit=>top z') ()≤indicator (fun _:Unit=>top z) ():=by
   classical
   by_cases hz:top z'
   · rw[ind_eq_one (fun _:Unit=>top z') () hz,ind_eq_one (fun _:Unit=>top z) () (hTop hz)];exact Std.le_refl _
   · rw[ind_eq_zero (fun _:Unit=>top z') () hz];exact ind_pos _ _
 have hS:=R141Packing.sum_le (fun i=>indicator (K:=K) (fun _:Unit=>active i z'∧D i x) ()*vol P (D i)) (fun i=>indicator (fun _:Unit=>active i z∧D i x) ()*vol P (D i)) (by
   intro i
   apply OrderedRing.mul_le_mul_of_nonneg_right _ (vol_nonneg P _ (hD i))
   classical
   by_cases hz:active i z'∧D i x
   · rw[ind_eq_one (fun _:Unit=>active i z'∧D i x) () hz,ind_eq_one (fun _:Unit=>active i z∧D i x) () ⟨hAct i hz.1,hz.2⟩];exact Std.le_refl _
   · rw[ind_eq_zero (fun _:Unit=>active i z'∧D i x) () hz];exact ind_pos _ _)
 grind
theorem scale_gated_decreasing {d m q J:Nat}{M:AffineVolumeModel d K}{A:V (K:=K) d→Prop}{t:K}
 (net:ScaleNet (m:=m) (q:=q) (J:=J) M A t)(P:Volume (V (K:=K) d) K)
 (hD:∀i,P.valid (indicator (net.D i)))(hOne:P.I (fun _=>1)=1)
 (S T:V (K:=K) d→Prop)(hST:∀x,S x→T x)(x:V (K:=K) d):
 gated P net.D (fun i=>activeCap net T i∧net.D i x) (topEvent net T)≤gated P net.D (fun i=>activeCap net S i∧net.D i x) (topEvent net S):=by
 apply gated_monotone_event P net.D hD hOne (fun i Z=>activeCap net Z i) (topEvent net) S T
 · intro i h
   rcases h with h|⟨k,h⟩
   · exact Or.inl h
   · exact Or.inr ⟨k,fun y hy=>h y (hST y hy)⟩
 · intro h
   obtain ⟨i,hi,k,hk⟩:=h
   exact ⟨i,hi,k,fun y hy=>hk y (hST y hy)⟩
end R141FixedGatedMoments
#print axioms R141FixedGatedMoments.gated_second_cross
#print axioms R141FixedGatedMoments.scale_gated_decreasing

