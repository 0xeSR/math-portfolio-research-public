import scripts.DefectSignedCMSMarkedWard
/-! The three-variable annihilator applied to the literal joint-law expectation:
a same-half-plane charged Ward identity is the sole stochastic gate. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang BourgadeHuang.RationalBulk
open scoped Topology Classical BigOperators
namespace Vu.DefectSignedCMSMarkedAnnihilator
open Vu.DefectSignedCMSMarkedWard Vu.DefectSignedCMSSineReduction Vu.DefectSignedCMSNoBranch
set_option maxHeartbeats 1500000
variable {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)(X:Ω→AnchoredCountingState)(hX:Measurable X)(hL:ν.map X=Vu.DefectSignedCMSMarkedSeries.law)
 (B:Ω→ℂ)(hB:Measurable B)(h1:∀ω,‖B ω‖≤1)
def Ward {d:ℕ}(β:ℝ)(c b:Fin d→ℂ):Prop:=∀z:Fin d→ℂ,(∀j,SameOpenHalfPlane (z j) (b j))→∀i:Fin d,
 Integrable (fun s=>B s*chargedObservable c b (X s) z) ν ∧
 (∫s,(loopHead β (X s) (z i)+(2/(β:ℂ))*∑j,c j*anchoredDividedDifference (X s) (z i) (z j))*(B s*chargedObservable c b (X s) z) ∂ν)=0
include hX hL hB h1
theorem extend {n m:ℕ}(β:ℝ)(hβ:β≠0)(c b:Fin (n+m)→ℂ)(hc:∀j,c j=-1 ∨ c j=(β:ℂ)/2)
 (hcN:∀j:Fin n,c (Fin.castAdd m j)=-1)(hb:∀j,(b j).im≠0)(hward:Ward ν X B β c b)
 (u:Fin n→ℂ)(v:Fin m→ℂ)(hv:∀j,SameOpenHalfPlane (v j) (b (Fin.natAdd n j)))
 (hfree:CMS.CollisionFree (Fin.append u v)):
 ∀i,CMS.deformedOperator (β:ℂ) c i (F ν X B c b) (Fin.append u v)=0:=by
  obtain ⟨u₀,hpair,hfree₀⟩ := exists_charged_collisionFree_numerators
    (fun j => b (Fin.castAdd m j)) v (fun j => hb _)
    ((CMS.collisionFree_append u v).mp hfree).2.1
  have hf (t : Fin n → ℂ) : AnalyticAt ℂ (F ν X B c b) (Fin.append t v) := by
    apply analyticF ν X hX hL B hB h1 c b (Fin.append t v)
    refine ⟨hb, ?_⟩
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact fun h => (h (hcN j)).elim
    · exact fun _ => by simpa only [Fin.append_right] using hv j
  have hlocal : ∀ᶠ t in nhds u₀, CMS.CollisionFree (Fin.append t v) ∧
      ∀ i, CMS.deformedOperator (β:ℂ) c i (F ν X B c b) (Fin.append t v) = 0 := by
    have hcont := (CMS.analyticAt_append_left v u₀).continuousAt.tendsto
    have hp : ∀ᶠ t in nhds u₀, ∀j, SameOpenHalfPlane (t j) (b (Fin.castAdd m j)) := by
      apply Filter.eventually_all.mpr
      intro j
      exact (continuous_apply j).continuousAt.eventually (sameOpenHalfPlane_nhds (hpair j))
    filter_upwards [hcont.eventually (eventually_collisionFree hfree₀), hp] with t ht htp
    refine ⟨ht, fun i => cms ν X hX hL B hB h1 β hβ c b (Fin.append t v) hc ?_ ht i (hward _ ?_ i)⟩
    all_goals
      intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [Fin.append_left] using htp j
      · simpa only [Fin.append_right] using hv j
  exact CMS.deformedOperator_eq_zero_of_local_numerator (β:ℂ) c
    (F ν X B c b) v hf u₀ hlocal u hfree

theorem cancel (Y:ℝ)(hY:0<Y)(hward:Ward ν X B 1 c (b Y)):
 (∫s,B s ∂ν)=0:=by
 have hβ:(0:ℝ)<1:=by norm_num
 have hd:(b Y)∈denominatorDomain 1 eta:=by
   intro j
   simp only [b,Fin.append_right]
   cases h:eta j <;> simp [signAnchor,CMS.signValue,hY]
 have hch:=domain Y hY _ hd
 have ha:AnalyticOnNhd ℂ (F ν X B c (b Y)) (denominatorDomain 1 eta):=fun z hz=>analyticF ν X hX hL B hB h1 c (b Y) z (domain Y hY _ hz)
 have h0:=vanish Y hY (F ν X B c (b Y)) ha (fun z hz=>?_) (fun z h=>bound ν X hX hL B h1 c (b Y) z h)
 · have he:=h0 hd
   have hs(j):SameOpenHalfPlane (b Y j) (b Y j):=by rcases lt_or_gt_of_ne (hch.1 j) with h|h;exact Or.inr ⟨h,h⟩;exact Or.inl ⟨h,h⟩
   have hobs(s:AnchoredCountingState):chargedObservable c (b Y) s (b Y)=1:=by rw [chargedObservable_eq_exp c (b Y) (b Y) hs];simp
   simpa only [F,hobs,mul_one] using he
 · let u:Fin 1→ℂ:=fun i=>z (Fin.castAdd 2 i)
   let v:Fin 2→ℂ:=fun i=>z (Fin.natAdd 1 i)
   have happ:Fin.append u v=z:=Fin.append_castAdd_natAdd
   have hdom:=domain Y hY z (largeChamber_subset_denominatorDomain _ eta hz)
   have hcN(i:Fin 1):c (Fin.castAdd 2 i)= -1:=by simp [c,charges,realCharges]
   have hv(j:Fin 2):SameOpenHalfPlane (v j) (b Y (Fin.natAdd 1 j)):=by
     apply hdom.2;norm_num [c,charges,realCharges]
   have hfree:CMS.CollisionFree (Fin.append u v):=by rw [happ];exact CMS.orderedGapMixedDomain_collisionFree (sectorialRadius_pos hβ).le hz
   simpa only [happ,Complex.ofReal_one] using extend ν X hX hL B hB h1 1 hβ.ne' c (b Y) (charges_physical 1 1 2) hcN hdom.1 hward u v hv hfree
#print axioms cancel
end Vu.DefectSignedCMSMarkedAnnihilator
