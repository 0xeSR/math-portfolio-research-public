import scripts.DefectActualTraceStationary
import scripts.DefectTraceMeanAbsorption
/-! The annealed square of the original graph's conditional determinant
polynomial, with the raw edge expectation and true rejection probability.
Every graph outside the pinned two-sided event is set to the neutral
point before applying absorption. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualEdgeResolventMoments
 Vu.DefectActualMesoscopicCompression Vu.DefectActualRestrictedTraceTest Vu.DefectActualOrdinaryRejection
 Vu.DefectActualBicyclicFlux Vu.DefectActualDeletedPairComparison Vu.DefectMesoscopicInversionTest
 Vu.DefectActualTreeCavityNormalization Vu.DefectActualTraceRootCoercivity Vu.DefectActualTraceStationary
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps Vu.DefectActualSourceRescaling
namespace Vu.DefectActualSharpTraceLedger
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def polynomialError (N:ℕ) (e:ℝ):ℝ:=(28+16*(1+e))*e+20/(N:ℝ)
def select {α:Type*} [Zero α] (P:Graph N d→Prop) (f:Graph N d→α) (G:Graph N d):α:=if P G then f G else 0
def constant (B:ℝ):ℝ:=1+12*(1+4*B)^2
theorem source_near (G:Graph N d) (η a C:ℝ) (l:ℕ) (hN:0<N) (hd:3≤d) (hη:0<η) (hηd:η≤d)
    (hp:RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)):
    let e:=error a C d N l (param d η)/factor d
    ‖D N d η (signal G η)-1‖≤polynomialError N e:=by
  intro e
  have hs:‖signal G η-center d η‖≤e:=literal_source G η a C l hd hη hp
  have he:0≤e:=(norm_nonneg _).trans hs
  have hm:=center_norm d η hd hη
  have hb:‖signal G η‖≤1+e:=by
    have hh:=norm_add_le (signal G η-center d η) (center d η);rw [sub_add_cancel] at hh;linarith
  have hR:‖Vu.DefectActualWeightedCross.R0 (N:=N) (d:=d) η‖≤1:=(Vu.DefectActualTraceLipschitz.Rcap N d η hN (by omega)).trans (one_over hN)
  have hc:=Vu.DefectActualTraceLipschitz.actual N d η (1+e) (signal G η) (center d η) (by omega) hη hηd hR hb (by linarith)
  have h₀:=norm_add_le (D N d η (signal G η)-D N d η (center d η)) (D N d η (center d η)-1)
  rw [sub_add_sub_cancel] at h₀
  exact h₀.trans (add_le_add (hc.trans (mul_le_mul_of_nonneg_left hs (by positivity))) (Vu.DefectActualTraceLipschitz.neutral_error N d η hN hd hη))
theorem actual [Nonempty (Graph N d)] (R r l:ℕ) (a C η:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η) (hηd:η≤d)
    (hr:r≤l) (hR:4*l+1≤R):
    let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
    let Ω:=fun G=>good R G ∧ P G;let q:=admiss R r P
    let ε:=error a C d N l (param d η);let e:=ε/factor d;let E:=err d r η ε
    let n:=polynomialError N e;let B:=(ε+finiteReferenceConstant d)/factor d
    0≤e→0≤E→E≤1→0≤B→ 6*(2*n)≤1/2→
    (𝔼 G:Graph N d,select Ω (fun G=>‖D N d η (signal G η)-1‖^2) G)≤
      8*(4*(28+16*(1+e))*336*E/((N:ℝ)*η)+(2*n)*(constant B*(𝔼 G:Graph N d,select Ω (fun G=>V G η) G)+
         (𝔼 G:Graph N d,select Ω (reject q) G))):=by
  intro P Ω q ε e E n B he hE hE1 hB hsmall
  let u:=fun G:Graph N d=>if Ω G then D N d η (signal G η) else 1
  let t:=fun G:Graph N d=>select Ω (fun G=>𝔼 s:Pair G,K q η (mk G s)) G
  let W:=select Ω (fun G=>V G η)
  let bad:=select Ω (reject q)
  have hn:0≤n:=by dsimp only [n,polynomialError];positivity
  have hi(G:Graph N d):‖u G-1‖≤n:=by
    by_cases h:Ω G
    · simp only [u,if_pos h];exact source_near G η a C l hN hd hη hηd h.2
    · simp only [u,if_neg h,sub_self,norm_zero];exact hn
  have hy(G:Graph N d):‖test (u G)‖≤2*n:=by
    have hh:=lipschitz (u G) 1;rw [Vu.DefectActualRestrictedTraceTest.one,sub_zero] at hh;linarith only [hh,hi G]
  have hnear(G:Graph N d):‖u G-1‖≤1:=by linarith only [hi G,hsmall]
  have ht(G:Graph N d):‖t G-test (u G)‖≤constant B*W G+3/2*‖u G-1‖^2+bad G:=by
    by_cases h:Ω G
    · simp only [t,u,bad,W,select,if_pos h,constant]
      exact conditional q G η B hN (by omega) hη hB (literal_global G hd η hη a C l R hR h.1 h.2)
    · simp [t,u,bad,W,select,h,Vu.DefectActualRestrictedTraceTest.one]
  have hstat:=Vu.DefectActualTraceStationary.actual R r l a C η (N:=N) (d:=d) hN hd hη hηd hr hR he hE hE1
  have eqG(G:Graph N d):star (test (u G))*t G=F Ω η G*(𝔼 s:Pair G,K q η (mk G s)):=by
    by_cases h:Ω G <;> simp [u,t,select,F,h,Vu.DefectActualRestrictedTraceTest.one]
  have hreplace(G:Graph N d):‖u G-1‖^2=select Ω (fun G=>‖D N d η (signal G η)-1‖^2) G:=by
    by_cases h:Ω G <;> simp [u,select,h]
  have hw:=Vu.DefectTraceMeanAbsorption.actual_test u t W bad (constant B) (2*n) _ (by positivity) hy hnear ht
    (by simpa only [eqG] using hstat) hsmall
  simpa only [hreplace] using hw
#print axioms source_near
#print axioms actual
end Vu.DefectActualSharpTraceLedger
