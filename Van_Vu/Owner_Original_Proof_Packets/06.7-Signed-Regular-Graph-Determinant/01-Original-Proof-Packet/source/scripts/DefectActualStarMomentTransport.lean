import scripts.DefectActualNativeFlipScore
/-! Transfer the physical destination comparison to a capped original
root's second moment. The exceptional mass enters linearly, even though
the spectral/geometry event is not invariant under the switch. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualTwoSidedStarBudget Vu.DefectActualStarBoundaryFlux
  Vu.DefectActualBicyclicFlux Vu.DefectActualCommonStarScale Vu.DefectActualNativeFlipScore
namespace Vu.DefectActualStarMomentTransport
variable {A:Type*} [Fintype A]
def trunc (y:ℂ):ℝ:=min 1 (‖y‖^2)
theorem transport (e:Equiv.Perm A) (he:Function.Involutive e) (Ω P L:A→Prop) (Y T:A→ℂ):
    (𝔼 s:A,if Ω s then trunc (Y s) else 0)≤
       2*(𝔼 s:A,if Ω s ∧ P s ∧ L s then ‖Y (e s)-T s‖^2 else 0)+
       2*(𝔼 s:A,if Ω s ∧ P s then ‖T s‖^2 else 0)+
       mass (fun s=>Ω s ∧ ¬((P s ∧ L s) ∧ (Ω (e s) ∧ P (e s) ∧ L (e s)))):=by
  let bad:=fun s:A=>Ω s ∧ ¬((P s ∧ L s) ∧ (Ω (e s) ∧ P (e s) ∧ L (e s)))
  let F:=fun s:A=>if Ω s then trunc (Y s) else 0
  let D:=fun s:A=>if Ω s ∧ P s ∧ L s then ‖Y (e s)-T s‖^2 else 0
  let W:=fun s:A=>if Ω s ∧ P s then ‖T s‖^2 else 0
  let J:=fun s:A=>if bad s then (1:ℝ) else 0
  have d0(s:A):0≤D s:=by unfold D;split <;> positivity
  have w0(s:A):0≤W s:=by unfold W;split <;> positivity
  have j0(s:A):0≤J s:=by unfold J;split <;> positivity
  have per(s:A):F (e s)≤2*D s+2*W s+J (e s):=by
    by_cases ho:Ω (e s)
    · by_cases hb:bad (e s)
      · have hcap:F (e s)≤1:=by simp only [F,if_pos ho,trunc,min_le_left]
        rw [show J (e s)=1 from if_pos hb]
        linarith [d0 s,w0 s]
      · have hh:(P (e s) ∧ L (e s)) ∧ (Ω s ∧ P s ∧ L s):=by
          by_contra no
          exact hb ⟨ho,by simpa only [he s] using no⟩
        rw [show F (e s)=trunc (Y (e s)) from if_pos ho,show D s=‖Y (e s)-T s‖^2 from if_pos hh.2,
          show W s=‖T s‖^2 from if_pos ⟨hh.2.1,hh.2.2.1⟩,show J (e s)=0 from if_neg hb,add_zero]
        have H:=Vu.DefectActualPuncturedCrossMoment.square_add (T s) (Y (e s))
        rw [norm_sub_rev] at H
        exact (min_le_right _ _).trans (H.trans_eq (by ring))
    · rw [show F (e s)=0 from if_neg ho];linarith [d0 s,w0 s,j0 (e s)]
  have h:=Finset.expect_le_expect (s:=Finset.univ) (fun s _=>per s)
  simp only [Finset.expect_add_distrib,←Finset.mul_expect] at h
  rw [Fintype.expect_equiv e _ F (fun _=>rfl),Fintype.expect_equiv e _ J (fun _=>rfl)] at h
  have hj:(𝔼 s:A,J s)=mass bad:=by
    unfold mass
    apply Finset.expect_congr rfl;intro s _
    by_cases hm:bad s
    · exact (if_pos hm).trans (if_pos hm).symm
    · exact (if_neg hm).trans (if_neg hm).symm
  rw [hj] at h
  exact h
variable {N d j:ℕ}
theorem actual (R:ℕ) (γ η:ℝ) (P:Vu.DefectUniformGraphEndpoint.RegularGraph N d→Prop)
    (Y T:AcceptedSpace N d j→ℂ):
    let Ω:=fun s:AcceptedSpace N d j=>good R (graphS s)
    let S:=fun s:AcceptedSpace N d j=>P (graphS s)
    let L:=localOK (N:=N) (d:=d) (j:=j) γ η
    let e:=starEquiv (fun _=>True)
    (𝔼 s:AcceptedSpace N d j,if Ω s then trunc (Y s) else 0)≤
       2*(𝔼 s,if Ω s ∧ S s ∧ L s then ‖Y (e s)-T s‖^2 else 0)+
       2*(𝔼 s,if Ω s ∧ S s then ‖T s‖^2 else 0)+
       (2*mass (fun s=>Ω s ∧ ¬S s)+2*bad N d j γ η+Vu.DefectActualBicyclicFluxLimit.flux N d j R (fun _=>True)):=by
  intro Ω S L e
  exact (transport e (starMove_involutive (fun _=>True)) Ω S L Y T).trans
    (add_le_add_left (actual_two_sided R γ η P (fun _=>True)) _)
#print axioms transport
#print axioms actual
end Vu.DefectActualStarMomentTransport
