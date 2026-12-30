import scripts.DefectActualRemoteRemainderMoment
import scripts.DefectActualFixedRemoteJet
/-! The same physical remote graph/mark remainder with deterministic
tree rows, still at Ward scale after averaging original iid marks. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualVariableBlockJet Vu.DefectActualVariableRemoteBlocks Vu.DefectActualRemoteProfileMoment
  Vu.DefectActualRegularSwitchLaw Vu.DefectActualSpectralLog
open Vu.DefectActualRemoteRemainderMoment Vu.DefectActualFixedRemoteJet
namespace Vu.DefectActualFixedRemoteMoment
variable {N d n:ℕ}
def fixedScore (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (T:Set (Fin N)) (η:ℝ) (m h:ℂ) (ε:ℝ)
    (B:sample G n→Prop) (i j:I n) (e:sample G n):ℝ:=
  if he:kept G T e then
    if B e ∧ ∀a b,‖masked G T η e a b-K₀ m h a b‖≤ε then
      fixedRem (principal G T) ((η:ℂ)*Complex.I) (keptSite G T e he) h i j else 0 else 0
theorem actual (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (hd:0<d) (hN:0<N) (n:ℕ)
    (T:Set (Fin N)) (η:ℝ) (hη:0<η) (mr m h:ℂ) (εr ε:ℝ)
    (hmr:mr≠0) (hεr:0≤εr)
    (root:∀u v:T,‖green (G.val.adjMatrix ℂ) ((η:ℂ)*Complex.I) u.val v.val-(if u=v then mr else 0)‖≤εr)
    (smallRoot:(Fintype.card T:ℝ)*(‖mr⁻¹‖*εr)≤1/2)
    (hh:‖h‖≤1) (ht:h*(1+m*h)=m) (hε:0≤ε) (small:8*(Fintype.card (I n):ℝ)*ε≤1)
    (B:sample G n→Prop) (i j:I n):
    (𝔼 e:sample G n,fixedScore G T η m h ε B i j e)≤coeff n*(Fintype.card (I n):ℝ)^2*ε^2*scale G T η mr εr:=by
  let c:ℝ:=Fintype.card (I n)
  let C:ℝ:=coeff n*ε^2
  have hc:0≤c:=Nat.cast_nonneg _
  have hC:0≤C:=mul_nonneg (coeff_nonneg n) (sq_nonneg _)
  have hrow(e:sample G n):fixedScore G T η m h ε B i j e≤C*energy (masked G T η e):=by
    have hpos:0≤C*energy (masked G T η e):=mul_nonneg hC (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)))
    unfold fixedScore
    split
    next he =>
      split
      next hb =>
        let f:=keptSite G T e he
        have heq:=kept_box G T η e he
        have hraw(a b:I n):‖green (principal G T) ((η:ℂ)*Complex.I) (f a) (f b)-K₀ m h a b‖≤ε:=by
          have hx:=hb.2 a b
          rw [←heq,box_entry] at hx;exact hx
        have Hh:(principal G T).IsHermitian:=(shifted_adjacency_hermitian G).submatrix _
        have hw:=Vu.DefectActualFixedRemoteJet.actual (principal G T) Hh ((η:ℂ)*Complex.I)
          (by simpa [Complex.mul_im] using hη) f m h ε hh ht hε small hraw i j
        change fixedRem (principal G T) ((η:ℂ)*Complex.I) f h i j≤C*energy (box f (green (principal G T) ((η:ℂ)*Complex.I))) at hw
        simpa only [f,heq] using hw
      next =>exact hpos
    next =>exact hpos
  have he:=Finset.expect_le_expect (s:=Finset.univ) (fun e _=>hrow e)
  rw [←Finset.mul_expect] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (actual_energy G hd hN n T η hη mr hmr εr hεr root smallRoot) hC).trans_eq (by dsimp [C,c];ring))
#print axioms actual
end Vu.DefectActualFixedRemoteMoment
