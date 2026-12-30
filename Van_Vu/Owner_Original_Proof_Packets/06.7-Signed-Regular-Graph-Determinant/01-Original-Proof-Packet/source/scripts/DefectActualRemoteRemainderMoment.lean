import scripts.DefectActualRemoteProfileMoment
import scripts.DefectActualRemoteJetEnergy
/-! Actual star-surgery residual: the physical root-minor with *all*
remote edges deleted differs from the true variable one-edge-block
linearization by an annealed O(ε²/(Nη)) squared error, plus the explicit
sharper root-correction contribution. Root and graph are fixed; every
other event is imposed before the bound and after drawing iid marks. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualVariableBlockJet Vu.DefectActualVariableRemoteBlocks Vu.DefectActualRemoteProfileMoment
  Vu.DefectActualRegularSwitchLaw Vu.DefectActualSpectralLog
namespace Vu.DefectActualRemoteRemainderMoment
variable {N d n:ℕ}
def kept (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (T:Set (Fin N)) (e:sample G n):Prop:=
  ∀i,site G e i∉T
def keptSite (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (T:Set (Fin N)) (e:sample G n) (he:kept G T e):
    I n→(Tᶜ:Set (Fin N)):=fun i=>⟨site G e i,he i⟩
def principal (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (T:Set (Fin N)):M (Tᶜ:Set (Fin N)):=
  (G.val.adjMatrix ℂ).submatrix Subtype.val Subtype.val
def residue {V:Type*} [Fintype V] [DecidableEq V] (H:M V) (z:ℂ) (f:I n→V) (i j:I n):ℝ:=
  let K:=box f (green H z);let D:=box f (green (H-edges f) z)
  let D₀:=Vu.DefectActualVariableRemoteBlocks.diag (oneCut H z f);let J₀:=Vu.DefectActualPairedEntryCap.J
  ‖(D-D₀-L D₀ J₀*(K-cutBase K)*R D₀ J₀) i j‖^2
def score (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (T:Set (Fin N)) (η:ℝ) (m h:ℂ) (ε:ℝ)
    (B:sample G n→Prop) (i j:I n) (e:sample G n):ℝ:=
  if he:kept G T e then
    if B e ∧ ∀a b,‖masked G T η e a b-K₀ m h a b‖≤ε then
      residue (principal G T) ((η:ℂ)*Complex.I) (keptSite G T e he) i j else 0 else 0
theorem kept_box (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (T:Set (Fin N)) (η:ℝ) (e:sample G n)
    (he:kept G T e): box (keptSite G T e he) (green (principal G T) ((η:ℂ)*Complex.I))=masked G T η e:=by
  ext a b
  simp only [box_entry,masked,maskedDeletedGreen,dif_pos (he a),dif_pos (he b),principal,keptSite]

theorem actual (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d) (hd:0<d) (hN:0<N) (n:ℕ)
    (T:Set (Fin N)) (η:ℝ) (hη:0<η) (mr m h:ℂ) (εr ε:ℝ)
    (hmr:mr≠0) (hεr:0≤εr)
    (root:∀u v:T,‖green (G.val.adjMatrix ℂ) ((η:ℂ)*Complex.I) u.val v.val-(if u=v then mr else 0)‖≤εr)
    (smallRoot:(Fintype.card T:ℝ)*(‖mr⁻¹‖*εr)≤1/2)
    (hh:‖h‖≤1) (ht:h*(1+m*h)=m) (hε:0≤ε) (small:8*(Fintype.card (I n):ℝ)*ε≤1)
    (B:sample G n→Prop) (i j:I n):
    (𝔼 e:sample G n,score G T η m h ε B i j e)≤729*(Fintype.card (I n):ℝ)^24*ε^2*scale G T η mr εr:=by
  let c:ℝ:=Fintype.card (I n)
  let C:ℝ:=729*c^22*ε^2
  have hc:0≤c:=Nat.cast_nonneg _
  have hC:0≤C:=by dsimp [C];positivity
  have hrow(e:sample G n):score G T η m h ε B i j e≤C*energy (masked G T η e):=by
    have hpos:0≤C*energy (masked G T η e):=mul_nonneg hC (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)))
    unfold score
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
        have hw:=Vu.DefectActualRemoteJetEnergy.actual (principal G T) Hh ((η:ℂ)*Complex.I)
          (by simpa [Complex.mul_im] using hη) f m h ε hh ht hε small hraw i j
        change residue (principal G T) ((η:ℂ)*Complex.I) f i j≤C*energy (box f (green (principal G T) ((η:ℂ)*Complex.I))) at hw
        simpa only [f,heq] using hw
      next =>exact hpos
    next =>exact hpos
  have he:=Finset.expect_le_expect (s:=Finset.univ) (fun e _=>hrow e)
  rw [←Finset.mul_expect] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (actual_energy G hd hN n T η hη mr hmr εr hεr root smallRoot) hC).trans_eq (by dsimp [C,c];ring))
#print axioms kept_box
#print axioms actual
end Vu.DefectActualRemoteRemainderMoment
