import scripts.DefectActualOldMarkedCavity
/-! Literal end-to-end finite marked deletion starting only with the
pinned model's long-radius pair estimate and geometric neighborhood
hypotheses. The cap on the deleted kernel is a conclusion, never input. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualSourceRescaling Vu.DefectKestenMcKayCavityGlue
  Vu.DefectActualMarkedTreeReference Vu.DefectActualTreeCavityNormalization
  Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion Vu.DefectActualOldMarkedCavity
namespace Vu.DefectActualHYMarkedDeletion
variable {n d N : ℕ}
theorem center_norm (d : ℕ) (η : ℝ) (hd : 3≤d) (hη : 0<η):‖center d η‖≤1:=by
  have ht:=center_law d η hd hη
  have he : center d η*(1-(g d η)^2)=g d η:=by linear_combination -ht
  have h1 : 1-(g d η)^2=((1+ (Vu.DefectUniformGraphEndpoint.cavityU d η)^2:ℝ):ℂ):=by
    unfold g;rw [mul_pow,Complex.I_sq];push_cast;ring
  have hh := congrArg norm he
  rw [norm_mul,h1,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hh
  have hu:1≤1+(Vu.DefectUniformGraphEndpoint.cavityU d η)^2:=by linarith [sq_nonneg (Vu.DefectUniformGraphEndpoint.cavityU d η)]
  have h0:=mul_le_mul_of_nonneg_left hu (norm_nonneg (center d η))
  rw [mul_one,hh] at h0
  exact h0.trans (cavity_norm d η hd hη)
structure OldGood (G : Vu.DefectUniformGraphEndpoint.RegularGraph N d) (η : ℝ) (f:I n→Fin N) (r l R:ℕ) (ε : ℝ): Prop where
  short: r≤l
  long: 4*l+1≤R
  cycles: ∀o,graphBallExcess G.val o R≤1
  trees: ∀i,(graphBall G.val (f i) (r+1)).IsTree
  adjacent: ∀i,G.val.Adj (f i) (f (swap i))
  far: ∀i j, i≠j → swap i≠j → ((4*r+1:ℕ):ℕ∞)<G.val.edist (f i) (f j)
  law: ∀i j,let G' : LocalLaw.RegularGraph N d:=G
       ‖G'.G (param d η) (f i) (f j)-G'.P l (param d η) (semicircleRoot (param d η)) (f i) (f j)‖≤ε
def err (d r:ℕ) (η ε:ℝ):ℝ:=gap d (param d η) r ε/factor d
theorem actual_remote_family (G : Vu.DefectUniformGraphEndpoint.RegularGraph N d) (hd : 3≤d)
    (η:ℝ) (hη:0<η) (f:I n→Fin N) (r l R:ℕ) (ε:ℝ) (good:OldGood G η f r l R ε)
    (small:(Fintype.card (I n):ℝ)*(2*err d r η ε)≤1/2) (i j:I n):
    ‖green (G.val.adjMatrix ℂ-edges f) ((η:ℂ)*Complex.I) (f i) (f j)-
       (if i=j then g d η else 0)‖≤8*(Fintype.card (I n):ℝ)*err d r η ε:=by
  have hx:=actual_old G hd η hη f r l R good.short good.long good.cycles good.trees good.adjacent good.far ε good.law
  apply actual_many_cut _ (Vu.DefectActualSpectralLog.shifted_adjacency_hermitian G) _ (by simpa [Complex.mul_im] using hη)
    f (center d η) (g d η) _ (cavity_norm d η hd hη) (center_law d η hd hη)
    ((norm_nonneg _).trans (hx i j)) small hx
#print axioms center_norm
#print axioms actual_remote_family
end Vu.DefectActualHYMarkedDeletion
