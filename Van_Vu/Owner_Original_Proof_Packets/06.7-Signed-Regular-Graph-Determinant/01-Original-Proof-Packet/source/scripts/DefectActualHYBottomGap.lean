import scripts.DefectActualBottomRayleigh
import scripts.DefectActualHYGeometryTransfer
import SpectralConsequences.SourceTheorem12
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Source-specific fixed positive bottom adjacency gap, on our structural
event, not an assumption that the random regular ensemble is an expander. -/
noncomputable section
open Filter Matrix LocalLaw SpectralConsequences
open scoped BigOperators Classical Topology
open Vu.DefectActualHYGeometryTransfer Vu.DefectActualNonbacktrackingCavity
namespace Vu.DefectActualHYBottomGap
variable {N d : ℕ}
def S (d : ℕ):ℝ:=Real.sqrt ((d:ℝ)-1)
def gap (d : ℕ):ℝ:=((d:ℝ)-2*S d)/2
theorem gap_pos (hd : 3≤d) : 0 < gap d := by
  have hd' : (3:ℝ)≤d:=by exact_mod_cast hd
  have h0 : 0≤(d:ℝ)-1:=by linarith
  have hs:=Real.sq_sqrt h0
  have hs' := Real.sqrt_nonneg ((d:ℝ)-1)
  have hp : 0<((d:ℝ)-2)^2:=sq_pos_of_pos (by linarith)
  unfold gap S
  by_contra! h
  have hle : (d:ℝ)≤2*Real.sqrt ((d:ℝ)-1):=by linarith
  have hh:=sq_le_sq₀ (by linarith : 0≤(d:ℝ)) (by positivity : 0≤2*Real.sqrt ((d:ℝ)-1))
  nlinarith only [hh.mpr hle,hs,hp]

def Bottom (g : LocalLaw.RegularGraph N d) : Prop:=∀ l : Fin N→ℝ,
    (-(d:ℝ)+gap d)*vnorm2 l≤∑ v,l v*(∑ u ∈ g.graph.neighborFinset v,l u)

theorem raw_bottom_of_rigid (hd : 3≤d) (hN : 0<N) (α : ℝ) (g : LocalLaw.RegularGraph N d)
    (hr : SourceRigid hd α g) (hb : S d*(N:ℝ)^(-α)≤gap d) : Bottom g := by
  let t:= -2-(N:ℝ)^(-α)
  have hs (i : Fin N) : t≤sortedEigenvalues g.H_hermitian i := by
    by_cases hi : i.val=0
    · have he : i=⟨0,hN⟩:=Fin.ext hi
      rw [he,SpectralConsequences.RegularGraph.sorted_top_eigenvalue g hN]
      have h0 : 0≤regularSpectralRadius d:=by unfold regularSpectralRadius;positivity
      have hn : 0≤(N:ℝ)^(-α):=Real.rpow_nonneg (Nat.cast_nonneg _) _
      dsimp [t];linarith
    · have h:= (abs_le.mp (hr i hi)).1
      have hloc:=(classicalLocation_mem d hd i).1
      dsimp [t];linarith
  have he (i : Fin N) : t≤g.H_hermitian.eigenvalues i:=by
    obtain ⟨k,rfl⟩:=(sortedEigenvaluePermutation g.H_hermitian).surjective i
    exact hs k
  intro l
  have hx:=Vu.DefectActualBottomRayleigh.raw_rayleigh g t hd he l
  have hnorm : 0≤vnorm2 l:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  apply le_trans (b:=S d*t*vnorm2 l) _ hx
  apply mul_le_mul_of_nonneg_right _ hnorm
  dsimp [t];unfold gap at *;linarith

theorem source_gap_overwhelming (d D : ℕ) (c : ℝ) (hd : 3≤d) (hc : 0<c) (hc1 : c<1) :
    ∀ᶠ N : ℕ in atTop,Nonempty (LocalLaw.RegularGraph N d)→
      mass (fun g : LocalLaw.RegularGraph N d=>Ω (logarithmicRadius (c/4) d N) g ∧ ¬Bottom g)≤
        2/(N:ℝ)^D := by
  let α:=canonicalRigidityExponent c
  have ha : 0<α:=canonicalRigidityExponent_pos c hc
  have hsmall : Tendsto (fun N : ℕ=>S d*(N:ℝ)^(-α)) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=S d)).mul
      ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop)
  have he := eventual_transfer d D (finiteOmega d) c hd (finiteOmega_positive d hd) hc
    (fun N g=>SourceRigid hd α g) (source_theorem_1_2 d c hd hc hc1 D)
  filter_upwards [he, hsmall.eventually_le_const (gap_pos hd),eventually_ge_atTop 1] with N he hb hN
  intro hn
  refine le_trans (eventMass_mono _ LocalLaw.RegularGraph.weight_nonnegative ?_) (he hn)
  rintro g ⟨hg,hbad⟩
  exact ⟨hg,fun hr=>hbad (raw_bottom_of_rigid hd (by omega) α g hr hb)⟩
#print axioms gap_pos
#print axioms raw_bottom_of_rigid
#print axioms source_gap_overwhelming
end Vu.DefectActualHYBottomGap
