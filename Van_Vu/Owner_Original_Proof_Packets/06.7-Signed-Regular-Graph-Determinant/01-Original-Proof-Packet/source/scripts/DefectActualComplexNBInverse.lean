import scripts.DefectActualNativeNBInverse
/-! The native coercivity theorem acts on the actual complex directed
cavity deviations, not just on real test vectors. The cavity-tree
parameter is a real nonnegative scalar at all positive imaginary heights. -/
noncomputable section
open Filter LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualNonbacktrackingCavity Vu.DefectUniformGraphEndpoint Vu.DefectActualHYGeometryTransfer
namespace Vu.DefectActualComplexNBInverse
variable {N d:ℕ}
abbrev Field:=Fin N→Fin N→ℂ
def B (G:LocalLaw.RegularGraph N d) (x:Field (N:=N)) (u v:Fin N):ℂ:=(∑w∈G.graph.neighborFinset u,x w u)-x v u
def energy (G:LocalLaw.RegularGraph N d) (x:Field (N:=N)):ℝ:=∑v,∑u∈G.graph.neighborFinset v,‖x u v‖^2
theorem split (G:LocalLaw.RegularGraph N d) (x:Field (N:=N)):
    energy G x=enorm2 G (fun u v=>(x u v).re)+enorm2 G (fun u v=>(x u v).im):=by
  have h(z:ℂ):‖z‖^2=z.re^2+z.im^2:=by rw [Complex.sq_norm,Complex.normSq_apply];ring
  simp only [energy,h,Finset.sum_add_distrib,enorm2];rfl
def good (g:LocalLaw.RegularGraph N d):Prop:=∀η:ℝ,0<η→∀x r:Field (N:=N),
    (∀u v,g.graph.Adj u v→x u v+(((cavityU d η)^2:ℝ):ℂ)*B g x u v=r u v)→
       energy g x≤Vu.DefectActualNativeNBInverse.factor d*energy g r
theorem of_real (G:LocalLaw.RegularGraph N d) (hg:Vu.DefectActualNativeNBInverse.good G):good G:=by
  intro η hη x r he
  have hr:=hg η hη (fun u v=>(x u v).re) (fun u v=>(r u v).re) (fun u v huv=>by
    have hw:=congrArg Complex.re (he u v huv)
    simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,B,Complex.sub_re,Complex.re_sum,nb,incoming] using hw)
  have hi:=hg η hη (fun u v=>(x u v).im) (fun u v=>(r u v).im) (fun u v huv=>by
    have hw:=congrArg Complex.im (he u v huv)
    simpa only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,B,Complex.sub_im,Complex.im_sum,nb,incoming] using hw)
  rw [split,split,mul_add];exact add_le_add hr hi
theorem overwhelming (d D:ℕ) (c:ℝ) (hd:3≤d) (hc:0<c) (hc1:c<1):
    ∀ᶠ N:ℕ in atTop,Nonempty (LocalLaw.RegularGraph N d)→
      mass (fun G:LocalLaw.RegularGraph N d=>Ω (logarithmicRadius (c/4) d N) G ∧ ¬good G)≤2/(N:ℝ)^D:=by
  filter_upwards [Vu.DefectActualNativeNBInverse.overwhelming d D c hd hc hc1] with N hw
  intro hG
  apply le_trans (eventMass_mono _ LocalLaw.RegularGraph.weight_nonnegative _) (hw hG)
  rintro G ⟨hΩ,hbad⟩
  exact ⟨hΩ,fun he=>hbad (of_real G he)⟩
#print axioms of_real
#print axioms overwhelming
end Vu.DefectActualComplexNBInverse
