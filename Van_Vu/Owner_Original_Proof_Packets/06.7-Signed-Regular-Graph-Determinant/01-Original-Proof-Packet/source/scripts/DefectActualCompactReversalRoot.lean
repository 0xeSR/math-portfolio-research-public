import scripts.DefectActualMesoscopicBoundaryReference
import scripts.DefectActualMesoscopicTestBranch
/-! Fixed-positive-height reversible determinant test. The infinite-N
self-consistency polynomial has the EXACT unit root at the physical
Kesten--McKay center; its derivative stays nonzero on every compact
positive-height interval. -/
noncomputable section
open scoped Classical
open Vu.DefectUniformGraphEndpoint Vu.DefectKestenMcKayCavityGlue
namespace Vu.DefectActualCompactReversalRoot
def mu(d:ℕ)(η:ℝ):ℝ:=cavityU d η/(1+(cavityU d η)^2)
def bond(d:ℕ)(η:ℝ):ℝ:=1-2*(1-η*mu d η)/(d:ℝ)
def poly(d:ℕ)(η:ℝ)(w:ℂ):ℂ:=(1-2*(1+(η:ℂ)*Complex.I*w)/(d:ℂ))^2-4*w^2
def slope(d:ℕ)(η:ℝ):ℝ:=4*η*bond d η/(d:ℝ)+8*mu d η
theorem centre(d:ℕ)(η:ℝ)(hd:3≤d)(hη:0<η):
 bond d η=(1-(cavityU d η)^2)/(1+(cavityU d η)^2) ∧0<bond d η ∧0 < mu d η ∧0<slope d η:=by
 let u:=cavityU d η
 have hu:0<u:=Vu.DefectTransportCoefficient.cavityU_pos d η hd hη.le
 have hD:0<(d:ℝ):=Nat.cast_pos.mpr (by omega)
 have hd':3≤(d:ℝ):=by exact_mod_cast hd
 have h:=cavity_quadratic d η hd hη
 change η*u+((d:ℝ)-1)*u^2=1 at h
 have hq:bond d η=(1-u^2)/(1+u^2):=by
   unfold bond mu;change 1-2*(1-η*(u/(1+u^2)))/(d:ℝ)=_
   field_simp [hD.ne',(show 0<1+u^2 by positivity).ne'];linear_combination 2*(1+u^2)*h
 have hlt:u^2<1:=by nlinarith only [h,mul_pos hη hu,mul_nonneg (sub_nonneg.mpr hd') (sq_nonneg u)]
 have hb:0<bond d η:=by rw [hq];exact div_pos (sub_pos.mpr hlt) (by positivity)
 have hm:0 < mu d η:=div_pos hu (by positivity)
 exact ⟨hq,hb,hm,by dsimp [slope];positivity⟩
theorem unit(d:ℕ)(η:ℝ)(hd:3≤d)(hη:0<η):
 (bond d η)^2+4*(mu d η)^2=1:=by
 rw [(centre d η hd hη).1];unfold mu;field_simp;ring
theorem expand(d:ℕ)(η:ℝ)(hd:3≤d)(hη:0<η)(v:ℂ):
 poly d η ((mu d η:ℂ)*Complex.I+v)-1=
   -Complex.I*(slope d η:ℂ)*v+(-4*((η:ℂ)/(d:ℂ))^2-4)*v^2:=by
 have hb:1-2*(1-(η:ℂ)*(mu d η:ℂ))/(d:ℂ)=(bond d η:ℂ):=by unfold bond;push_cast;rfl
 have hq:((bond d η:ℂ))^2+4*((mu d η:ℂ))^2=1:=by exact_mod_cast unit d η hd hη
 have hl:(slope d η:ℂ)=4*(η:ℂ)*(bond d η:ℂ)/(d:ℂ)+8*(mu d η:ℂ):=by unfold slope;push_cast;rfl
 have A:(1-2*(1+(η:ℂ)*Complex.I*((mu d η:ℂ)*Complex.I+v))/(d:ℂ))=(bond d η:ℂ)-2*(η:ℂ)*Complex.I/(d:ℂ)*v:=by
   rw [←hb];ring_nf;simp only [Complex.I_sq];ring
 unfold poly;rw [A,hl];linear_combination (norm := (ring_nf;simp only [Complex.I_sq];ring)) hq
#print axioms centre
#print axioms unit
#print axioms expand
end Vu.DefectActualCompactReversalRoot
