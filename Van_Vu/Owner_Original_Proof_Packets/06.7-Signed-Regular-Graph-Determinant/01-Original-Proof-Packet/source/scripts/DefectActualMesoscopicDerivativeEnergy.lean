import scripts.DefectActualMesoscopicGraphSlope
import scripts.DefectActualMesoscopicHeightStep
/-! The differentiated X,Y,Z covariance controls the actual scaled
conditional marked derivatives. Heights are not differentiated inside
an uncontrolled event. -/
noncomputable section
open MeasureTheory Filter Set Matrix
open scoped BigOperators Classical Topology
open Vu.DefectActualMesoscopicCompression Vu.DefectActualMesoscopicPhysicalEnergy
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualEdgeResolventMoments
open Vu.DefectActualMesoscopicPhysicalSlope Vu.DefectActualSpectralLog
namespace Vu.DefectActualMesoscopicDerivativeEnergy
variable {N d:ℕ}
theorem entr(G:Graph N d)(η:ℝ)(hη:0<η)(i j:Fin 4)(s:Pair G):DifferentiableAt ℝ (fun t=>ent G t i j s) η:=by
 let H:=shifted_adjacency_hermitian G
 let U:Matrix (Fin N) (Fin N) ℂ:=H.eigenvectorUnitary
 let F:=fun (t:ℝ)=>∑k:Fin N,U (sites G s i) k*((H.eigenvalues k:ℂ)-(t:ℂ)*Complex.I)⁻¹*star (U (sites G s j) k)
 have he:(fun t=>ent G t i j s)=ᶠ[𝓝 η] F:=by
   filter_upwards [lt_mem_nhds hη] with t ht
   unfold ent shifted;rw [shifted_inverse_diagonalization _ H _ ht,Matrix.mul_apply];simp only [Matrix.mul_diagonal,Matrix.star_apply];rfl
 have hD(k:Fin N):DifferentiableAt ℝ (fun t:ℝ=>((H.eigenvalues k:ℂ)-(t:ℂ)*Complex.I)⁻¹) η:=by
   have h:=((hasDerivAt_const η (1:ℂ)).div (Vu.DefectActualMesoscopicRatioDerivative.factor (H.eigenvalues k) η) (shifted_eigenvalue_nonzero _ _ hη)).differentiableAt
   simpa only [one_div,Vu.DefectActualMesoscopicRatioDerivative.f] using h
 have hF:DifferentiableAt ℝ F η:=by
   unfold F;exact (HasDerivAt.sum (u:=Finset.univ) (fun k _=>(((hD k).hasDerivAt.const_mul (U (sites G s i) k)).mul_const (star (U (sites G s j) k))))).differentiableAt
 exact hF.congr_of_eventuallyEq he
variable {S:Type*}[Fintype S]
theorem avg (F:ℝ→S→ℂ)(η:ℝ)(hF:∀s,DifferentiableAt ℝ (fun t=>F t s) η):
 HasDerivAt (fun t=>𝔼 s:S,F t s) (𝔼 s:S,deriv (fun t=>F t s) η) η:=by
 simp only [Fintype.expect_eq_sum_div_card]
 exact (HasDerivAt.sum (u:=Finset.univ) (fun s _=>(hF s).hasDerivAt)).div_const _
def speed(F:ℝ→S→ℂ)(η:ℝ)(s:S):ℂ:=(η:ℂ)*deriv (fun t=>F t s) η
theorem raw (F:ℝ→S→ℂ)(η:ℝ)(hF:∀s,DifferentiableAt ℝ (fun t=>F t s) η)(s:S):
 cen (speed F η) s=(η:ℂ)*deriv (fun t=>cen (F t) s) η:=by
 unfold cen speed;rw [((hF s).hasDerivAt.sub (avg F η hF)).deriv,←Finset.mul_expect];ring
theorem ce(G:Graph N d)(η:ℝ)(hη:0<η)(i j:Fin 4)(s:Pair G):
 cen (speed (fun t=>ent G t i j) η) s=physical G η i j s:=raw _ _ (entr G η hη i j) s
theorem coords(G:Graph N d)(η:ℝ)(hη:0<η)(s:Pair G):
 let v:=fun i j=>speed (fun t=>ent G t i j) η s
 speed (X G) η s= -v 0 1-v 2 3+v 0 3+v 1 2 ∧
 speed (Y G) η s=v 0 0+v 2 2-2*v 0 2 ∧
 speed (Z G) η s=v 1 1+v 3 3-2*v 1 3:=by
 intro v
 have h(i j):= (entr G η hη i j s).hasDerivAt
 have hx:=(((((h 0 1).const_sub (1:ℂ)).sub (h 2 3)).add (h 0 3)).add (h 1 2)).deriv
 have hy:=(((h 0 0).add (h 2 2)).sub ((h 0 2).const_mul (2:ℂ))).deriv
 have hz:=(((h 1 1).add (h 3 3)).sub ((h 1 3).const_mul (2:ℂ))).deriv
 unfold speed v
 rw [show (fun t=>X G t s)=(fun t=>1-ent G t 0 1 s-ent G t 2 3 s+ent G t 0 3 s+ent G t 1 2 s) from funext (fun t=>(coord G t s).1)]
 rw [show (fun t=>Y G t s)=(fun t=>ent G t 0 0 s+ent G t 2 2 s-2*ent G t 0 2 s) from funext (fun t=>(coord G t s).2.1)]
 rw [show (fun t=>Z G t s)=(fun t=>ent G t 1 1 s+ent G t 3 3 s-2*ent G t 1 3 s) from funext (fun t=>(coord G t s).2.2)]
 rw [hx,hy,hz];simp only [speed];constructor
 · ring
 · constructor <;> ring
theorem actual(G:Graph N d)(η v₀:ℝ)(hN:0<N)(hd:0<d)(hη:0<η)
 (hv:∀i j:Fin 4,(𝔼 s:Pair G,‖physical G η i j s‖^2)≤v₀):
 ∀F∈({X G,Y G,Z G}:Set (ℝ→Pair G→ℂ)),(𝔼 s:Pair G,‖cen (speed F η) s‖^2)≤16*v₀:=by
 letI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
 let z:=fun i j=>physical G η i j
 have hn(i j:Fin 4):(𝔼 s:Pair G,‖-z i j s‖^2)≤v₀:=by simpa only [norm_neg] using hv i j
 have hX:=energy₄ (fun s=>-z 0 1 s) (fun s=>-z 2 3 s) (z 0 3) (z 1 2) v₀ (hn _ _) (hn _ _) (hv _ _) (hv _ _)
 have hY:=energy₄ (z 0 0) (z 2 2) (fun s=>-z 0 2 s) (fun s=>-z 0 2 s) v₀ (hv _ _) (hv _ _) (hn _ _) (hn _ _)
 have hZ:=energy₄ (z 1 1) (z 3 3) (fun s=>-z 1 3 s) (fun s=>-z 1 3 s) v₀ (hv _ _) (hv _ _) (hn _ _) (hn _ _)
 have hx(s:Pair G):cen (speed (X G) η) s= -z 0 1 s+-z 2 3 s+z 0 3 s+z 1 2 s:=by
   unfold cen;simp_rw [(coords G η hη _).1];simp only [Finset.expect_add_distrib,Finset.expect_sub_distrib,Finset.expect_neg_distrib]
   unfold z;repeat rw [←ce G η hη];unfold cen;ring
 have hy(s:Pair G):cen (speed (Y G) η) s=z 0 0 s+z 2 2 s+-z 0 2 s+-z 0 2 s:=by
   unfold cen;simp_rw [(coords G η hη _).2.1];simp only [Finset.expect_add_distrib,Finset.expect_sub_distrib,←Finset.mul_expect]
   unfold z;repeat rw [←ce G η hη];unfold cen;ring
 have hz(s:Pair G):cen (speed (Z G) η) s=z 1 1 s+z 3 3 s+-z 1 3 s+-z 1 3 s:=by
   unfold cen;simp_rw [(coords G η hη _).2.2];simp only [Finset.expect_add_distrib,Finset.expect_sub_distrib,←Finset.mul_expect]
   unfold z;repeat rw [←ce G η hη];unfold cen;ring
 intro F hF;rcases hF with (rfl|rfl|hF)
 · simpa only [hx] using hX
 · simpa only [hy] using hY
 · have e:F=Z G:=Set.mem_singleton_iff.mp hF;subst F;simpa only [hz] using hZ
#print axioms entr
#print axioms actual
end Vu.DefectActualMesoscopicDerivativeEnergy
