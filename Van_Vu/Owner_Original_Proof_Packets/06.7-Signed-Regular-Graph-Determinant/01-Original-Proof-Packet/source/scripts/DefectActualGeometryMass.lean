import scripts.DefectActualBicyclicFluxLimit
import scripts.DefectActualConditionedPhysicalMoment
/-! The *actual* graph-good fraction in the determinant ODE tends to one.
It is bounded below by one half at every sufficiently large admissible
size. This permits normalization of all true moments uniformly in height. -/
noncomputable section
open LocalLaw Filter
open scoped BigOperators Classical Topology
open Vu.DefectActualConditionedPhysicalMoment Vu.DefectGeometryConditionedBand Vu.DefectActualBicyclicFlux
namespace Vu.DefectActualGeometryMass
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem bad_expect {A:Type*} [Fintype A] (p:A→Prop):
 badFraction p=𝔼 s:A,if ¬p s then (1:ℝ) else 0:=by
 unfold badFraction;rw [Fintype.expect_eq_sum_div_card]
 congr 1
 let f:=fun s:A=>if ¬p s then (1:ℝ) else 0
 have hh:=Fintype.sum_subtype_add_sum_subtype (fun s:A=>¬p s) f
 have h₁:(∑s:{s//¬p s},f s.val)=(Fintype.card {s//¬p s}:ℝ):=by
   calc
     _=∑_:{s//¬p s},(1:ℝ):=Finset.sum_congr rfl (fun s _=>if_pos s.property)
     _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
 have h₂:(∑s:{s//¬¬p s},f s.val)=0:=Finset.sum_eq_zero (fun s _=>if_neg s.property)
 rw [h₁,h₂,add_zero] at hh;exact hh
theorem actual_bad (d:ℕ) (c:ℝ) (hd:3≤d) (hc:0≤c) (hc₁:c<1):
 Tendsto (fun N:ℕ=>badFraction (good (N:=N) (d:=d) (logarithmicRadius (c/4) d N))) atTop (𝓝 0):=by
 apply Metric.tendsto_nhds.2;intro ε hε
 filter_upwards [eventually_bicyclic_family_budget d c (ε/2) hd hc hc₁ (half_pos hε)] with N hb
 let R:=logarithmicRadius (c/4) d N
 have hh:=LocalLaw.RegularGraph.ball_excess_two_mass_bound (d:=d) R hb.1 (show 2≤d by omega) hb.2.1
 change dist (badFraction (good (N:=N) (d:=d) R)) 0<ε
 rw [bad_expect,Real.dist_eq,sub_zero,abs_of_nonneg (Finset.expect_nonneg (fun s _=>by split <;> norm_num)),source_mass]
 exact (hh.trans hb.2.2).trans_lt (half_lt_self hε)
theorem norm_fraction {A:Type*} [Fintype A] [Nonempty A] (p:A→Prop):‖fraction p‖=1-badFraction p:=by
 have hn:0<(Fintype.card A:ℝ):=by exact_mod_cast Fintype.card_pos
 have hc:Fintype.card {s//p s}+Fintype.card {s//¬p s}=Fintype.card A:=by rw [Fintype.card_subtype_compl];have hw:=Fintype.card_subtype_le p;omega
 have hc':(Fintype.card {s//p s}:ℝ)+(Fintype.card {s//¬p s}:ℝ)=(Fintype.card A:ℝ):=by exact_mod_cast hc
 unfold fraction badFraction;rw [norm_div,Complex.norm_natCast,Complex.norm_natCast]
 apply (eq_sub_iff_add_eq).mpr
 rw [←add_div,hc',div_self hn.ne']
theorem half (d:ℕ)(c:ℝ)(hd:3≤d)(hc:0≤c)(hc₁:c<1):
 ∀ᶠ N:ℕ in atTop,Nonempty (Graph N d)→1/2≤‖fraction (good (N:=N) (d:=d) (logarithmicRadius (c/4) d N))‖:=by
 filter_upwards [(actual_bad d c hd hc hc₁).eventually_le_const (by norm_num : (0:ℝ)<1/2)] with N hb
 intro h;letI:=h;rw [norm_fraction];linarith only [hb]
#print axioms bad_expect
#print axioms actual_bad
#print axioms norm_fraction
#print axioms half
end Vu.DefectActualGeometryMass
