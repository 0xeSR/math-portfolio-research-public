import scripts.DefectHighHeightTraceMean
import scripts.DefectActualLogSeries
import Vu.DefectHighHeightSeries
import Mathlib.Tactic

/-! Exact fixed-high-height centered log determinant series error, using
actual finite trace and non-tree-center bounds. Kesten--McKay center
identification is a separate limiting comparison, not assumed here. -/
noncomputable section
open scoped Classical BigOperators
open Matrix LocalLaw
open Vu.DefectNBWalkTrace Vu.DefectHighHeightTraceMean
open Vu.DefectActualLogSeries Vu.DefectLogSeries Vu.DefectHighHeightSeries
namespace Vu.DefectHighHeightStart

def C (d : ℕ) : ℝ := ((8*(d+1)*(d-1)+16*(d*(d+2)+1) : ℕ):ℝ)
def R (d : ℕ) : ℝ := ((4*d*(d-1)^3 : ℕ):ℝ)
def coeff (H : ℝ) (k : ℕ) : ℝ :=
  (-1/2:ℝ)*(-1:ℝ)^(k+1)/((k+1:ℕ):ℝ)/(H^(2*(k+1)))
def ratio (d : ℕ) (H : ℝ) : ℝ := (R d/H)^2
def centeredCoeff {N d : ℕ} (g : LocalLaw.RegularGraph N d) (H : ℝ) (k : ℕ) : ℝ :=
  coeff H k * (((Matrix.trace (g.graph.adjMatrix ℕ ^ (2*(k+1))) : ℕ):ℝ) -
    ((N * treeReturnCount d (2*(k+1)) : ℕ):ℝ))

theorem coeff_abs_le (H : ℝ) (k : ℕ) (hH : 0<H) :
    |coeff H k|≤(1/2:ℝ)/(H^(2*(k+1))) := by
  have hk : 0<((k+1:ℕ):ℝ) := by positivity
  have hk1 : (1:ℝ)≤((k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  unfold coeff
  rw [abs_div,abs_div,abs_mul,abs_pow,abs_of_pos hk,abs_pow,
    abs_of_pos hH]
  norm_num
  have hhalf : (1/2:ℝ)/((k+1:ℕ):ℝ)≤1/2 := (div_le_iff₀ hk).2 (by linarith [hk1])
  have hh : |(1/2:ℝ)| / ((k:ℝ)+1) ≤ 1/2 := by simpa only [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2), Nat.cast_add, Nat.cast_one] using hhalf
  exact div_le_div_of_nonneg_right hh (by positivity)

theorem logSeriesTerm_eq_coeff (x H : ℝ) (k : ℕ) (hH : H≠0) :
    logSeriesTerm x H k=coeff H k*x^(2*(k+1)) := by
  unfold logSeriesTerm coeff
  have hneg : -(x/H)^2=(-1:ℝ)*(x/H)^2 := by ring
  rw [hneg,mul_pow,←pow_mul,div_pow]
  push_cast
  have hk : (k:ℝ)+1≠0 := by positivity
  field_simp [hH,hk] <;> ring_nf <;> simp

theorem ratio_nonneg (d : ℕ) (H : ℝ) : 0≤ratio d H := sq_nonneg _
theorem ratio_lt_one {d : ℕ} {H : ℝ} (hH : 0<H) (hR : R d < H) :
    ratio d H<1 := by
  have hR0 : 0≤R d := by unfold R; positivity
  have h : R d/H<1 := (div_lt_one hH).2 hR
  have hn : 0≤R d/H := div_nonneg hR0 hH.le
  unfold ratio
  nlinarith [mul_nonneg hn (sub_nonneg.mpr h.le)]

theorem coeff_mean_envelope {N d : ℕ} [Nonempty (LocalLaw.RegularGraph N d)]
    (hd : 3≤d) (hN : 0<N) (H : ℝ) (hH : 0<H) (k : ℕ) :
    (∑ g : LocalLaw.RegularGraph N d, |centeredCoeff g H k|)≤
      (Fintype.card (LocalLaw.RegularGraph N d):ℝ)*(C d*ratio d H/2)*(ratio d H)^k := by
  let l := 2*(k+1)
  have hcard : 0<(Fintype.card (LocalLaw.RegularGraph N d):ℝ) := by exact_mod_cast Fintype.card_pos
  have ht := expected_traceExcess_geometric (N:=N) (d:=d) l hd hN
  change (∑ g : LocalLaw.RegularGraph N d,
    (1/(Fintype.card (LocalLaw.RegularGraph N d):ℝ))*traceExcess g l)≤C d*(R d)^l at ht
  rw [←Finset.mul_sum,one_div,←div_eq_inv_mul] at ht
  have hsum : ∑ g : LocalLaw.RegularGraph N d, traceExcess g l ≤
      (Fintype.card (LocalLaw.RegularGraph N d):ℝ)*C d*(R d)^l := by
    have he := (div_le_iff₀ hcard).1 ht
    calc
      _ ≤ C d*(R d)^l*(Fintype.card (LocalLaw.RegularGraph N d):ℝ) := he
      _ = _ := by ring
  have h0 : 0≤∑ g : LocalLaw.RegularGraph N d, traceExcess g l :=
    Finset.sum_nonneg fun g _=>abs_nonneg _
  calc
    _ = |coeff H k| * (∑ g : LocalLaw.RegularGraph N d, traceExcess g l) := by
      simp_rw [centeredCoeff,abs_mul,traceExcess]
      rw [Finset.mul_sum]
    _ ≤ ((1/2:ℝ)/(H^l)) * ((Fintype.card (LocalLaw.RegularGraph N d):ℝ)*C d*(R d)^l) :=
      mul_le_mul (coeff_abs_le H k hH) hsum h0 (by positivity)
    _ = _ := by
      unfold ratio
      dsimp [l]
      rw [pow_mul H 2 (k+1),pow_mul (R d) 2 (k+1),div_pow,pow_succ]
      field_simp [hH.ne']; ring

theorem centered_series_mean_bound {N d : ℕ} [Nonempty (LocalLaw.RegularGraph N d)]
    (hd : 3≤d) (hN : 0<N) (H : ℝ) (hH : 0<H) (hR : R d < H) :
    (∑ g : LocalLaw.RegularGraph N d, |∑' k, centeredCoeff g H k|)/
        (Fintype.card (LocalLaw.RegularGraph N d):ℝ) ≤
      (C d*ratio d H/2)/(1-ratio d H) := by
  apply finite_average_abs_tsum_le (fun g k=>centeredCoeff g H k) _
    (ratio d H) (by unfold C ratio; positivity)
    (ratio_nonneg d H) (ratio_lt_one hH hR)
  exact coeff_mean_envelope hd hN H hH


def treePotential (d : ℕ) (H : ℝ) : ℝ :=
  Real.log H+∑' k, coeff H k*(treeReturnCount d (2*(k+1)):ℝ)

def asEndpoint {N d : ℕ} (g : LocalLaw.RegularGraph N d) :
    Vu.DefectUniformGraphEndpoint.RegularGraph N d := g

theorem nat_trace_eq_spectral {N d : ℕ} (g : LocalLaw.RegularGraph N d) (l : ℕ) :
    ((Matrix.trace (g.graph.adjMatrix ℕ ^ l) : ℕ):ℝ)=
      ∑ i, (Vu.DefectActualSpectralLog.actualEigenvalue (asEndpoint g) i)^l := by
  classical
  let f : ℕ→+*ℂ := Nat.castRingHom ℂ
  have hm : f.mapMatrix (g.graph.adjMatrix ℕ)=g.graph.adjMatrix ℂ := by
    ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp [f]
  have hp : f.mapMatrix (g.graph.adjMatrix ℕ ^ l)=g.graph.adjMatrix ℂ ^ l := by
    rw [map_pow,hm]
  have htrace : f (Matrix.trace (g.graph.adjMatrix ℕ ^ l))=
      Matrix.trace (g.graph.adjMatrix ℂ ^ l) := by
    rw [←hp]
    exact AddMonoidHom.map_trace f.toAddMonoidHom _
  have hre := congrArg Complex.re htrace
  rw [←actual_trace_power_spectral]
  simpa [f,asEndpoint,LocalLaw.RegularGraph.graph] using hre

theorem actual_logCoeff_eq_trace {N d : ℕ} (g : LocalLaw.RegularGraph N d)
    (H : ℝ) (hH : H≠0) (k : ℕ) :
    (∑ i,logSeriesTerm (Vu.DefectActualSpectralLog.actualEigenvalue (asEndpoint g) i) H k)=
      coeff H k * ((Matrix.trace (g.graph.adjMatrix ℕ ^ (2*(k+1))) : ℕ):ℝ) := by
  simp_rw [logSeriesTerm_eq_coeff _ H k hH,←Finset.mul_sum,nat_trace_eq_spectral]

theorem tree_count_le {N d : ℕ} (g : LocalLaw.RegularGraph N d) (hN : 0<N) (l : ℕ) :
    treeReturnCount d l≤d^l := by
  classical
  let v : Fin N := ⟨0,hN⟩
  have hlo : treeReturnCount d l≤(g.graph.adjMatrix ℕ ^ l) v v := by
    rw [adj_pow_radial_expansion g.graph d g.regular]
    exact eval_diagonal_lower g.graph _ v
  have hup : (g.graph.adjMatrix ℕ ^ l) v v≤∑ w : Fin N,(g.graph.adjMatrix ℕ ^ l) v w :=
    Finset.single_le_sum (f:=fun w : Fin N=>(g.graph.adjMatrix ℕ ^ l) v w)
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ v)
  rw [adj_pow_row_sum g.graph d g.regular] at hup
  exact hlo.trans hup

theorem tree_series_summable {N d : ℕ} (g : LocalLaw.RegularGraph N d) (hN : 0<N)
    (H : ℝ) (hH : 0<H) (hdH : (d:ℝ)<H) :
    Summable (fun k=>coeff H k*(treeReturnCount d (2*(k+1)):ℝ)) := by
  let r : ℝ := ((d:ℝ)/H)^2
  have hr : 0≤r := sq_nonneg _
  have hr1 : r<1 := by
    dsimp [r]
    have ha := (div_lt_one hH).2 hdH
    have hb : 0≤(d:ℝ)/H := by positivity
    nlinarith [mul_nonneg hb (sub_nonneg.mpr ha.le)]
  have hs : Summable (fun k : ℕ => (1/2:ℝ)*r^(k+1)) := by
    have hh := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr hr1)
    exact hh.mul_left (1/2:ℝ)
  apply Summable.of_norm_bounded _ hs
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤treeReturnCount d (2*(k+1)))]
  have hc := coeff_abs_le H k hH
  have ht : (treeReturnCount d (2*(k+1)):ℝ)≤(d:ℝ)^(2*(k+1)) := by
    exact_mod_cast tree_count_le g hN (2*(k+1))
  calc
    _ ≤ ((1/2:ℝ)/(H^(2*(k+1))))*(d:ℝ)^(2*(k+1)) :=
      mul_le_mul hc ht (by positivity) (by positivity)
    _ = _ := by
      dsimp [r]
      rw [pow_mul (d:ℝ) 2 (k+1),div_pow]
      ring

theorem actual_start_centered_series {N d : ℕ} (g : LocalLaw.RegularGraph N d)
    (hN : 0<N) (H : ℝ) (hH : 0<H) (hdH : (d:ℝ)<H) :
    Vu.DefectUniformGraphEndpoint.smoothedLogDet (asEndpoint g) H -
      (N:ℝ)*treePotential d H = ∑' k,centeredCoeff g H k := by
  have hspectral : Summable (fun k=>∑ i,logSeriesTerm
      (Vu.DefectActualSpectralLog.actualEigenvalue (asEndpoint g) i) H k) :=
    summable_sum (s := Finset.univ) (fun i _=>
      logSeries_summable _ H hH ((actualEigenvalue_abs_le_degree (asEndpoint g) i).trans_lt hdH))
  have hact : Summable (fun k=>coeff H k *
      ((Matrix.trace (g.graph.adjMatrix ℕ ^ (2*(k+1))) : ℕ):ℝ)) := by
    simpa only [actual_logCoeff_eq_trace g H hH.ne'] using hspectral
  have htree := tree_series_summable g hN H hH hdH
  have htreeN := htree.mul_left (N:ℝ)
  rw [actual_smoothedLogDet_large_series (asEndpoint g) H hH hdH]
  simp_rw [actual_logCoeff_eq_trace g H hH.ne']
  unfold treePotential
  rw [mul_add,←tsum_mul_left]
  have hcenter : (fun k=> coeff H k * ((Matrix.trace (g.graph.adjMatrix ℕ ^ (2*(k+1))) : ℕ):ℝ)-
      (N:ℝ)*(coeff H k*(treeReturnCount d (2*(k+1)):ℝ)))= fun k=>centeredCoeff g H k := by
    funext k
    unfold centeredCoeff
    push_cast
    ring
  calc
    _ = (∑' k,coeff H k*((Matrix.trace (g.graph.adjMatrix ℕ ^ (2*(k+1))) : ℕ):ℝ))-
        (∑' k,(N:ℝ)*(coeff H k*(treeReturnCount d (2*(k+1)):ℝ))) := by ring
    _ = ∑' k,centeredCoeff g H k := by
      rw [← Summable.tsum_sub hact htreeN,hcenter]

theorem actual_tree_center_mean_bound {N d : ℕ} [Nonempty (LocalLaw.RegularGraph N d)]
    (hd : 3≤d) (hN : 0<N) (H : ℝ) (hH : 0<H) (hdH : (d:ℝ)<H)
    (hR : R d < H) :
    (∑ g : LocalLaw.RegularGraph N d,
      |Vu.DefectUniformGraphEndpoint.smoothedLogDet (asEndpoint g) H-
        (N:ℝ)*treePotential d H|)/(Fintype.card (LocalLaw.RegularGraph N d):ℝ)≤
      (C d*ratio d H/2)/(1-ratio d H) := by
  simp_rw [actual_start_centered_series _ hN H hH hdH]
  exact centered_series_mean_bound hd hN H hH hR

#print axioms nat_trace_eq_spectral
#print axioms actual_logCoeff_eq_trace
#print axioms tree_count_le
#print axioms tree_series_summable
#print axioms actual_start_centered_series
#print axioms actual_tree_center_mean_bound

#print axioms coeff_abs_le
#print axioms logSeriesTerm_eq_coeff
#print axioms coeff_mean_envelope
#print axioms centered_series_mean_bound
end Vu.DefectHighHeightStart
