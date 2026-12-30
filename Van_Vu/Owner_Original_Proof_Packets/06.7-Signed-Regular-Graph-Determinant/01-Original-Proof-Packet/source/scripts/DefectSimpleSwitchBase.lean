import scripts.DefectActualRegularSwitchLaw
import scripts.DefectActualSpectralLog
import Vu.DefectDeterminantRatio
import Vu.DefectMicroscopicTransfer
import Mathlib.Tactic

/-!
STATUS: source draft, not yet independently elaborated. Do not count as passing.

# Actual simple-graph rank-two switch, determinant compression and cap

Uses the actual accepted graph switch of LocalLaw.SimpleSwitching, not
an assumed perturbation identity or a configuration with loops. The
oriented mark ordering is (ab,ce) -> (ae,cb). With u=e_a−e_c and
w=e_e−e_b, the adjacency update is u w^T+w u^T. It gives the exact
manuscript determinant polynomial and universal forward/reverse log cap.
-/
noncomputable section
open scoped BigOperators Classical
open Matrix
namespace Vu.DefectActualSimpleSwitchRatio
open Vu.DefectUniformGraphEndpoint Vu.DefectActualRegularSwitchLaw
  Vu.DefectActualSpectralLog Vu.DefectDeterminantRatio

def basis {V : Type*} (x : V) : V→ℂ := fun i=>if i=x then 1 else 0

def difference {V : Type*} (x y : V) : V→ℂ := basis x-basis y

def updateU {V : Type*} (a b c e : V) : Matrix V (Fin 2) ℂ :=
  fun i k=>if k=0 then difference a c i else difference e b i

def updateV {V : Type*} (a b c e : V) : Matrix (Fin 2) V ℂ :=
  fun k i=>if k=0 then difference e b i else difference a c i

theorem updateUV_entry {V : Type*} (a b c e i j : V) :
    (updateU a b c e*updateV a b c e) i j=
      difference a c i*difference e b j+difference e b i*difference a c j := by
  simp [Matrix.mul_apply,Fin.sum_univ_two,updateU,updateV]

/-- Exact actual simple switched adjacency matrix, all rows and columns.
This discharges the graph-specific rank-two factorization. -/
theorem simpleSwitch_adjMatrix {V : Type*} (G : SimpleGraph V) (a b c e : V)
    (h : LocalLaw.SimpleSwitchingAdmissible G a b c e) :
    (LocalLaw.simpleSwitch G a b c e).adjMatrix ℂ=
      G.adjMatrix ℂ+updateU a b c e*updateV a b c e := by
  have hab := h.ab_ne
  have hac := h.ac_ne
  have hae := h.ad_ne
  have hbc := h.bc_ne
  have hbe := h.bd_ne
  have hce := h.cd_ne
  ext i j
  rw [Matrix.add_apply,updateUV_entry,SimpleGraph.adjMatrix_apply,SimpleGraph.adjMatrix_apply]
  by_cases hi : i=a
  · subst i
    rw [h.adj_a]
    by_cases hb : j=b
    · subst j
      simp [difference,basis,hab,hab.symm,hac,hac.symm,hae,hae.symm,hbc,hbc.symm,
        hbe,hbe.symm,hce,hce.symm,h.old_ab]
    · by_cases he : j=e
      · subst j
        simp [difference,basis,hab,hab.symm,hac,hac.symm,hae,hae.symm,hbc,hbc.symm,
          hbe,hbe.symm,hce,hce.symm,h.new_ad]
      · simp [difference,basis,hab,hab.symm,hac,hac.symm,hae,hae.symm,hb,he]
  · by_cases hi' : i=b
    · subst i
      rw [h.adj_b]
      by_cases ha : j=a
      · subst j
        simp [difference,basis,hab,hab.symm,hac,hac.symm,hae,hae.symm,hbc,hbc.symm,
          hbe,hbe.symm,hce,hce.symm,h.old_ab.symm]
      · by_cases hc : j=c
        · subst j
          simp [difference,basis,hab,hab.symm,hac,hac.symm,hae,hae.symm,hbc,hbc.symm,
            hbe,hbe.symm,hce,hce.symm,h.new_bc]
        · simp [difference,basis,hab,hab.symm,hbc,hbc.symm,hbe,hbe.symm,ha,hc]
    · by_cases hi'' : i=c
      · subst i
        rw [h.adj_c]
        by_cases he : j=e
        · subst j
          simp [difference,basis,hab,hab.symm,hac,hac.symm,hae,hae.symm,hbc,hbc.symm,
            hbe,hbe.symm,hce,hce.symm,h.old_cd]
        · by_cases hb : j=b
          · subst j
            have hnew : ¬G.Adj c b := fun H=>h.new_bc H.symm
            simp [difference,basis,hab,hab.symm,hac,hac.symm,hae,hae.symm,hbc,hbc.symm,
              hbe,hbe.symm,hce,hce.symm,hnew]
          · simp [difference,basis,hac,hac.symm,hbc,hbc.symm,hce,hce.symm,he,hb]
      · by_cases hi''' : i=e
        · subst i
          rw [h.adj_d]
          by_cases hc : j=c
          · subst j
            simp [difference,basis,hab,hab.symm,hac,hac.symm,hae,hae.symm,hbc,hbc.symm,
              hbe,hbe.symm,hce,hce.symm,h.old_cd.symm]
          · by_cases ha : j=a
            · subst j
              have hnew : ¬G.Adj e a := fun H=>h.new_ad H.symm
              simp [difference,basis,hab,hab.symm,hac,hac.symm,hae,hae.symm,hbc,hbc.symm,
                hbe,hbe.symm,hce,hce.symm,hnew]
            · simp [difference,basis,hae,hae.symm,hbe,hbe.symm,hce,hce.symm,hc,ha]
        · rw [h.adj_away i j hi hi' hi'' hi''']
          simp [difference,basis,hi,hi',hi'',hi''']

def shifted {N d : ℕ} (g : RegularGraph N d) (η : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  g.val.adjMatrix ℂ-((η:ℂ)*Complex.I) • (1:Matrix (Fin N) (Fin N) ℂ)

def simpleU {N d : ℕ} (s : Proposal N d) : Matrix (Fin N) (Fin 2) ℂ :=
  updateU (a s) (b s) (c s) (e s)

def simpleV {N d : ℕ} (s : Proposal N d) : Matrix (Fin 2) (Fin N) ℂ :=
  updateV (a s) (b s) (c s) (e s)

/-- The actual accepted adjacency difference has rank at most two.
Combined with the source Hermitian trace-rank theorem this gives the
uniform deterministic scalar resolvent shift needed by reversible tails. -/
theorem actual_switch_rank_le_two {N d : ℕ} (s : Proposal N d) (h : Admissible s) :
    (((switchedGraph s h).val.adjMatrix ℂ)-(graphOf s).val.adjMatrix ℂ).rank≤2 := by
  have H : (switchedGraph s h).val.adjMatrix ℂ-(graphOf s).val.adjMatrix ℂ=
      simpleU s*simpleV s := by
    change (LocalLaw.simpleSwitch (graphOf s).val (a s) (b s) (c s) (e s)).adjMatrix ℂ-_= _
    rw [simpleSwitch_adjMatrix _ _ _ _ _ h]
    unfold simpleU simpleV
    abel
  rw [H]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width (simpleU s))

theorem actual_shift_switch {N d : ℕ} (s : Proposal N d) (h : Admissible s) (η : ℝ) :
    shifted (switchedGraph s h) η=shifted (graphOf s) η+simpleU s*simpleV s := by
  unfold shifted simpleU simpleV
  change (LocalLaw.simpleSwitch (graphOf s).val (a s) (b s) (c s) (e s)).adjMatrix ℂ-_
    = _
  rw [simpleSwitch_adjMatrix _ _ _ _ _ h]
  abel

theorem shifted_det_nonzero {N d : ℕ} (g : RegularGraph N d) (η : ℝ) (hη : 0<η) :
    (shifted g η).det≠0 := by
  unfold shifted
  rw [shifted_det_eq_prod _ (shifted_adjacency_hermitian g)]
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>shifted_eigenvalue_nonzero _ η hη)

def forwardCompression {N d : ℕ} (s : Proposal N d) (η : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1+simpleV s*(shifted (graphOf s) η)⁻¹*simpleU s

def reverseCompression {N d : ℕ} (s : Proposal N d) (h : Admissible s) (η : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1+(-simpleV s)*(shifted (switchedGraph s h) η)⁻¹*simpleU s

theorem actual_switch_log_increment {N d : ℕ} (s : Proposal N d) (h : Admissible s)
    (η : ℝ) (hη : 0<η) :
    smoothedLogDet (switchedGraph s h) η-smoothedLogDet (graphOf s) η=
      Real.log ‖(forwardCompression s η).det‖ := by
  let M:=shifted (graphOf s) η
  let U:=simpleU s
  let V0:=simpleV s
  have hm : M.det≠0 := shifted_det_nonzero (graphOf s) η hη
  have hnew : (M+U*V0).det≠0 := by
    change (shifted (graphOf s) η+simpleU s*simpleV s).det≠0
    rw [←actual_shift_switch s h η]
    exact shifted_det_nonzero (switchedGraph s h) η hη
  change Real.log ‖(shifted (switchedGraph s h) η).det‖-Real.log ‖M.det‖=_
  rw [actual_shift_switch s h η]
  exact logdet_increment M M⁻¹ U V0 (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm)) hm hnew

theorem actual_switch_ratio_reversal {N d : ℕ} (s : Proposal N d) (h : Admissible s)
    (η : ℝ) (hη : 0<η) :
    (forwardCompression s η).det*(reverseCompression s h η).det=1 := by
  let M:=shifted (graphOf s) η
  let M':=shifted (switchedGraph s h) η
  let U:=simpleU s
  let V0:=simpleV s
  have hm : M.det≠0 := shifted_det_nonzero (graphOf s) η hη
  have hm' : M'.det≠0 := shifted_det_nonzero (switchedGraph s h) η hη
  have hs : M'=M+U*V0 := actual_shift_switch s h η
  have hnew : (M+U*V0).det≠0 := by rw [←hs];exact hm'
  have hk' : (M+U*V0)*M'⁻¹=1 := by
    rw [←hs];exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm')
  exact reversed_ratio_product M M⁻¹ M'⁻¹ U V0
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm)) hk' hm hnew

#print axioms simpleSwitch_adjMatrix
#print axioms actual_shift_switch
#print axioms actual_switch_rank_le_two
#print axioms actual_switch_log_increment
#print axioms actual_switch_ratio_reversal
end Vu.DefectActualSimpleSwitchRatio
