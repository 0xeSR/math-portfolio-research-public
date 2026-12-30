import R198GraphMeter
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198Polynomial
open GilbertDPWork R198ListMeter R198CacheMeter R198ScanMeter R198RecoveryMeter R198RootMeter R198GraphMeter
open Lean.Grind
variable {V : Type} [DecidableEq V]
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def Mono2 (f : Nat→Nat→Nat) : Prop :=
  ∀ n N c C, n≤N → c≤C → f n c≤f N C

theorem mono_const (k : Nat) : Mono2 (fun _ _=>k) := by
  intro n N c C hn hc;exact Nat.le_refl _

theorem mono_n : Mono2 (fun n _=>n) := by intro n N c C hn hc;exact hn

theorem mono_c : Mono2 (fun _ c=>c) := by intro n N c C hn hc;exact hc

theorem mono_add {f g : Nat→Nat→Nat} (hf : Mono2 f) (hg : Mono2 g) :
    Mono2 (fun n c=>f n c+g n c) := by
  intro n N c C hn hc;exact Nat.add_le_add (hf n N c C hn hc) (hg n N c C hn hc)

theorem mono_mul {f g : Nat→Nat→Nat} (hf : Mono2 f) (hg : Mono2 g) :
    Mono2 (fun n c=>f n c*g n c) := by
  intro n N c C hn hc;exact Nat.mul_le_mul (hf n N c C hn hc) (hg n N c C hn hc)

theorem mono_sub_const {f : Nat→Nat→Nat} (hf : Mono2 f) (k : Nat) :
    Mono2 (fun n c=>f n c-k) := by
  intro n N c C hn hc;exact Nat.sub_le_sub_right (hf n N c C hn hc) k

theorem mono_comp {f g h : Nat→Nat→Nat} (hf : Mono2 f) (hg : Mono2 g) (hh : Mono2 h) :
    Mono2 (fun n c=>f (g n c) (h n c)) := by
  intro n N c C hn hc;exact hf _ _ _ _ (hg n N c C hn hc) (hh n N c C hn hc)

theorem rawBound_mono : Mono2 rawBound := by
  unfold rawBound
  have hC:=mono_add mono_c (mono_const 1)
  have hQ:=mono_mul mono_n hC
  exact mono_mul (mono_mul hC hQ) hQ

theorem rawListStep_mono : Mono2 rawListStepUpper := by
  unfold rawListStepUpper
  have hC:=mono_add mono_c (mono_const 1)
  have h1:=mono_mul (mono_const 2) hC
  have h2:=mono_mul mono_n (mono_add (mono_mul (mono_const 4) mono_n) (mono_const 3))
  have h3:=mono_mul (mono_const 2) (mono_mul mono_n mono_n)
  exact mono_add (mono_add (mono_add (mono_add (mono_add h1 h2) (mono_const 1)) h3) (mono_const 1)) (mono_const 1)

theorem rowUpper_mono : Mono2 R198CacheMeter.rowUpper := by
  unfold R198CacheMeter.rowUpper
  have hC:=mono_add mono_c (mono_const 1)
  have hQ:=mono_mul mono_n hC
  have hR:=mono_add rawBound_mono (mono_const 1)
  have h1:=mono_add (mono_mul hC (mono_comp rawListStep_mono hQ mono_c)) (mono_const 1)
  exact mono_add (mono_add h1 (mono_mul hR hR)) (mono_const 2)

theorem cacheUpper_mono : Mono2 R198CacheMeter.nodeUpper := by
  unfold R198CacheMeter.nodeUpper
  have hC:=mono_add mono_c (mono_const 1)
  exact mono_add (mono_add (mono_add (mono_mul hC rowUpper_mono) (mono_const 1))
    (mono_mul (mono_const 2) hC)) (mono_const 1)

theorem choiceUpper_mono : Mono2 choiceUpper := by
  unfold choiceUpper
  exact mono_add (mono_add (mono_mul (mono_const 2) (mono_add mono_c (mono_const 1)))
    (mono_mul (mono_const 4) mono_n)) (mono_const 10)

theorem seriesRow_mono : Mono2 seriesRowUpper := by
  unfold seriesRowUpper
  exact mono_add (mono_add (mono_mul (mono_const 2) (mono_add mono_c (mono_const 1)))
    (mono_mul mono_n (mono_add (mono_mul (mono_const 4) mono_n) (mono_const 3)))) (mono_const 3)

theorem seriesUpper_mono : Mono2 seriesUpper := by
  unfold seriesUpper
  have hC:=mono_add mono_c (mono_const 1)
  have hN:=mono_mul (mono_const 2) (mono_mul mono_n mono_n)
  exact mono_add (mono_add (mono_add (mono_mul hC (mono_add (mono_add seriesRow_mono hN) (mono_const 2))) (mono_const 1))
    (mono_mul (mono_const 2) hC)) (mono_const 1)

theorem recoveryUpper_mono : Mono2 recoveryNodeUpper := by
  unfold recoveryNodeUpper
  have hC:=mono_add mono_c (mono_const 1)
  have hQ:=mono_mul mono_n hC
  have h1:=mono_add (mono_add (mono_comp seriesUpper_mono hQ mono_c)
    (mono_mul (mono_const 4) hC)) (mono_const 2)
  have h2:=mono_mul (mono_add rawBound_mono hC)
    (mono_add (mono_comp choiceUpper_mono hQ mono_c) (mono_const 2))
  exact mono_add (mono_add h1 h2) (mono_const 2)

theorem rootUpper_mono : Mono2 rootUpper := by
  unfold rootUpper
  have hN:=mono_sub_const (mono_mul (mono_const 2) mono_n) 1
  have h1:=mono_mul hN (mono_add cacheUpper_mono (mono_const 1))
  have h2:=mono_mul hN (mono_add recoveryUpper_mono (mono_const 6))
  have h3:=mono_mul hN (mono_add (mono_mul (mono_const 2) mono_n) (mono_const 2))
  have h4:=mono_mul (mono_const 10) (mono_add mono_c (mono_const 1))
  have h5:=mono_mul (mono_const 2) mono_n
  exact mono_add (mono_add (mono_add (mono_add (mono_add h1 h2) h3) h4) h5) (mono_const 20)

theorem graphUpper_mono (b : Nat) : Mono2 (graphUpper b) := by
  unfold graphUpper
  have h1:=mono_add (mono_const (compileUpper b)) (mono_mul (mono_const 5) mono_n)
  have h2:=mono_mul (mono_sub_const (mono_mul (mono_const 2) mono_n) 1)
    (mono_add (mono_mul (mono_const 2) mono_n) (mono_const 3))
  exact mono_add (mono_add (mono_add h1 h2) rootUpper_mono) (mono_const 4)

theorem graph_direct_polynomial (_field : K) (L : List (List V)) (adj : V→V→Bool) (w : V→V→Nat)
    (io : Bool) (hSize : ∀ B∈L,B.length≤3) :
    (meterRepairBags L adj w io).2≤graphUpper L.length (6*L.length) (6*L.length) := by
  obtain ⟨N,C,hN,hC,h⟩:=meterRepairBags_bound (0:K) L adj w io hSize
  exact Nat.le_trans h (graphUpper_mono L.length N _ C _ hN (Nat.le_trans hC hN))

#print axioms mono_const
#print axioms mono_n
#print axioms mono_c
#print axioms mono_add
#print axioms mono_mul
#print axioms mono_sub_const
#print axioms mono_comp
#print axioms rawBound_mono
#print axioms rawListStep_mono
#print axioms rowUpper_mono
#print axioms cacheUpper_mono
#print axioms choiceUpper_mono
#print axioms seriesRow_mono
#print axioms seriesUpper_mono
#print axioms recoveryUpper_mono
#print axioms rootUpper_mono
#print axioms graphUpper_mono
#print axioms graph_direct_polynomial
end R198Polynomial

