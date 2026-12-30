module

public import Vu.StubbornSubspaceEntropy
public import Vu.StubbornSlackEncoding
public import Vu.StubbornGaussianBlocks
public import Vu.StubbornGridCell

@[expose] public section

/-! Exact encoded span and weighted grid-fiber count for one dyadic
density/rank/slack class. All subspaces are counted by the explicit
finite entropy theorem; all points per subspace are bounded by an
injective coordinate projection. -/
namespace Vu.StubbornSlackClassCount

open Module Finset
open scoped BigOperators
open Vu.StubbornProjectionExistence
open Vu.StubbornSlackEncoding
open Vu.StubbornSubspaceEntropy
open Vu.StubbornInterpolationCount (CompressionScheme)
noncomputable section

variable {k m : ℕ}

theorem signR_values (b : Bool) : signR b = -1 ∨ signR b = 1 := by
  cases b <;> norm_num [signR,signZ]

theorem signR_injective : Function.Injective signR := by
  intro a b h
  cases a <;> cases b <;> simp_all [signR,signZ] <;> norm_num at *

def relationFinset (t : Fin k → ℤ) (R : ℤ) : Finset (Fin k → ℝ) := by
  classical
  exact (Finset.univ : Finset (relationWords t R)).image
    (fun b i => signR (b.val i))

theorem relationFinset_card (t : Fin k → ℤ) (R : ℤ) :
    (relationFinset t R).card = Fintype.card (relationWords t R) := by
  classical
  have hi : Function.Injective (fun b : relationWords t R => fun i => signR (b.val i)) := by
    intro a b he
    apply Subtype.ext
    funext i
    exact signR_injective (congrFun he i)
  rw [relationFinset, Finset.card_image_of_injective _ hi, Finset.card_univ]

theorem relationFinset_coe (t : Fin k → ℤ) (R : ℤ) :
    (↑(relationFinset t R) : Set (Fin k → ℝ)) = relationSet t R := by
  classical
  ext x
  simp [relationFinset, relationSet]

/-- Exact dyadic loss: the doubled strict lower bound also handles the
one-point class without using negative natural exponents. -/
theorem exists_dyadic_density_loss (s r : ℕ) (hs : 0 < s) (hmax : s ≤ 2^r) :
    ∃ u ≤ r, s ≤ 2^(r-u) ∧ 2^(r-u) < 2*s := by
  let l := Nat.clog 2 s
  have hl : l ≤ r := (Nat.clog_le_iff_le_pow (by decide : 1 < (2:ℕ))).mpr hmax
  refine ⟨r-l, Nat.sub_le _ _, ?_, ?_⟩
  · rw [Nat.sub_sub_self hl]
    exact Nat.le_pow_clog (by decide) s
  · rw [Nat.sub_sub_self hl]
    by_cases h1 : s ≤ 1
    · have hs1 : s = 1 := by omega
      simp [l, hs1]
    · have hp := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (show 1 < s by omega)
      have hpos := Nat.clog_pos (b := 2) (by decide) (show 1 < s by omega)
      change 0 < l at hpos
      have he : l = l.pred+1 := (Nat.succ_pred_eq_of_pos hpos).symm
      change 2^l.pred < s at hp
      calc
        2^l = 2^l.pred*2 := by conv_lhs => rw [he, pow_succ]
        _ < 2*s := by omega

theorem relation_dyadic_density_loss (t : Fin k → ℤ) (R : ℤ)
    (hs : 0 < Fintype.card (relationWords t R)) :
    ∃ u ≤ Module.finrank ℝ (Submodule.span ℝ (relationSet t R)),
      Fintype.card (relationWords t R) ≤
        2^(Module.finrank ℝ (Submodule.span ℝ (relationSet t R))-u) ∧
      2^(Module.finrank ℝ (Submodule.span ℝ (relationSet t R))-u) <
        2*Fintype.card (relationWords t R) := by
  classical
  apply exists_dyadic_density_loss _ _ hs
  rw [← relationFinset_card t R, ← relationFinset_coe t R]
  apply card_sign_cube_intersection_le
  · intro x hx
    exact Submodule.subset_span hx
  · intro x hx i
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    exact signR_values (b.val i)

variable {t : Fin k → ℤ} {R : ℤ}

def codedVec (bc : codedWords (m := m) t R) : Fin (k+(m+2)) → ℝ :=
  Fin.append (fun i => signR (bc.val.1 i)) (Fin.cons 1 (fun j => signR (bc.val.2 j)))

theorem codedVec_injective (t : Fin k → ℤ) (R : ℤ) :
    Function.Injective (codedVec (m := m) (t := t) (R := R)) := by
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · funext i
    apply signR_injective
    have hi := congrFun h (Fin.castAdd (m+2) i)
    simpa [codedVec] using hi
  · funext j
    apply signR_injective
    have hj := congrFun h (Fin.natAdd k j.succ)
    simpa [codedVec] using hj

theorem codedVec_sign (bc : codedWords (m := m) t R) (i : Fin (k+(m+2))) :
    codedVec bc i = -1 ∨ codedVec bc i = 1 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa [codedVec] using signR_values (bc.val.1 j)
  · refine Fin.cases ?_ (fun a => ?_) j
    · simp [codedVec]
    · simpa [codedVec] using signR_values (bc.val.2 a)

def codedFinset (m : ℕ) (t : Fin k → ℤ) (R : ℤ) : Finset (Fin (k+(m+2)) → ℝ) := by
  classical
  exact (Finset.univ : Finset (codedWords (m := m) t R)).image codedVec

def codedSpan (m : ℕ) (t : Fin k → ℤ) (R : ℤ) : Submodule ℝ (Fin (k+(m+2)) → ℝ) :=
  Submodule.span ℝ (↑(codedFinset m t R) : Set (Fin (k+(m+2)) → ℝ))

def tailCoeff (m : ℕ) : Fin (m+2) → ℝ :=
  Fin.cons 1 (fun j : Fin (m+1) => -((2:ℝ)^(j:ℕ)))

def fullNormal (m : ℕ) (t : Fin k → ℤ) : Fin (k+(m+2)) → ℝ :=
  Fin.append (fun i => 2*(t i : ℝ)) (tailCoeff m)

theorem codedVec_dot_zero (bc : codedWords (m := m) t R) :
    ∑ i, fullNormal m t i * codedVec bc i = 0 := by
  rw [Fin.sum_univ_add]
  simp only [fullNormal,codedVec,Fin.append_left,Fin.append_right]
  rw [Fin.sum_univ_succ]
  simp only [tailCoeff,Fin.cons_zero,Fin.cons_succ,one_mul,neg_mul,sum_neg_distrib]
  have hr : (2:ℝ) * (Vu.StubbornSlackEncoding.residual t bc.val.1 : ℝ) =
      ∑ i : Fin k, 2*(t i : ℝ)*signR (bc.val.1 i) := by
    simp only [Vu.StubbornSlackEncoding.residual,Int.cast_sum,Int.cast_mul,signR,mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hs : (signWeight bc.val.2 : ℝ) =
      ∑ i : Fin (m+1), (2:ℝ)^(i:ℕ)*signR (bc.val.2 i) := by
    simp only [signWeight,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,signR,signZ]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hcode : (signWeight bc.val.2 : ℝ) = 2*(Vu.StubbornSlackEncoding.residual t bc.val.1 : ℝ)+1 := by
    exact_mod_cast bc.property.2
  rw [← hr, ← hs]
  linarith

theorem codedSpan_annihilated (m : ℕ) (t : Fin k → ℤ) (R : ℤ) :
    ∀ v ∈ codedSpan m t R, (∑ i, fullNormal m t i * v i) = 0 := by
  let f := coordDualEquiv (K := ℝ) (fullNormal m t)
  have hsub : codedSpan m t R ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨bc,_,rfl⟩ := Finset.mem_image.mp hv
    change codedVec bc ∈ LinearMap.ker f
    rw [LinearMap.mem_ker]
    exact (coordDualEquiv_apply _ _).trans (codedVec_dot_zero bc)
  intro v hv
  have hzero : f v = 0 := LinearMap.mem_ker.mp (hsub hv)
  simpa [f,coordDualEquiv_apply] using hzero

theorem codedFinset_subset_signCube (m : ℕ) (t : Fin k → ℤ) (R : ℤ) :
    codedFinset m t R ⊆ signCubeIntersection (codedSpan m t R) := by
  classical
  intro x hx
  have hxSpan : x ∈ codedSpan m t R := Submodule.subset_span hx
  obtain ⟨bc,_,rfl⟩ := Finset.mem_image.mp hx
  exact (mem_signCubeIntersection_iff _ _).mpr ⟨codedVec_sign bc,hxSpan⟩

theorem codedSpan_sign_spanning (m : ℕ) (t : Fin k → ℤ) (R : ℤ) :
    Submodule.span ℝ (↑(signCubeIntersection (codedSpan m t R)) : Set (Fin (k+(m+2)) → ℝ)) =
      codedSpan m t R := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    exact (mem_signCubeIntersection_iff _ _).mp hx |>.2
  · exact Submodule.span_mono (codedFinset_subset_signCube m t R)

theorem codedSpan_sign_card (m : ℕ) (t : Fin k → ℤ) (R : ℤ) (hR : R < (2:ℤ)^m) :
    Fintype.card (relationWords t R) ≤ (signCubeIntersection (codedSpan m t R)).card := by
  classical
  rw [relation_card_preserved m t R hR, ← Finset.card_univ]
  rw [← Finset.card_image_of_injective Finset.univ (codedVec_injective (m := m) t R)]
  exact Finset.card_le_card (codedFinset_subset_signCube m t R)

theorem codedSpan_projection (m : ℕ) (t : Fin k → ℤ) (R : ℤ) (hR : R < (2:ℤ)^m) :
    (codedSpan m t R).map (firstBlock ℝ k (m+2)) = Submodule.span ℝ (relationSet t R) := by
  classical
  unfold codedSpan
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨bc,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨⟨bc.val.1,bc.property.1⟩, by funext i; simp [firstBlock,codedVec,relationCodeEquiv]⟩
  · rintro ⟨b,rfl⟩
    let bc := relationCodeEquiv m t R hR b
    have hbc : bc.val.1 = b.val := by
      change ((relationCodeEquiv m t R hR).toFun b).val.1 = b.val
      rw [relationCodeEquiv]
    exact ⟨codedVec bc, Finset.mem_image.mpr ⟨bc,Finset.mem_univ _,rfl⟩, by funext i; simp [firstBlock,codedVec,hbc]⟩

theorem coded_rank_bounds (m : ℕ) (t : Fin k → ℤ) (R : ℤ) (hR : R < (2:ℤ)^m) :
    Module.finrank ℝ (Submodule.span ℝ (relationSet t R)) ≤ Module.finrank ℝ (codedSpan m t R) ∧
    Module.finrank ℝ (codedSpan m t R) ≤
      Module.finrank ℝ (Submodule.span ℝ (relationSet t R)) + (m+2) := by
  have h := firstBlock_finrank_bounds (k := k) (l := m+2) (codedSpan m t R)
  rw [codedSpan_projection m t R hR] at h
  exact h

theorem dyadic_encoded_density {s r r' u : ℕ}
    (hrr : r ≤ r') (hlo : 2^(r-u) < 2*s) :
    2^(r'-(u+1+r'-r)) ≤ s := by
  have he : r'-(u+1+r'-r) = r-(u+1) := by omega
  rw [he]
  by_cases h : r ≤ u
  · have h0 : r-(u+1) = 0 := by omega
    rw [h0,pow_zero]
    have hp : 0 < 2^(r-u) := by positivity
    omega
  · have h1 : r-u = r-(u+1)+1 := by omega
    rw [h1,pow_succ] at hlo
    omega

/-- One finite rank/density class. The same normal tail is used for all
grid indices; each index belongs to the entropy-counted encoded span
and to its affine solution set, with d=k-r free coordinates. -/
theorem weighted_slack_class_count {r r' u : ℕ}
    (scheme : CompressionScheme r' 8) (m : ℕ) (R : ℤ) (hR : R < (2:ℤ)^m)
    (hr' : r' ≤ k+(m+2)) (hrr : r ≤ r')
    (S : Finset (Fin k → ℤ))
    (hr : ∀ t ∈ S, Module.finrank ℝ (Submodule.span ℝ (relationSet t R)) = r)
    (hRank : ∀ t ∈ S, Module.finrank ℝ (codedSpan m t R) = r')
    (hlo : ∀ t ∈ S, 2^(r-u) < 2*Fintype.card (relationWords t R))
    (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    (∑ t ∈ S, ∏ i, Vu.StubbornGaussianBlocks.g a (t i).natAbs) ≤
      (2:ℝ)^(entropyExponent8 (k+(m+2)) r' (u+1+r'-r)) * (8/a)^(k-r) := by
  classical
  let C := denseSignSubspacesIn (k+(m+2)) r' (u+1+r'-r)
  let f := fun t : Fin k → ℤ => codedSpan m t R
  let fiber := fun U => S.filter (fun t => f t = U)
  let weight := fun t : Fin k → ℤ => ∏ i, Vu.StubbornGaussianBlocks.g a (t i).natAbs
  have hC : ∀ t ∈ S, f t ∈ C := by
    intro t ht
    exact (mem_denseSignSubspacesIn _ _ _).mpr
      ⟨codedSpan_sign_spanning m t R,hRank t ht,
       (dyadic_encoded_density hrr (hlo t ht)).trans (codedSpan_sign_card m t R hR)⟩
  have hF : ∀ U ∈ C, (∑ t ∈ fiber U, weight t) ≤ (8/a)^(k-r) := by
    intro U _
    by_cases hne : (fiber U).Nonempty
    · obtain ⟨t₀,ht₀⟩ := hne
      have hU : f t₀ = U := (Finset.mem_filter.mp ht₀).2
      have hproj : Module.finrank ℝ (U.map (firstBlock ℝ k (m+2))) = r := by
        rw [← hU]
        change Module.finrank ℝ ((codedSpan m t₀ R).map _) = r
        rw [codedSpan_projection m t₀ R hR]
        exact hr t₀ (Finset.mem_filter.mp ht₀).1
      obtain ⟨p,hp⟩ := integer_slack_grid_projection U (tailCoeff m) 2 (by norm_num) hproj
      have hi : Set.InjOn (Vu.StubbornGridProjection.project p) (↑(fiber U) : Set (Fin k → ℤ)) := by
        intro x hx y hy he
        have hnormal (t : Fin k → ℤ) (ht : t ∈ fiber U) :
            ∀ v ∈ U, (∑ i, fullNormal m t i * v i) = 0 := by
          rw [← (Finset.mem_filter.mp ht).2]
          exact codedSpan_annihilated m t R
        exact hp (hnormal x hx) (hnormal y hy) he
      exact Vu.StubbornGaussianBlocks.projected_gaussian_grid_bound p a ha ha1 _ hi
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
      positivity
  have hfilt : S.filter (fun t => f t ∈ C) = S := Finset.filter_true_of_mem hC
  have hcount : (C.card : ℝ) ≤ (2:ℝ)^(entropyExponent8 (k+(m+2)) r' (u+1+r'-r)) := by
    exact_mod_cast denseSignSubspacesIn_card8 scheme (k+(m+2)) (u+1+r'-r) hr'
  calc
    _ = ∑ t ∈ S.filter (fun t => f t ∈ C), weight t := by rw [hfilt]
    _ = ∑ U ∈ C, ∑ t ∈ fiber U, weight t :=
      (Finset.sum_fiberwise_eq_sum_filter S C f weight).symm
    _ ≤ ∑ _U ∈ C, (8/a)^(k-r) := Finset.sum_le_sum hF
    _ = (C.card : ℝ) * (8/a)^(k-r) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)

/-- Algebra of the normalized kth-moment factor after the Gaussian
grid estimate. Here s=√n in the application, and κ is the real grid
dimension parameter k. -/
theorem gaussian_class_normalization (N s κ : ℝ)
    (hN : N ≠ 0) (hs : s ≠ 0) (hκ : κ ≠ 0) (d r : ℕ) :
    (N*s)^(d+r) * (1/(N*κ))^(d+r) * (8/(s/(N*κ)))^d =
      (8:ℝ)^d * N^d * (s/κ)^r := by
  let h : ℝ := 1/(N*κ)
  have hh : h ≠ 0 := by dsimp [h]; positivity
  have hscale : s/(N*κ) = s*h := by dsimp [h]; ring
  rw [hscale]
  change (N*s)^(d+r) * h^(d+r) * (8/(s*h))^d = _
  calc
    _ = (8:ℝ)^d * ((N*s)^(d+r)*h^r*(1/s)^d) := by
      have he : (8/(s*h))^d = 8^d/(s^d*h^d) := by rw [div_pow,mul_pow]
      have ht : (1/s)^d = 1/s^d := one_div_pow s d
      rw [pow_add h d r, he, ht]
      field_simp <;> ring
    _ = (8:ℝ)^d * (N^d*(s/κ)^r) := by
      rw [show (N*s)^(d+r)*h^r*(1/s)^d = N^d*(s/κ)^r from
        Vu.StubbornGridCell.exact_normalization N s κ hN hs hκ d r]
    _ = _ := by ring

/-- Combine the density factor 2^(-n(d+u+j/2)) with the N^d
normalization, keeping all powers integral (√2 carries j/2). -/
theorem kernel_class_normalization (N C : ℝ) (n d u j : ℕ) :
    N^d * (C / ((2:ℝ)^(d+u)*(Real.sqrt 2)^j))^n =
      (N/(2:ℝ)^n)^d * (C / ((2:ℝ)^u*(Real.sqrt 2)^j))^n := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [pow_add (2:ℝ) d u, div_pow, div_pow, div_pow]
  rw [show (((2:ℝ)^d * (2:ℝ)^u)*(Real.sqrt 2)^j)^n =
    ((2:ℝ)^n)^d * (((2:ℝ)^u)*(Real.sqrt 2)^j)^n from by
      rw [mul_assoc,mul_pow,← pow_mul, Nat.mul_comm d n, pow_mul]]
  field_simp

/-- The actual per-class normalized kth-moment majorant corresponding to
(7), with explicit finite entropy exponent. The cell majorant assumes the
ordinary Gaussian grid estimate and the shell-selected kernel bound;
those are established separately. No asymptotic o(·) is hidden here. -/
theorem normalized_slack_class_count {r r' u : ℕ}
    (scheme : CompressionScheme r' 8) (m : ℕ) (R : ℤ) (hR : R < (2:ℤ)^m)
    (hr' : r' ≤ k+(m+2)) (hrr : r ≤ r') (hrk : r ≤ k) (hk : 0 < k)
    (S : Finset (Fin k → ℤ))
    (hr : ∀ t ∈ S, Module.finrank ℝ (Submodule.span ℝ (relationSet t R)) = r)
    (hRank : ∀ t ∈ S, Module.finrank ℝ (codedSpan m t R) = r')
    (hlo : ∀ t ∈ S, 2^(r-u) < 2*Fintype.card (relationWords t R))
    (n j : ℕ) (N s C Cker : ℝ) (hN : 0 < N) (hs : 0 < s)
    (hC : 0 ≤ C) (hCker : 0 ≤ Cker) (hscale : s/(N*(k:ℝ)) ≤ 1)
    (mass : (Fin k → ℤ) → ℝ)
    (hmass : ∀ t ∈ S, mass t ≤
      C * (1/(N*(k:ℝ)))^k *
        (Cker / ((2:ℝ)^((k-r)+u)*(Real.sqrt 2)^j))^n *
        (∏ i, Vu.StubbornGaussianBlocks.g (s/(N*(k:ℝ))) (t i).natAbs)) :
    (N*s)^k * (∑ t ∈ S, mass t) ≤
      C * (8:ℝ)^(k-r) * (2:ℝ)^(entropyExponent8 (k+(m+2)) r' (u+1+r'-r)) *
      (N/(2:ℝ)^n)^(k-r) * (s/(k:ℝ))^r *
      (Cker / ((2:ℝ)^u*(Real.sqrt 2)^j))^n := by
  let d := k-r
  have hk_eq : k = d+r := by omega
  let a := s/(N*(k:ℝ))
  have ha : 0 < a := by dsimp [a]; positivity
  let h := 1/(N*(k:ℝ))
  let K := Cker / ((2:ℝ)^(d+u)*(Real.sqrt 2)^j)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let E := entropyExponent8 (k+(m+2)) r' (u+1+r'-r)
  have hw := weighted_slack_class_count scheme m R hR hr' hrr S hr hRank hlo a ha hscale
  change (∑ t ∈ S, ∏ i, Vu.StubbornGaussianBlocks.g a (t i).natAbs) ≤
    (2:ℝ)^E*(8/a)^d at hw
  have hsum : (∑ t ∈ S,mass t) ≤ C*h^k*K^n*((2:ℝ)^E*(8/a)^d) := by
    calc
      _ ≤ ∑ t ∈ S, C*h^k*K^n*(∏ i, Vu.StubbornGaussianBlocks.g a (t i).natAbs) :=
        Finset.sum_le_sum hmass
      _ = C*h^k*K^n*(∑ t ∈ S, ∏ i, Vu.StubbornGaussianBlocks.g a (t i).natAbs) := by
        rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (by dsimp [h]; positivity)
  have hnorm : (N*s)^k*h^k*(8/a)^d = (8:ℝ)^d*N^d*(s/(k:ℝ))^r := by
    have hh := gaussian_class_normalization N s (k:ℝ)
      hN.ne' hs.ne' (by positivity) d r
    rw [← hk_eq] at hh
    exact hh
  calc
    _ ≤ (N*s)^k*(C*h^k*K^n*((2:ℝ)^E*(8/a)^d)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C*(2:ℝ)^E*((N*s)^k*h^k*(8/a)^d)*K^n := by ring
    _ = C*(8:ℝ)^d*(2:ℝ)^E*(s/(k:ℝ))^r*(N^d*K^n) := by rw [hnorm]; ring
    _ = _ := by
      rw [show N^d*K^n = (N/(2:ℝ)^n)^d *
        (Cker / ((2:ℝ)^u*(Real.sqrt 2)^j))^n from
        kernel_class_normalization N Cker n d u j]
      dsimp [d,E]
      ring

/-- Explicit integer entropy simplification, retaining the sharper
eight-base constants with half coefficients represented by doubling. -/
theorem entropyExponent8_doubled_bound (N r v : ℕ) (hr : r ≤ N) :
    2*entropyExponent8 N r v ≤
      (72*(N-r)+7*r)*v+34*(N-r)*Nat.clog 2 (N-r)+10*r+76*(N-r) := by
  have he : r+(N-r)=N := by omega
  have hf : 2*((3*r*v)/2) ≤ 3*r*v := by omega
  unfold entropyExponent8
  nlinarith

theorem slack_rank_entropy_bound (k r L r' u : ℕ) (hrk : r ≤ k)
    (hrr' : r ≤ r') (hr' : r' ≤ r+L) :
    2*entropyExponent8 (k+L) r' (u+1+r'-r) ≤
      ((72*(k-r)+7*r)+79*L)*(u+1+L)
      +34*((k-r)+L)*Nat.clog 2 (k+L) +76*(k+L) := by
  let N := k+L
  let d := k-r
  let d' := N-r'
  let v := u+1+r'-r
  have hN : r' ≤ N := by omega
  have hd' : d' ≤ d+L := by omega
  have hv : v ≤ u+1+L := by omega
  have hcoef : 72*d'+7*r' ≤ 72*d+7*r+79*L := by omega
  have hprod := Nat.mul_le_mul hcoef hv
  have hlog : Nat.clog 2 d' ≤ Nat.clog 2 N :=
    Nat.clog_mono_right 2 (Nat.sub_le _ _)
  have hlogmul := Nat.mul_le_mul (Nat.mul_le_mul_left 34 hd') hlog
  have hconst : 10*r'+76*d' ≤ 76*N := by omega
  have hbase := entropyExponent8_doubled_bound N r' v hN
  change 2*entropyExponent8 N r' v ≤ _
  change 2*entropyExponent8 N r' v ≤
    (72*d'+7*r')*v+34*d'*Nat.clog 2 d'+10*r'+76*d' at hbase
  change _ ≤ (72*d+7*r+79*L)*(u+1+L)+34*(d+L)*Nat.clog 2 N+76*N
  exact hbase.trans (by omega)

/-- Labels for the four finite class indices: shell, rank, density loss,
and augmented span rank. The ambient slack length has a uniform bound. -/
abbrev ClassLabel (k Lmax : ℕ) :=
  Fin (4*k) × Fin (k+1) × Fin (k+1) × Fin (k+Lmax+1)

theorem classLabel_card (k Lmax : ℕ) :
    Fintype.card (ClassLabel k Lmax) =
      (4*k)*(k+1)*(k+1)*(k+Lmax+1) := by
  simp [ClassLabel,Fintype.card_prod]
  ring

/-- Once the shell/rank/density/augmented-rank label has been selected,
the high-moment sum pays only a polynomial factor in the grid dimension.
No multiplicities of encoded subspaces per grid point are involved. -/
theorem finite_class_union_bound {α : Type*} (k Lmax : ℕ)
    (S : Finset α) (label : α → ClassLabel k Lmax) (f : α → ℝ) (B : ℝ)
    (hb : ∀ c, (∑ t ∈ S.filter (fun t => label t = c), f t) ≤ B) :
    (∑ t ∈ S, f t) ≤ ((4*k)*(k+1)*(k+1)*(k+Lmax+1):ℕ) * B := by
  classical
  calc
    _ = ∑ c : ClassLabel k Lmax, ∑ t ∈ S.filter (fun t => label t = c), f t := by
      rw [Finset.sum_fiberwise_eq_sum_filter]
      simp
    _ ≤ ∑ _c : ClassLabel k Lmax, B := Finset.sum_le_sum (fun c _ => hb c)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,classLabel_card,nsmul_eq_mul]

#print axioms relation_dyadic_density_loss
#print axioms codedVec_dot_zero
#print axioms codedSpan_sign_card
#print axioms codedSpan_projection
#print axioms coded_rank_bounds
#print axioms weighted_slack_class_count
#print axioms gaussian_class_normalization
#print axioms kernel_class_normalization
#print axioms normalized_slack_class_count
#print axioms slack_rank_entropy_bound
#print axioms finite_class_union_bound

end
end Vu.StubbornSlackClassCount
