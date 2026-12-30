module

public import Vu.StubbornRoundingSlabs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Vu.PortSupport

@[expose] public section

/-! Finite concentration-scale selection and deterministic rounded-vector
eligibility, avoiding continuity or supremum claims for the window function. -/
namespace Vu.StubbornRoundedNet

open Finset
open scoped BigOperators
open Classical
open Vu.StubbornRoundingSlabs
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def subsetMass (S : Finset (ι → Bool)) : ℝ := (S.card : ℝ)/(2:ℝ)^(Fintype.card ι)

lemma cubeMass_eq_subsetMass (P : (ι → Bool) → Prop) :
    cubeMass P = subsetMass (univ.filter P) := by
  unfold cubeMass cubeAvg subsetMass
  rw [← sum_filter]
  simp

lemma subsetMass_mono {S T : Finset (ι → Bool)} (h : S⊆T) :
    subsetMass S ≤ subsetMass T := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card h

lemma subsetMass_nonneg (S : Finset (ι → Bool)) : 0 ≤ subsetMass S := by
  unfold subsetMass
  positivity

lemma subsetMass_le_one (S : Finset (ι → Bool)) : subsetMass S ≤ 1 := by
  unfold subsetMass
  apply (div_le_iff₀ (by positivity)).2
  have hc : S.card ≤ Fintype.card (ι → Bool) := card_le_univ _
  rw [Fintype.card_fun, Fintype.card_bool] at hc
  simpa only [one_mul, Nat.cast_pow, Nat.cast_ofNat] using (show (S.card:ℝ) ≤ (2^(Fintype.card ι):ℕ) by exact_mod_cast hc)

/-- A finite set is scale-admissible if its sign sums fit in an interval
whose radius is its mass divided by L. -/
def scaleAdmissible (v : ι → ℝ) (L : ℝ) (S : Finset (ι → Bool)) : Prop :=
  ∃ c : ℝ, ∀ b ∈ S, |X v b-c| ≤ subsetMass S/L

def scaleCandidates (v : ι → ℝ) (L : ℝ) : Finset ℝ :=
  ((univ : Finset (Finset (ι → Bool))).filter (scaleAdmissible v L)).image (fun S => subsetMass S/L)

lemma singleton_admissible (v : ι → ℝ) (L : ℝ) (hL : 0<L) (b : ι → Bool) :
    scaleAdmissible v L {b} := by
  refine ⟨X v b,?_⟩
  intro a ha
  have h : a=b := mem_singleton.mp ha
  subst a
  rw [sub_self, abs_zero]
  exact div_nonneg (subsetMass_nonneg _) hL.le

/-- Finite exact selection of τ: central and all shifted windows above τ
have mass at most L times radius, and some window at τ has mass ≥Lτ. -/
theorem exists_finite_scale (v : ι → ℝ) (L : ℝ) (hL : 0<L) :
    ∃ τ c : ℝ, 0<τ ∧ τ≤1/L ∧ 1/(L*(2:ℝ)^(Fintype.card ι))≤τ ∧
      L*τ ≤ cubeMass (fun b => |X v b-c|≤τ) ∧
      ∀ s≥τ, ∀ t : ℝ, cubeMass (fun b => |X v b-t|≤s) ≤ L*s := by
  classical
  let S0 : Finset (ι → Bool) := {fun _ => false}
  have hs0 : scaleAdmissible v L S0 := singleton_admissible v L hL _
  have hmem0 : subsetMass S0/L ∈ scaleCandidates v L :=
    mem_image.mpr ⟨S0,mem_filter.mpr ⟨mem_univ _,hs0⟩,rfl⟩
  let τ := (scaleCandidates v L).max' ⟨_,hmem0⟩
  have hτmem : τ ∈ scaleCandidates v L := max'_mem _ _
  have hmax0 : subsetMass S0/L ≤ τ := le_max' _ _ hmem0
  have hlower : 1/(L*(2:ℝ)^(Fintype.card ι))≤τ := by
    convert hmax0 using 1
    simp [subsetMass,S0,div_div_eq_mul_div]
    ring
  have hpτ : 0<τ := lt_of_lt_of_le (by positivity) hlower
  obtain ⟨S,hS,hτ⟩ := mem_image.mp hτmem
  have hfit : scaleAdmissible v L S := (mem_filter.mp hS).2
  obtain ⟨c,hc⟩ := hfit
  have hτeq : subsetMass S = L*τ := by
    simpa [mul_comm] using (div_eq_iff hL.ne').mp hτ
  have hupper : τ≤1/L := by
    rw [← hτ]
    exact div_le_div_of_nonneg_right (subsetMass_le_one _) hL.le
  have hcMass : L*τ ≤ cubeMass (fun b => |X v b-c|≤τ) := by
    rw [cubeMass_eq_subsetMass, ← hτeq]
    apply subsetMass_mono
    intro b hb
    exact mem_filter.mpr ⟨mem_univ _, by rw [← hτ]; exact hc b hb⟩
  refine ⟨τ,c,hpτ,hupper,hlower,hcMass,?_⟩
  intro s hs t
  by_contra! hgt
  let T : Finset (ι → Bool) := univ.filter (fun b => |X v b-t|≤s)
  have hgt' : L*s < subsetMass T := by simpa only [cubeMass_eq_subsetMass,T] using hgt
  have hs' : s < subsetMass T/L := (lt_div_iff₀ hL).2 (by simpa [mul_comm] using hgt')
  have hfitT : scaleAdmissible v L T := by
    refine ⟨t,?_⟩
    intro b hb
    exact ((mem_filter.mp hb).2).trans hs'.le
  have hm : subsetMass T/L ∈ scaleCandidates v L :=
    mem_image.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,hfitT⟩,rfl⟩
  exact (not_lt_of_ge (show subsetMass T/L≤τ from le_max' _ _ hm)) (hs.trans_lt hs')

lemma X_scaled (v : ι → ℝ) (c : ℝ) (b : ι → Bool) :
    X (fun i => c*v i) b = c*X v b := by
  unfold X
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma cubeMass_congr {P Q : (ι → Bool) → Prop} (h : ∀ b, P b ↔ Q b) :
    cubeMass P = cubeMass Q := le_antisymm (cubeMass_mono (fun b => (h b).mp))
      (cubeMass_mono (fun b => (h b).mpr))

/-- Big-coordinate spread follows from squared-distance incompressibility. -/
theorem incompressible_spread (x : ι → ℝ) (h ν : ℝ) (s : ℕ)
    (hh : 0<h) (hν : 0<ν) (hn : h^2=(Fintype.card ι : ℝ))
    (hincomp : ∀ y : ι → ℝ, (univ.filter (fun i => y i≠0)).card≤s →
      ν^2 < ∑ i, (x i-y i)^2) :
    s < (univ.filter (fun i => ν/h < |x i|)).card := by
  classical
  by_contra! hsmall
  let S := univ.filter (fun i => ν/h < |x i|)
  let y : ι → ℝ := fun i => if i∈S then x i else 0
  have hy : (univ.filter (fun i => y i≠0)).card≤s := by
    apply (card_le_card (t := S) ?_).trans hsmall
    intro i hi
    have hne := (mem_filter.mp hi).2
    by_cases hiS : i∈S
    · exact hiS
    · simp [y,hiS] at hne
  have hinc := hincomp y hy
  have hbound : ∀ i, (x i-y i)^2 ≤ (ν/h)^2 := by
    intro i
    by_cases hi : i∈S
    · simpa [y,hi] using (sq_nonneg (ν/h))
    · have hle : |x i| ≤ ν/h := by
        exact le_of_not_gt (fun hgt => hi (mem_filter.mpr ⟨mem_univ _,hgt⟩))
      rw [show y i=0 by simp [y,hi], sub_zero]
      exact sq_le_sq' (abs_le.mp hle).1 (abs_le.mp hle).2
  have hs : (∑ i, (x i-y i)^2) ≤ ν^2 := by
    calc
      _ ≤ ∑ _i : ι, (ν/h)^2 := sum_le_sum (fun i _ => hbound i)
      _ = ν^2 := by
        simp only [sum_const, nsmul_eq_mul, card_univ, ← hn]
        field_simp [hh.ne']
  linarith

set_option maxHeartbeats 800000 in
/-- Actual integer rounded-net witness from a finite concentration scale.
All quantitative eligibility conditions are concrete, except the global
rare-box count to which they are subsequently supplied. -/
theorem rounded_net_witness (x : ι → ℝ) (h ν L τ c T : ℝ) (s : ℕ)
    (hh : 0<h) (hν : 0<ν) (hL : 0<L) (hτ : 0<τ) (hT : 0<T)
    (hτT : τ≤T) (hTτ : T/2<τ) (hT1 : T≤1) (hTν : T≤ν/2)
    (hn : h^2=(Fintype.card ι : ℝ)) (hunit : ∑ i, (x i)^2=1)
    (hspread : s < (univ.filter (fun i => ν/h < |x i|)).card)
    (hlarge : L*τ ≤ cubeMass (fun b => |X x b-c|≤τ))
    (hsmall : ∀ a≥τ, ∀ t : ℝ, cubeMass (fun b => |X x b-t|≤a) ≤ L*a) :
    ∃ y : ι → ℤ, ∃ t : ℝ,
      (∑ i, (y i : ℝ)^2) ≤ 16*h^2/T^2 ∧
      s < (univ.filter (fun i => ν/(2*T) ≤ |(y i:ℝ)|)).card ∧
      (∀ a≥h, cubeMass (fun b => |X (fun i => (y i:ℝ)) b|≤a) ≤ 36*L*T*a/h) ∧
      L*T/4 ≤ cubeMass (fun b => |X (fun i => (y i:ℝ)) b-t|≤3*h) ∧
      (∑ i, ((y i:ℝ)-(h/τ)*x i)^2)≤h^2 := by
  let v : ι → ℝ := fun i => (h/τ)*x i
  let κ := L*τ
  have hκ : 0<κ := by dsimp [κ]; positivity
  have hnewsmall : ∀ a≥h, cubeMass (fun b => |X v b|≤a) ≤ κ*a/h := by
    intro a ha
    have hpos : 0<h/τ := by positivity
    rw [cubeMass_congr (Q := fun b => |X x b-0|≤a*τ/h)]
    · have hra : τ≤a*τ/h := by
        rw [le_div_iff₀ hh]
        nlinarith
      have h := hsmall (a*τ/h) hra 0
      convert h using 1
      unfold κ
      ring
    · intro b
      change |X (fun i => (h/τ)*x i) b|≤a ↔ |X x b-0|≤a*τ/h
      rw [X_scaled, abs_mul, abs_of_pos hpos, sub_zero, ← le_div_iff₀' hpos]
      rw [div_div_eq_mul_div]
  have hnewlarge : κ≤cubeMass (fun b => |X v b-(h/τ)*c|≤h) := by
    rw [cubeMass_congr (Q := fun b => |X x b-c|≤τ)]
    · exact hlarge
    · intro b
      change |X (fun i => (h/τ)*x i) b-(h/τ)*c|≤h ↔ _
      rw [X_scaled, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0<h/τ),
        ← le_div_iff₀' (by positivity : 0<h/τ)]
      rw [div_div_eq_mul_div]
      rw [mul_div_cancel_left₀ τ hh.ne']
  obtain ⟨ω,hu,hl,he⟩ := rounded_slab_exists v h κ ((h/τ)*c) hh hκ hn hnewsmall hnewlarge
  let y : ι → ℤ := fun i => Vu.StubbornRounding.rounded (v i) (ω i)
  have hY : ∀ b, Y v ω b=X (fun i => (y i:ℝ)) b := fun _ => rfl
  have herror : (∑ i, ((y i:ℝ)-(h/τ)*x i)^2)≤h^2 := he
  have hcoord : ∀ i, |(y i:ℝ)-(h/τ)*x i|≤1 := fun i => Vu.StubbornRounding.error_abs_le (v i) (ω i)
  have hvnorm : (∑ i, ((h/τ)*x i)^2)=(h/τ)^2 := by
    simp_rw [mul_pow]
    rw [← mul_sum,hunit,mul_one]
  refine ⟨y,(h/τ)*c,?_,?_,?_,?_,herror⟩
  · have hsum : (∑ i, (y i:ℝ)^2)≤
        2*(∑ i, ((h/τ)*x i)^2)+2*(∑ i, ((y i:ℝ)-(h/τ)*x i)^2) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      nlinarith [sq_nonneg ((y i:ℝ)-2*(h/τ)*x i)]
    have hscale : h/τ ≤ 2*h/T := by
      rw [div_le_div_iff₀ hτ hT]
      nlinarith
    have hsq : (h/τ)^2≤(2*h/T)^2 := sq_le_sq' (by
      linarith [show 0≤h/τ by positivity, show 0≤2*h/T by positivity]) hscale
    have hsqeq : (2*h/T)^2=4*(h^2/T^2) := by ring
    rw [hsqeq] at hsq
    have hsmallh : h^2≤h^2/T^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hT)).2
      nlinarith [show T^2≤1 by nlinarith]
    rw [hvnorm] at hsum
    calc
      _ ≤ 2*(h/τ)^2 + 2*∑ i, ((y i:ℝ)-(h/τ)*x i)^2 := hsum
      _ ≤ 2*(4*(h^2/T^2)) + 2*h^2 :=
        add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (mul_le_mul_of_nonneg_left herror (by norm_num))
      _ ≤ 2*(4*(h^2/T^2)) + 2*(h^2/T^2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmallh (show (0:ℝ)≤2 by norm_num))
      _ = 10*(h^2/T^2) := by ring
      _ ≤ 16*(h^2/T^2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  · apply hspread.trans_le
    apply card_le_card
    intro i hi
    have hx := (mem_filter.mp hi).2
    have hv : ν/τ < |(h/τ)*x i| := by
      rw [abs_mul, abs_of_pos (by positivity : 0<h/τ)]
      have hm := (div_lt_iff₀ hh).mp hx
      rw [div_mul_eq_mul_div]
      apply (div_lt_div_iff_of_pos_right hτ).mpr
      nlinarith
    have ht : ν/T ≤ ν/τ := div_le_div_of_nonneg_left hν.le hτ hτT
    have hab := abs_sub_le ((h/τ)*x i) (y i:ℝ) 0
    rw [sub_zero,sub_zero,abs_sub_comm ((h/τ)*x i) (y i:ℝ)] at hab
    have ht1 : 1≤ν/(2*T) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have heq : ν/T=2*(ν/(2*T)) := by ring
    have hybig : ν/(2*T) ≤ |(y i:ℝ)| := by linarith [hcoord i]
    exact mem_filter.mpr ⟨mem_univ _,hybig⟩
  · intro a ha
    change cubeMass (fun b => |Y v ω b|≤a)≤36*L*T*a/h
    apply (hu a ha).trans
    have hm : κ≤L*T := mul_le_mul_of_nonneg_left hτT hL.le
    calc
      36*κ*a/h ≤ (36*(L*T))*a/h :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤36)) (hh.le.trans ha)) hh.le
      _ = 36*L*T*a/h := by ring
  · change L*T/4≤cubeMass (fun b => |Y v ω b-(h/τ)*c|≤3*h)
    apply (_ : L*T/4 ≤ κ/2).trans hl
    have hm := mul_le_mul_of_nonneg_left hTτ.le hL.le
    dsimp [κ]
    linarith

#print axioms exists_finite_scale
#print axioms incompressible_spread
#print axioms rounded_net_witness

end
end Vu.StubbornRoundedNet
