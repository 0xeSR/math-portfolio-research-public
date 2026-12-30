module

public import Vu.StubbornRoundedNet
public import Vu.StubbornJitterCells

@[expose] public section

/-! Explicit finite rounded net and integer center set. All required
eligibility hypotheses are recorded in the filter predicate. -/
namespace Vu.StubbornFiniteNet
open Finset
open scoped BigOperators
open Classical
open Vu.StubbornRoundingSlabs Vu.StubbornRoundedNet Vu.StubbornJitterCells
noncomputable section

variable {n : ℕ}

def intRange (M : ℕ) : Finset ℤ := (range (2*M+1)).image (fun j : ℕ => (j:ℤ)-(M:ℤ))

lemma intRange_mem (M : ℕ) (z : ℤ) (hz : |(z:ℝ)|≤(M:ℝ)) : z∈intRange M := by
  have hb := abs_le.mp hz
  have hlo : -(M:ℤ)≤z := by exact_mod_cast hb.1
  have hhi : z≤(M:ℤ) := by exact_mod_cast hb.2
  let j := (z+(M:ℤ)).toNat
  have hj : (j:ℤ)=z+(M:ℤ) := Int.toNat_of_nonneg (by omega)
  apply mem_image.mpr
  refine ⟨j,mem_range.mpr ?_,?_⟩ <;> omega

lemma intRange_card (M : ℕ) : (intRange M).card≤2*M+1 := by
  exact card_image_le.trans_eq (card_range _)

def centerSet (n : ℕ) (T : ℝ) : Finset ℝ :=
  (intRange ⌈8*(n:ℝ)/T⌉₊).image (fun i : ℤ => (i:ℝ))

lemma centerSet_mem (n : ℕ) (T : ℝ) (c : ℤ) (hc : |(c:ℝ)|≤8*(n:ℝ)/T) :
    (c:ℝ)∈centerSet n T :=
  mem_image.mpr ⟨c,intRange_mem _ _ (hc.trans (Nat.le_ceil _)),rfl⟩

theorem centerSet_card (n : ℕ) (T : ℝ) (hT : 0<T) :
    ((centerSet n T).card:ℝ)≤16*(n:ℝ)/T+3 := by
  let M := ⌈8*(n:ℝ)/T⌉₊
  have hc : (centerSet n T).card≤2*M+1 :=
    card_image_le.trans (intRange_card M)
  have hM : (M:ℝ)<8*(n:ℝ)/T+1 := Nat.ceil_lt_add_one (by positivity)
  have hr : ((centerSet n T).card:ℝ)≤2*(M:ℝ)+1 := by exact_mod_cast hc
  rw [show 16*(n:ℝ)/T+3 = 2*(8*(n:ℝ)/T)+3 by ring]
  linarith only [hM,hr]

lemma cubeMass_pos_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (ι → Bool) → Prop) (hp : 0<cubeMass P) : ∃ b, P b := by
  classical
  by_contra! h
  have hz : cubeMass P = 0 := by unfold cubeMass; simp [h,cubeAvg_const]
  linarith

lemma sum_abs_int_bound (y : Fin n → ℤ) (h T : ℝ) (hT : 0<T) (hh : 0<h)
    (hn : h^2=(n:ℝ)) (hnorm : ∑ i,(y i:ℝ)^2≤16*h^2/T^2) :
    (∑ i, |(y i:ℝ)|)≤4*h^2/T := by
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun i=>|(y i:ℝ)|) (fun _=> (1:ℝ))
  simp only [mul_one,sq_abs,one_pow,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hcs
  have hq : (∑ i, |(y i:ℝ)|)^2 ≤ (4*h^2/T)^2 := by
    calc
      _ ≤ (∑ i,(y i:ℝ)^2)*(n:ℝ) := by simpa using hcs
      _ ≤ (16*h^2/T^2)*(n:ℝ) := mul_le_mul_of_nonneg_right hnorm (by positivity)
      _ = (4*h^2/T)^2 := by rw [← hn]; ring
  have habs := abs_le_of_sq_le_sq hq (by positivity : 0≤4*h^2/T)
  have hnon : 0≤∑ i : Fin n, |(y i:ℝ)| := sum_nonneg (fun _ _ => abs_nonneg _)
  simpa only [abs_of_nonneg hnon] using habs

/-- A positive slab at real center t can be recentered at one candidate
integer center, retaining mass while increasing radius from 3h to 4h. -/
theorem center_witness (y : Fin n → ℤ) (t h T p : ℝ) (hh : 1≤h) (hT : 0<T) (hT1 : T≤1)
    (hn : h^2=(n:ℝ)) (hp : 0<p) (hnorm : ∑ i,(y i:ℝ)^2≤16*h^2/T^2)
    (hmass : p≤cubeMass (fun b => |X (fun i => (y i:ℝ)) b-t|≤3*h)) :
    ∃ c∈centerSet n T, p≤cubeMass (fun b => |X (fun i => (y i:ℝ)) b-c|≤4*h) := by
  obtain ⟨c,hc,hre⟩ := integer_recenter (fun i => (y i:ℝ)) t (3*h)
  have hmass' : p≤cubeMass (fun b => |X (fun i => (y i:ℝ)) b-(c:ℝ)|≤4*h) :=
    hmass.trans (hre.trans (cubeMass_mono (fun b hb => hb.trans (by linarith))))
  obtain ⟨b,hb⟩ := cubeMass_pos_witness _ (hp.trans_le hmass')
  have hab := X_abs_le (fun i => (y i:ℝ)) b
  have hsum := sum_abs_int_bound y h T hT (by linarith) hn hnorm
  have ht := abs_sub_le (c:ℝ) (X (fun i => (y i:ℝ)) b) 0
  rw [sub_zero,sub_zero,abs_sub_comm (c:ℝ) (X (fun i => (y i:ℝ)) b)] at ht
  have hht : h≤h^2/T := (le_div_iff₀ hT).2 (by nlinarith [mul_le_mul_of_nonneg_left hT1 (show 0≤h by linarith)])
  have hsum' : (∑ i : Fin n, |(y i:ℝ)|)≤4*(h^2/T) := by
    convert hsum using 1
    ring
  have hcBound : |(c:ℝ)|≤8*(n:ℝ)/T := by
    rw [← hn,mul_div_assoc]
    linarith only [hb,hab,hsum',ht,hht]
  exact ⟨c,centerSet_mem n T c hcBound,hmass'⟩

/-- Finite net includes centered upper atom bound, norm and spread, and
large shifted slab at some bounded integer center. -/
def finiteNet (n : ℕ) (h T ν L : ℝ) (s : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset (fun _ : Fin n => intRange ⌈4*h/T⌉₊)).filter (fun y =>
    (∑ i, (y i:ℝ)^2)≤16*h^2/T^2 ∧
    s < (univ.filter (fun i => ν/(2*T)≤|(y i:ℝ)|)).card ∧
    (∀ a≥h, cubeMass (fun b => |X (fun i => (y i:ℝ)) b|≤a)≤36*L*T*a/h) ∧
    ∃ c ∈ centerSet n T, L*T/4≤cubeMass (fun b => |X (fun i => (y i:ℝ)) b-c|≤4*h))

/-- A scale-selected unit vector with sufficient coordinate spread has an
actual member of the finite net within the required Euclidean rounding error. -/
theorem finiteNet_witness (x : Fin n → ℝ) (h ν L τ c T : ℝ) (s : ℕ)
    (hh : 1≤h) (hν : 0<ν) (hL : 0<L) (hτ : 0<τ) (hT : 0<T)
    (hτT : τ≤T) (hTτ : T/2<τ) (hT1 : T≤1) (hTν : T≤ν/2)
    (hn : h^2=(n:ℝ)) (hunit : ∑ i,(x i)^2=1)
    (hspread : s < (univ.filter (fun i => ν/h < |x i|)).card)
    (hlarge : L*τ≤cubeMass (fun b => |X x b-c|≤τ))
    (hsmall : ∀ a≥τ, ∀ t : ℝ, cubeMass (fun b => |X x b-t|≤a)≤L*a) :
    ∃ y∈finiteNet n h T ν L s, (∑ i, ((y i:ℝ)-(h/τ)*x i)^2)≤h^2 := by
  have hh' : 0<h := by linarith
  have hn' : h^2=(Fintype.card (Fin n):ℝ) := by simpa using hn
  obtain ⟨y,t,hyNorm,hySpread,hySmall,hyLarge,hyError⟩ :=
    rounded_net_witness x h ν L τ c T s hh' hν hL hτ hT hτT hTτ hT1 hTν hn' hunit hspread hlarge hsmall
  obtain ⟨a,ha,hmass⟩ := center_witness y t h T (L*T/4) hh hT hT1 hn (by positivity) hyNorm hyLarge
  refine ⟨y,mem_filter.mpr ⟨?_,hyNorm,hySpread,hySmall,⟨a,ha,hmass⟩⟩,hyError⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  apply intRange_mem
  have hsq : (y i:ℝ)^2≤(4*h/T)^2 := by
    calc
      _ ≤ ∑ j, (y j:ℝ)^2 := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i)
      _ ≤ 16*h^2/T^2 := hyNorm
      _ = _ := by ring
  exact (abs_le_of_sq_le_sq hsq (by positivity)).trans (Nat.le_ceil _)

#print axioms centerSet_card
#print axioms center_witness
#print axioms finiteNet_witness
end
end Vu.StubbornFiniteNet
