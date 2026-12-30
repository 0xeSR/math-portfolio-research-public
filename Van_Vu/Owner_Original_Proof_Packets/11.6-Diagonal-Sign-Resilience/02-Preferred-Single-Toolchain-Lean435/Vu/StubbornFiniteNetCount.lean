module

public import Vu.StubbornFiniteNet
public import Vu.StubbornIntegerNetCount

@[expose] public section

/-! Exact quantitative finiteNet cardinality given continuous coefficient-box
rarity. Constants are explicit, chosen to fit the final dyadic prefix union. -/
namespace Vu.StubbornFiniteNetCount
open Finset MeasureTheory
open scoped BigOperators ENNReal
open Classical
open Vu.StubbornFiniteNet Vu.StubbornIntegerNetCount Vu.StubbornBoxes
open Vu.StubbornBoxNormalization Vu.StubbornRoundingSlabs
noncomputable section

variable {n : ℕ}

def netWidth (ν T : ℝ) : ℕ := ⌊ν/(8*T)⌋₊

def boxNormConst (ν : ℝ) : ℝ := 4096/ν^2

def netConst (ν : ℝ) : ℝ := 16*Real.exp (2*boxNormConst ν+2)

theorem width_bounds (ν T : ℝ) (hν : 0<ν) (hT : 0<T) (hTs : T≤ν/16) :
    0<netWidth ν T ∧ ν/(16*T)≤(netWidth ν T:ℝ) ∧ (netWidth ν T:ℝ)≤ν/(8*T) := by
  have h2 : 2≤ν/(8*T) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hpos : 0<netWidth ν T := Nat.floor_pos.mpr (by linarith)
  have hf := Nat.lt_floor_add_one (ν/(8*T))
  have hle := Nat.floor_le (show 0≤ν/(8*T) by positivity)
  change ν/(8*T) < (netWidth ν T:ℝ)+1 at hf
  change (netWidth ν T:ℝ)≤ν/(8*T) at hle
  have he : ν/(8*T) = 2*(ν/(16*T)) := by ring
  rw [he] at h2 hf
  exact ⟨hpos,by linarith,hle⟩

lemma width_upper_inverse (ν T : ℝ) (hν : 0<ν) (hν1 : ν≤1) (hT : 0<T) (hTs : T≤ν/16) :
    (netWidth ν T:ℝ)≤1/T := by
  apply (width_bounds ν T hν hT hTs).2.2.trans
  rw [div_le_div_iff₀ (by positivity) hT]
  nlinarith [mul_le_mul_of_nonneg_right hν1 hT.le]

lemma net_norm_cap (h T ν L : ℝ) (s : ℕ) (hν : 0<ν) (hT : 0<T) (hTs : T≤ν/16)
    (hn : h^2=(n:ℝ)) : ∀ y∈finiteNet n h T ν L s,
    ∑ i, (y i:ℝ)^2 ≤ boxNormConst ν*(netWidth ν T:ℝ)^2*n := by
  intro y hy
  have hnorm := (mem_filter.mp hy).2.1
  rw [hn] at hnorm
  have hlo := (width_bounds ν T hν hT hTs).2.1
  have hinv : 1/T≤16*(netWidth ν T:ℝ)/ν := by
    rw [le_div_iff₀ hν, one_div_mul_eq_div]
    have h := mul_le_mul_of_nonneg_left hlo (show (0:ℝ)≤16 by norm_num)
    convert h using 1
    ring
  have hsq : (1/T)^2≤(16*(netWidth ν T:ℝ)/ν)^2 :=
    sq_le_sq' (by linarith [show 0≤1/T by positivity,show 0≤16*(netWidth ν T:ℝ)/ν by positivity]) hinv
  calc
    _ ≤ 16*(n:ℝ)/T^2 := hnorm
    _ = (16*(n:ℝ))*(1/T)^2 := by ring
    _ ≤ (16*(n:ℝ))*(16*(netWidth ν T:ℝ)/ν)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by unfold boxNormConst; ring

/-- Every occupied grid box has norm/spread compatible with the continuous
rarity theorem. Width bounds are explicit and require only T≤ν/16. -/
theorem finiteNet_box_geometry (h T ν L : ℝ) (s : ℕ) (hν : 0<ν) (hν1 : ν≤1)
    (hT : 0<T) (hTs : T≤ν/16) (hn : h^2=(n:ℝ))
    (q : Fin n → ℤ) (hq : q∈(finiteNet n h T ν L s).image (boxIndex (netWidth ν T)))
    (z : Fin n → ℝ) (hz : z∈intervalBox (boxLo (netWidth ν T) q)
      (fun i => boxLo (netWidth ν T) q i+netWidth ν T)) :
    (∑ i, (z i)^2)≤34*(n:ℝ)/T^2 ∧ s<(univ.filter (fun i=>ν/(4*T)≤|z i|)).card := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  have hgeo := (mem_filter.mp hy).2
  have hm := (width_bounds ν T hν hT hTs).1
  have hmu := (width_bounds ν T hν hT hTs).2.2
  have hmu' : (netWidth ν T:ℝ)≤ν/(2*T)/2 := by
    apply hmu.trans
    rw [div_div]
    apply div_le_div_of_nonneg_left hν.le (by positivity)
    nlinarith
  have hz' : z∈continuousBox (netWidth ν T) (boxIndex (netWidth ν T) y) := by
    intro i
    have hi := hz i (Set.mem_univ i)
    change boxLo (netWidth ν T) (boxIndex (netWidth ν T) y) i < z i ∧
      z i≤boxLo (netWidth ν T) (boxIndex (netWidth ν T) y) i+(netWidth ν T:ℝ) at hi
    unfold boxLo at hi
    exact ⟨hi.1.le,by linarith [hi.2]⟩
  have htransfer := box_transfer (netWidth ν T) hm y z hz' (ν/(2*T)) hmu'
  have hnorm := hgeo.1
  rw [hn] at hnorm
  have hmw := width_upper_inverse ν T hν hν1 hT hTs
  have hmsq : (netWidth ν T:ℝ)^2≤(1/T)^2 := sq_le_sq' (by linarith [show 0≤1/T by positivity]) hmw
  constructor
  · calc
      _ ≤ 2*(∑ i, (y i:ℝ)^2)+2*(netWidth ν T:ℝ)^2*n := htransfer.1
      _ ≤ 2*(16*(n:ℝ)/T^2)+2*(1/T)^2*n := by
        exact add_le_add (mul_le_mul_of_nonneg_left hnorm (by norm_num))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmsq (by norm_num)) (by positivity))
      _ = _ := by ring
  · apply hgeo.2.1.trans_le
    convert htransfer.2 using 1
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and]
    rw [div_div]
    ring_nf

/-- Explicit cardinality of the actual rounded finite net from a normalized
continuous-box rarity bound at threshold B T/h. Width and jitter constants
are absorbed into netConst, independently of n,T,M. -/
theorem finiteNet_cardinality (h T ν L B M : ℝ) (s : ℕ) (hnpos : 0<n)
    (hh : 0<h) (hν : 0<ν) (hν1 : ν≤1) (hT : 0<T) (hTs : T≤ν/16)
    (hL : 0<L) (hB : 0≤B) (hBigL : 8*Real.sqrt (2*Real.pi)*Real.exp 18*B≤L)
    (hn : h^2=(n:ℝ))
    (hrare : ∀ q∈(finiteNet n h T ν L s).image (boxIndex (netWidth ν T)),
      Measure.pi (fun i => scaledInterval (ENNReal.ofReal (1/(netWidth ν T:ℝ)))
        (boxLo (netWidth ν T) q i) (boxLo (netWidth ν T) q i+netWidth ν T))
        (boxDensityEvent (netWidth ν T) q (centerSet n T) h (B*T/h)) ≤ ENNReal.ofReal (Real.exp (-M*n))) :
    ((finiteNet n h T ν L s).card:ℝ) ≤ Real.exp (-M*n)*(netConst ν/T)^n := by
  classical
  let S := finiteNet n h T ν L s
  let m := netWidth ν T
  let C := boxNormConst ν
  have hm : 0<m := (width_bounds ν T hν hT hTs).1
  have hC : 0≤C := by unfold C boxNormConst; positivity
  have hex : ∀ y∈S, ∃ c∈centerSet n T, L*T/4≤cubeMass (fun b => |X (fun i => (y i:ℝ)) b-c|≤4*h) :=
    fun y hy => (mem_filter.mp hy).2.2.2.2
  let t : (Fin n → ℤ) → ℝ := fun y => if hy : y∈S then Classical.choose (hex y hy) else 0
  have hcent : ∀ y∈S, t y∈centerSet n T := by
    intro y hy
    simpa [t,hy] using (Classical.choose_spec (hex y hy)).1
  have hslab : ∀ y∈S, L*T/4≤cubeMass (fun b => |X (fun i => (y i:ℝ)) b-t y|≤4*h) := by
    intro y hy
    simpa [t,hy] using (Classical.choose_spec (hex y hy)).2
  have hgauss : B*T/h ≤ (Real.exp (-((4*h+2*h)^2)/(2*h^2))/(Real.sqrt (2*Real.pi)*h))*(L*T/4/2) := by
    have hsq : -((4*h+2*h)^2)/(2*h^2) = -18 := by field_simp [hh.ne'] <;> ring
    rw [hsq, Real.exp_neg]
    have hsqrt : 0<Real.sqrt (2*Real.pi) := Real.sqrt_pos.2 (by positivity)
    have he18 := Real.exp_pos 18
    calc
      B*T/h = (8*Real.sqrt (2*Real.pi)*Real.exp 18*B)*((Real.exp 18)⁻¹*T/(8*Real.sqrt (2*Real.pi)*h)) := by
        field_simp [hsqrt.ne',he18.ne',hh.ne'] <;> ring
      _ ≤ L*((Real.exp 18)⁻¹*T/(8*Real.sqrt (2*Real.pi)*h)) :=
        mul_le_mul_of_nonneg_right hBigL (by positivity)
      _ = _ := by ring
  have hcount := integer_box_net_count S m hm C hC (centerSet n T) t (4*h) h (B*T/h) (L*T/4)
    (by positivity) hh (by positivity) hn (ENNReal.ofReal (Real.exp (-M*n)))
    (net_norm_cap h T ν L s hν hT hTs hn) hcent hslab hgauss hrare
  have hreal : (S.card:ℝ)*(7/8)≤(8*Real.exp (2*C+2))^n*(m:ℝ)^n*Real.exp (-M*n) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul (by positivity : 0≤(S.card:ℝ)), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (by positivity : 0≤(8*Real.exp (2*C+2))^n*(m:ℝ)^n),
      ENNReal.ofReal_mul (by positivity : 0≤(8*Real.exp (2*C+2))^n),
      ENNReal.ofReal_pow (by positivity : 0≤(m:ℝ)), ENNReal.ofReal_natCast]
    exact hcount
  have hc : (S.card:ℝ)≤(8/7)*((8*Real.exp (2*C+2))^n*(m:ℝ)^n*Real.exp (-M*n)) := by
    calc
      (S.card:ℝ) = (8/7)*((S.card:ℝ)*(7/8)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hreal (by norm_num)
  have h2 : (8/7:ℝ)≤2^n := by
    exact (show (8/7:ℝ)≤2^1 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hnpos)
  have hmup := width_upper_inverse ν T hν hν1 hT hTs
  have hmpow : (m:ℝ)^n≤(1/T)^n := pow_le_pow_left₀ (by positivity) hmup _
  calc
    (S.card:ℝ)≤(8/7)*((8*Real.exp (2*C+2))^n*(m:ℝ)^n*Real.exp (-M*n)) := hc
    _ ≤ (2:ℝ)^n*((8*Real.exp (2*C+2))^n*(1/T)^n*Real.exp (-M*n)) := by
      gcongr
    _ = Real.exp (-M*n)*(netConst ν/T)^n := by
      have hbase : netConst ν/T = 2*(8*Real.exp (2*C+2))*(1/T) := by
        unfold netConst C
        ring
      calc
        _ = Real.exp (-M*n)*((2:ℝ)^n*(8*Real.exp (2*C+2))^n*(1/T)^n) := by ring
        _ = Real.exp (-M*n)*(2*(8*Real.exp (2*C+2))*(1/T))^n := by rw [← mul_pow,← mul_pow]
        _ = _ := by rw [← hbase]

#print axioms finiteNet_box_geometry
#print axioms finiteNet_cardinality
end
end Vu.StubbornFiniteNetCount
