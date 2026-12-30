import Mathlib.Tactic
namespace LPLine
open Finset
variable {ι : Type*} [Fintype ι]
abbrev V (I : Type*) := I → ℝ

def mix (l : ℝ) (x y : V ι) : V ι := fun i => (1-l)*x i+l*y i

def affineOnLines (f : V ι → ℝ) : Prop :=
  ∀ l x y, f (mix l x y) = (1-l)*f x+l*f y

def optimum (F : Set (V ι)) (c : V ι → ℝ) (x : V ι) : Prop :=
  x∈F ∧ ∀ y∈F,c y≤c x

def uniqueOpt (F : Set (V ι)) (c : V ι → ℝ) (x : V ι) : Prop :=
  optimum F c x ∧ ∀ y∈F,c y=c x → y=x

def moveFeas {K : Type*} [DecidableEq K] (g : K → V ι → ℝ) (k : K) (t : ℝ) :=
  {x : V ι | ∀ i, 0≤g i x+(if i=k then t else 0)}

theorem relax_same {K : Type*} [DecidableEq K]
    (g : K → V ι → ℝ) (c : V ι → ℝ) (k : K)
    (hg : ∀i,affineOnLines (g i)) (hc : affineOnLines c)
    {s t : ℝ} (hst : s≤t) (x y : V ι)
    (hx : uniqueOpt (moveFeas g k s) c x)
    (hy : optimum (moveFeas g k t) c y)
    (hpos : 0<g k x+s) : x=y := by
  have hx' : x∈moveFeas g k t := by
    intro i
    have hi := hx.1.1 i
    by_cases h : i=k
    · subst i; simp only [if_true] at hi ⊢; linarith
    · simpa [h] using hi
  have hobj := hy.2 x hx'
  let M := g k x+s
  let N := g k y+s
  let l := min (1/2:ℝ) (M/(2*(1+|N|)))
  have hlpos : 0<l := lt_min (by norm_num) (div_pos hpos (by positivity))
  have hl : l≤1/2 := min_le_left _ _
  have hM : l*(2*(1+|N|))≤M := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hN : l*|N|≤M/2 := by nlinarith
  have hcomb : mix l x y∈moveFeas g k s := by
    intro i
    rw [hg i]
    by_cases he : i=k
    · subst i; simp only [if_true]
      rw [show g k x=M-s by dsimp [M];ring,show g k y=N-s by dsimp [N];ring]
      have h1 := mul_le_mul_of_nonneg_right (show 1/2≤1-l by linarith) hpos.le
      have h2 := mul_le_mul_of_nonneg_left (neg_abs_le N) hlpos.le
      linarith only [h1,h2,hN,show (1-l)*(M-s)+l*(N-s)+s=(1-l)*M+l*N by ring]
    · simp only [he,if_false,add_zero]
      have ha := hx.1.1 i
      have hb := hy.1 i
      simp only [he,if_false,add_zero] at ha hb
      exact add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg hlpos.le hb)
  have hle := hx.1.2 (mix l x y) hcomb
  rw [hc] at hle
  have hmul : l*(c y-c x)≤0 := by nlinarith only [hle]
  have hobj' : c y=c x := le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right hmul hlpos)) hobj
  have hex := hx.2 (mix l x y) hcomb (by rw [hc,hobj'];ring)
  funext i
  have hi := congrFun hex i
  change (1-l)*x i+l*y i=x i at hi
  have hmul' : l*(y i-x i)=0 := by nlinarith only [hi]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_left hlpos.ne')).symm

theorem positive_fiber {K : Type*} [DecidableEq K]
    (g : K → V ι → ℝ) (c : V ι → ℝ) (k : K)
    (hg : ∀i,affineOnLines (g i)) (hc : affineOnLines c)
    {s t p : ℝ} (hst:s≤t) (x y : V ι)
    (hx : uniqueOpt (moveFeas g k s) c x) (hy : uniqueOpt (moveFeas g k t) c y)
    (hp : 0<g k x+s) (hpy : g k y+t≤p) :
    t-s≤p := by
  have he := relax_same g c k hg hc hst x y hx hy.1 hp
  subst y
  linarith

def tilted (c z : V ι → ℝ) (t : ℝ) (x : V ι) := c x+t*z x

theorem down_fiber (F : Set (V ι)) (c z : V ι → ℝ) {s t p δ : ℝ} (hp : 0<p) (hst : s≤t)
    (x y x' : V ι) (hx : optimum F (tilted c z s) x)
    (hy : optimum F (tilted c z t) y) (hy' : x'∈F)
    (hzx : p≤z x) (hzx' : z x'≤p/2)
    (hgap : tilted c z t y-tilted c z t x'≤δ) :
    t-s≤2*δ/p := by
  have h1 := hx.2 x' hy'
  have h2 := hy.2 x hx.1
  unfold tilted at h1 h2 hgap
  have h := mul_le_mul_of_nonneg_left (show p/2≤z x-z x' by linarith) (sub_nonneg.mpr hst)
  exact (le_div_iff₀ hp).mpr (by nlinarith only [h1,h2,hgap,h])

theorem up_fiber (F : Set (V ι)) (c z : V ι → ℝ) {s t p δ : ℝ} (hp : 0<p) (hst : s≤t)
    (x y x' : V ι) (hx : optimum F (tilted c z s) x)
    (hy : optimum F (tilted c z t) y) (hx' : x'∈F)
    (hzy : z y=0) (hzx' : p/2≤z x')
    (hgap : tilted c z s x-tilted c z s x'≤δ) :
    t-s≤2*δ/p := by
  have h1 := hx.2 y hy.1
  have h2 := hy.2 x' hx'
  unfold tilted at h1 h2 hgap
  have h := mul_le_mul_of_nonneg_left (show p/2≤z x'-z y by linarith) (sub_nonneg.mpr hst)
  exact (le_div_iff₀ hp).mpr (by nlinarith only [h1,h2,hgap,h])

#print axioms relax_same
#print axioms positive_fiber
#print axioms down_fiber
#print axioms up_fiber
end LPLine
