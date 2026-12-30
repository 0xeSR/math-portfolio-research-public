import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
open Filter Topology
namespace PNormal
noncomputable section

def reset (p u:ℝ)(l:ℕ):ℝ:=Real.exp (-p*u*l)/(1+Real.exp (-p*u*l))
def skip (p u:ℝ)(l:ℕ):ℝ:=1-reset p u l
def amp (u:ℝ)(l:ℕ):ℝ:=Real.exp (u*l)
def mean (p u:ℝ):ℕ→ℕ→ℝ
  | 0, _ => 1
  | n + 1, l => reset p u l * amp u l * mean p u n 1 + skip p u l*mean p u n (l+1)
def survival (p u:ℝ):ℕ→ℕ→ℝ
  | 0, _ => 1
  | n + 1, l => skip p u l*survival p u n (l+1)
lemma reset_pos (p u:ℝ)(l:ℕ):0<reset p u l:=by unfold reset;positivity
lemma reset_le_one (p u:ℝ)(l:ℕ):reset p u l≤1:=by
  unfold reset; apply (div_le_iff₀ (by positivity)).mpr; linarith
lemma skip_nonneg (p u:ℝ)(l:ℕ):0≤skip p u l:=sub_nonneg.mpr (reset_le_one _ _ _)
lemma amp_ge_one (u:ℝ)(hu:0≤u)(l:ℕ):1≤amp u l:=by unfold amp;rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by positivity)
lemma mean_ge_one (p u:ℝ)(hu:0≤u)(n l:ℕ):1≤mean p u n l:=by
  induction n generalizing l with
  |zero=>simp [mean]
  |succ n ih=>
    rw [mean]
    have ha:=amp_ge_one u hu l
    have h1:=mul_le_mul (show 1≤amp u l from ha) (ih 1) (by norm_num) (by positivity : 0≤amp u l)
    have h2:=mul_le_mul_of_nonneg_left h1 (reset_pos p u l).le
    have h3:=mul_le_mul_of_nonneg_left (ih (l+1)) (skip_nonneg p u l)
    simp only [one_mul,mul_one] at h2 h3
    rw [mul_assoc]
    unfold skip at *
    linarith
lemma mean_step_mono (p u:ℝ)(hu:0≤u)(n l:ℕ):mean p u n l≤mean p u (n+1) l:=by
  induction n generalizing l with
  |zero=>exact mean_ge_one p u hu 1 l
  |succ n ih=>
    simp only [mean]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih 1) (mul_nonneg (reset_pos p u l).le (Real.exp_pos _).le))
      (mul_le_mul_of_nonneg_left (ih (l+1)) (skip_nonneg p u l))
lemma mean_mono (p u:ℝ)(hu:0≤u)(l:ℕ):Monotone (fun n=>mean p u n l):=monotone_nat_of_le_succ (fun n=>mean_step_mono p u hu n l)
lemma survival_nonneg (p u:ℝ)(n l:ℕ):0≤survival p u n l:=by
  induction n generalizing l with
  |zero=>norm_num [survival]
  |succ n ih=>exact mul_nonneg (skip_nonneg p u l) (ih _)
lemma survival_le_one (p u:ℝ)(n l:ℕ):survival p u n l≤1:=by
  induction n generalizing l with
  |zero=>norm_num [survival]
  |succ n ih=>
    rw [survival]
    have hh:skip p u l≤1:=by unfold skip;linarith [reset_pos p u l]
    simpa using mul_le_mul hh (ih (l+1)) (survival_nonneg _ _ _ _) (by norm_num : 0≤(1:ℝ))
lemma amp_ge_first (u:ℝ)(hu:0≤u)(l:ℕ)(hl:1≤l):Real.exp u≤amp u l:=by
  unfold amp;apply Real.exp_le_exp.mpr
  have hlr:1≤(l:ℝ):=by exact_mod_cast hl
  nlinarith [mul_nonneg hu (show 0≤(l:ℝ)-1 by linarith)]

/-- First reset during a block, retaining its multiplier and dropping only
nonnegative no-reset contribution. The actual mean is monotonic in horizon. -/
theorem first_reset_bound (p u:ℝ)(hu:0≤u)(n N l:ℕ)(hl:1≤l):
    Real.exp u*(1-survival p u N l)*mean p u n 1≤mean p u (n+N) l:=by
  induction N generalizing l with
  |zero=>simp [survival];exact (by linarith [mean_ge_one p u hu n l])
  |succ N ih=>
    rw [show n+(N+1)=n+N+1 by omega,mean,survival]
    have hmono:=mean_mono p u hu 1 (show n≤n+N by omega)
    have hmn:0≤mean p u n 1:=(by linarith [mean_ge_one p u hu n 1])
    have hA:=mul_le_mul (amp_ge_first u hu l hl) hmono hmn (by unfold amp;positivity)
    have hreset:=mul_le_mul_of_nonneg_left hA (reset_pos p u l).le
    have hskip:=mul_le_mul_of_nonneg_left (ih (l+1) (by omega)) (skip_nonneg p u l)
    have hsum:=add_le_add hreset hskip
    calc
      _ = reset p u l*(Real.exp u*mean p u n 1)+skip p u l*(Real.exp u*(1-survival p u N (l+1))*mean p u n 1):=by unfold skip;ring
      _ ≤ _ := by rw [mul_assoc (reset p u l) (amp u l)];exact hsum

lemma reset_ge_quarter (p u:ℝ)(hp:0<p)(hu:0≤u)(l N:ℕ)(hl:l≤N)(hb:p*u*N≤1):1/4≤reset p u l:=by
  have hcl : (l:ℝ)≤N:=by exact_mod_cast hl
  have hpu:0≤p*u:=mul_nonneg hp.le hu
  have h := mul_le_mul_of_nonneg_left hcl hpu
  have he : Real.exp (-1)≤Real.exp (-p*u*l) := Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg] at he
  have h3:1/3≤(Real.exp 1)⁻¹:=by rw [←one_div]; apply (le_div_iff₀ (Real.exp_pos _)).mpr; nlinarith [Real.exp_one_lt_three]
  have h4:=h3.trans he
  unfold reset
  apply (le_div_iff₀ (by positivity)).mpr
  linarith
lemma survival_le_quarter (p u:ℝ)(hp:0<p)(hu:0≤u)(N l K:ℕ)
    (hl:l+N≤K+1)(hb:p*u*K≤1):survival p u N l≤(3/4:ℝ)^N:=by
  induction N generalizing l with
  |zero=>norm_num [survival]
  |succ N ih=>
    rw [survival,pow_succ]
    have hq:=reset_ge_quarter p u hp hu l K (by omega) hb
    have hs:skip p u l≤3/4:=by unfold skip;linarith
    have hrec:=ih (l+1) (by omega)
    have hmul:=mul_le_mul hs hrec (survival_nonneg _ _ _ _) (by norm_num : 0≤(3/4:ℝ))
    simpa [mul_comm] using hmul

/-- For any fixed real p>0 choose a constant block length and parameter u
so the expected retained amplification per block is strictly above one. -/
theorem exists_exp_block (p:ℝ)(hp:0<p):∃ (u:ℝ) (N:ℕ),0<u ∧ 0<N ∧
    1<Real.exp u*(1-survival p u N 1) := by
  have hlim := (tendsto_self_mul_const_pow_of_lt_one (r:=(3/4:ℝ)) (by norm_num) (by norm_num)).const_mul p
  have he : ∀ᶠ N:ℕ in atTop,p*((N:ℝ)*(3/4:ℝ)^N)<1/2:=hlim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨B,hB⟩:=eventually_atTop.1 he
  obtain ⟨M,hM⟩:=exists_nat_ge (1/p)
  let N:=max B (M+1)
  have hN:0<N:=(Nat.succ_pos M).trans_le (le_max_right _ _)
  have hNr:0<(N:ℝ):=by exact_mod_cast hN
  have hNbig:1/p≤(N:ℝ):=hM.trans (by exact_mod_cast (show M≤N by omega))
  have hpN:1≤p*(N:ℝ):=by rw [←div_le_iff₀' hp];exact hNbig
  let u:ℝ:=1/(p*N)
  have hu:0<u:=by dsimp [u];positivity
  have hu1:u≤1:=by dsimp [u];exact (div_le_one (by positivity)).mpr hpN
  have hpu:p*u*(N:ℝ)=1:=by dsimp [u];field_simp
  have hS:=survival_le_quarter p u hp hu.le N 1 N (by omega) hpu.le
  have hsmall:=hB N (le_max_left _ _)
  have hpos:0<p*(N:ℝ):=by positivity
  have hsmall' : (3/4:ℝ)^N<u/2:=by
    dsimp [u]
    have hh : (1/(p*(N:ℝ)))/2=1/(p*(N:ℝ)*2) := by ring
    rw [hh]
    apply (lt_div_iff₀ (by positivity : 0<p*(N:ℝ)*2)).mpr
    nlinarith [hsmall]
  have hSn:=survival_nonneg p u N 1
  have hhalf:survival p u N 1<u/2:=hS.trans_lt hsmall'
  have hU: (1+u)*survival p u N 1<u:=by
    calc _≤2*survival p u N 1:=mul_le_mul_of_nonneg_right (by linarith) hSn
         _<_:=by linarith
  have h1 : 1<(1+u)*(1-survival p u N 1):=by nlinarith
  refine ⟨u,N,hu,hN, h1.trans_le ?_⟩
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (survival_le_one p u N 1))
  linarith [Real.add_one_le_exp u]

/-- Actual renewal process exponential lower bound along all block multiples. -/
theorem exponential_mean (p:ℝ)(hp:0<p):∃ (u W:ℝ)(N:ℕ),0<u ∧ 1<W ∧ 0<N ∧ ∀ k:ℕ,W^k≤mean p u (k*N) 1:=by
  obtain ⟨u,N,hu,hN,hW⟩:=exists_exp_block p hp
  let W:=Real.exp u*(1-survival p u N 1)
  refine ⟨u,W,N,hu,hW,hN,?_⟩
  intro k
  induction k with
  |zero=>simp [mean]
  |succ k ih=>
    rw [pow_succ,Nat.succ_mul,mul_comm (W^k) W]
    exact (mul_le_mul_of_nonneg_left ih (by linarith :0≤W)).trans (first_reset_bound p u hu.le (k*N) N 1 (by norm_num))

#print axioms first_reset_bound
#print axioms exists_exp_block
#print axioms exponential_mean
end
end PNormal
