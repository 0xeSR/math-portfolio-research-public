import scripts.DefectAlternateNormedJet
import scripts.DefectActualPhysicalLogTaylor
/-! The actual switch denominator is a quadratic polynomial in ten
centered physical entries. Uniform homogeneous bounds give a true
cubic, Ward-integrable error for the signed log expansion. -/
noncomputable section
open Metric
open scoped Classical BigOperators
open Vu.DefectAlternateNumeratorJet Vu.DefectActualPhysicalLogTaylor
namespace Vu.DefectActualLogCoordinateBounds
def funR (u : ℂ × ℂ × X) : ℂ × ℂ:=(d1 u.1 u.2.1 u.2.2,d2 u.2.2)
theorem continuousR:Continuous funR:=by unfold funR d1 d2;fun_prop
theorem bound:∃C:ℝ,0≤C ∧∀(m p:ℂ)(x:X),‖m‖≤1→‖p‖≤1→
   ‖d1 m p x‖≤C*‖x‖ ∧ ‖d2 x‖≤C*‖x‖^2:=by
  let U:=closedBall (0:ℂ) 1;let W:=closedBall (0:X) 1
  have hU:IsCompact U:=isCompact_closedBall _ _;have hW:IsCompact W:=isCompact_closedBall _ _
  obtain ⟨B,hB⟩:=(hU.prod (hU.prod hW)).exists_bound_of_continuousOn continuousR.continuousOn
  let C:=max 0 B;refine ⟨C,le_max_left ..,?_⟩
  intro m p x hm hp
  let θ:ℂ:=(‖x‖:ℝ);let v:X:=θ⁻¹ • x
  have hθ:‖θ‖=‖x‖:=by simp [θ,Real.norm_eq_abs]
  have hscale:θ • v=x:=by
    by_cases hn:θ=0
    · have hx:‖x‖=0:=by simpa only [hn,norm_zero] using hθ.symm
      have hz:x=0:=norm_eq_zero.mp hx;simp [v,hz]
    · unfold v;rw [smul_smul,mul_inv_cancel₀ hn,one_smul]
  have hv:‖v‖≤1:=by
    unfold v;rw [norm_smul,norm_inv,hθ];by_cases hh:‖x‖=0
    · simp [hh]
    · rw [inv_mul_cancel₀ hh]
  have hmem:(m,p,v)∈U×ˢ(U×ˢW):=⟨by simpa only [U,mem_closedBall,dist_zero_right] using hm,
    by simpa only [U,mem_closedBall,dist_zero_right] using hp,by simpa only [W,mem_closedBall,dist_zero_right] using hv⟩
  have h0:‖funR (m,p,v)‖≤C:=(hB (m,p,v) hmem).trans (le_max_right ..)
  have h₁:‖d1 m p v‖≤C:=(norm_fst_le (funR (m,p,v))).trans h0
  have h₂:‖d2 v‖≤C:=(norm_snd_le (funR (m,p,v))).trans h0
  have hhom:d1 m p x=θ*d1 m p v ∧ d2 x=θ^2*d2 v:=by
    constructor
    · conv_lhs => rw [←hscale]
      simp [d1,Pi.smul_apply,smul_eq_mul];ring
    · conv_lhs => rw [←hscale]
      simp [d2,Pi.smul_apply,smul_eq_mul];ring
  rw [hhom.1,hhom.2,norm_mul,norm_mul,norm_pow,hθ,mul_comm C ‖x‖,mul_comm C (‖x‖^2)]
  exact ⟨mul_le_mul_of_nonneg_left h₁ (norm_nonneg _),mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)⟩
theorem log_jet:∃C:ℝ,0≤C ∧∀(m p:ℂ)(x:X)(E:ℝ),Vu.DefectActualAlternateNumerator.q m m p=0→‖m‖≤1→‖p‖≤1→‖x‖≤E→E≤1→
  let w:=den m p 1 x-1;let S:=∑i,‖x i‖^2
  ‖w‖≤1/2 → ‖w‖≤C*‖x‖ ∧
  |Real.log ‖1+w‖-(w-(d1 m p x)^2/2).re|≤C*E*S ∧
  |Real.log ‖1+w‖|^3≤C*E*S:=by
  obtain ⟨K,hK,hb⟩:=bound
  let C:=2*K+(2*K)^3+2*K^2+(3*K)^3
  have hK3:0≤K^3:=pow_nonneg hK _
  refine ⟨C,by unfold C;positivity,?_⟩
  intro m p x E hq hm hp hE h1 w S hw
  let t:=‖x‖;let v:=d1 m p x;let r:=d2 x
  have ht:0≤t:=norm_nonneg _
  have h₁:‖v‖≤K*t:=(hb m p x hm hp).1
  have h₂:‖r‖≤K*t^2:=(hb m p x hm hp).2
  have hwu:w=v+r:=by dsimp only [w];rw [den_expand m p 1 x hq];simp only [one_mul,one_pow];ring
  have hs:t^2≤S:=Vu.DefectAlternateNormedJet.sq_sup x
  have h3:t^3≤E*S:=by rw [pow_succ,mul_comm];exact mul_le_mul hE hs (sq_nonneg _) (ht.trans hE)
  have hsmall:t^2≤t:=by nlinarith only [mul_nonneg ht (sub_nonneg.mpr (hE.trans h1))]
  have hA:‖w‖≤2*K*t:=by rw [hwu];nlinarith only [norm_add_le v r,h₁,h₂,mul_le_mul_of_nonneg_left hsmall hK]
  have hr:w^2-v^2=r*(w+v):=by rw [hwu];ring
  have hdiff:‖w^2-v^2‖≤3*K^2*t^3:=by
    rw [hr,norm_mul];apply (mul_le_mul h₂ ((norm_add_le ..).trans (add_le_add hA h₁)) (norm_nonneg _) (by positivity)).trans_eq;ring
  have hlog:|Real.log ‖1+w‖-(w-w^2/2).re|≤‖w‖^3:=(second w hw).2
  have hmid:|(w-w^2/2).re-(w-v^2/2).re|≤(3*K^2*t^3)/2:=by
    have hh:=Complex.abs_re_le_norm ((v^2-w^2)/2)
    rw [show (v^2-w^2)/2=(w-w^2/2)-(w-v^2/2) by ring,Complex.sub_re] at hh
    apply hh.trans;rw [show (w-w^2/2)-(w-v^2/2)=(v^2-w^2)/2 by ring,norm_div,Complex.norm_ofNat,norm_sub_rev]
    exact div_le_div_of_nonneg_right hdiff (by norm_num)
  have hsmall3:=pow_le_pow_left₀ (norm_nonneg w) hA 3
  have hB:|Real.log ‖1+w‖-(w-v^2/2).re|≤((2*K)^3+2*K^2)*t^3:=by
    have htri:=abs_add_le (Real.log ‖1+w‖-(w-w^2/2).re) ((w-w^2/2).re-(w-v^2/2).re)
    rw [sub_add_sub_cancel] at htri
    nlinarith only [htri,hlog,hmid,hsmall3,mul_nonneg (sq_nonneg K) (pow_nonneg ht 3)]
  have hD:|Real.log ‖1+w‖|^3≤(3*K)^3*t^3:=by
    have ha:|Real.log ‖1+w‖|≤3*K*t:=by linarith only [size w hw,hA]
    exact (pow_le_pow_left₀ (abs_nonneg _) ha 3).trans_eq (by ring)
  have hES:0≤E*S:=(pow_nonneg ht 3).trans h3
  have hA':2*K≤C:=by unfold C;linarith only [pow_nonneg (show 0≤2*K by positivity) 3,pow_nonneg (show 0≤3*K by positivity) 3,sq_nonneg K]
  have hB':(2*K)^3+2*K^2≤C:=by unfold C;linarith only [hK,pow_nonneg (show 0≤3*K by positivity) 3]
  have hD':(3*K)^3≤C:=by unfold C;linarith only [hK,pow_nonneg (show 0≤2*K by positivity) 3,sq_nonneg K]
  rw [mul_assoc C E S]
  refine ⟨hA.trans (mul_le_mul_of_nonneg_right hA' ht),hB.trans (mul_le_mul hB' h3 (pow_nonneg ht 3) (by unfold C;positivity)),hD.trans (mul_le_mul hD' h3 (pow_nonneg ht 3) (by unfold C;positivity))⟩
#print axioms bound
#print axioms log_jet
end Vu.DefectActualLogCoordinateBounds
