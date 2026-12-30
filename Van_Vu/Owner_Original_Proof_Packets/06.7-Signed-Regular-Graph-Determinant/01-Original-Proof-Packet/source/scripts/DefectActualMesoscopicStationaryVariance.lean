import scripts.DefectActualMesoscopicTrueResponse
/-! A stationary identity yields the squared branch test, on a good
set that is NOT assumed invariant under the switch. Pointwise Young
absorption integrates polynomial costs directly (no uniform-in-sample
worst-case log factors). -/
noncomputable section
open scoped BigOperators Classical
namespace Vu.DefectActualMesoscopicStationaryVariance
variable {S:Type*}[Fintype S]
theorem actual (G:S→Prop)[DecidablePred G](A e k b:S→ℝ)(L R:S→ℂ)(t:ℝ)(_ht:0<t)
 (_ha:∀s,0≤A s)(hl:∀s,G s→‖L s-(A s^2:ℝ)‖≤e s*A s/t)
 (hr:∀s,G s→‖R s‖≤k s*A s/t+b s/t^2)
 (hL:∀s,¬G s→‖L s‖≤1)(hR:∀s,¬G s→‖R s‖≤2)
 (hstat:2*(𝔼 s:S,L s)=(𝔼 s:S,R s)):
 (𝔼 s:S,if G s then A s^2 else 0)≤
 (𝔼 s:S,if G s then (b s+(2*e s+k s)^2/4)/t^2 else 4):=by
 have h0: (𝔼 s:S,(2*(L s).re-(R s).re))=0:=by
   rw [Finset.expect_sub_distrib,←Finset.mul_expect]
   have h:=congrArg Complex.re hstat;norm_num [Complex.mul_re] at h
   linarith only [h]
 have hp(s:S):(if G s then A s^2 else 0)≤
   (if G s then (b s+(2*e s+k s)^2/4)/t^2 else 4)+(2*(L s).re-(R s).re):=by
   by_cases hg:G s
   · simp only [if_pos hg]
     have hl':A s^2-(L s).re≤e s*A s/t:=by
       have h:=Complex.re_le_norm ((A s^2:ℝ)-L s)
       rw [norm_sub_rev] at h;simp only [Complex.sub_re,Complex.ofReal_re] at h
       exact h.trans (hl s hg)
     have hr':(R s).re≤k s*A s/t+b s/t^2:=(Complex.re_le_norm _).trans (hr s hg)
     have hy:(2*e s+k s)*A s/t≤A s^2+(2*e s+k s)^2/4/t^2:=by
       have hid:(2*e s+k s)*A s/t=(2*e s+k s)/t*A s:=by ring
       rw [hid, show (2*e s+k s)^2/4/t^2=((2*e s+k s)/t)^2/4 by ring]
       nlinarith only [sq_nonneg (2*A s-(2*e s+k s)/t)]
     have he:(2*e s+k s)*A s/t=2*(e s*A s/t)+k s*A s/t:=by ring
     rw [he] at hy
     rw [add_div];linarith only [hl',hr',hy]
   · simp only [if_neg hg]
     have h': -(L s).re≤1:=by have h:=Complex.re_le_norm (-L s);rw [Complex.neg_re,norm_neg] at h;exact h.trans (hL s hg)
     linarith only [h',(Complex.re_le_norm _).trans (hR s hg)]
 have h:=Finset.expect_le_expect (s:=Finset.univ) (fun s _=>hp s)
 simpa only [Finset.expect_add_distrib,h0,add_zero] using h
#print axioms actual
end Vu.DefectActualMesoscopicStationaryVariance
