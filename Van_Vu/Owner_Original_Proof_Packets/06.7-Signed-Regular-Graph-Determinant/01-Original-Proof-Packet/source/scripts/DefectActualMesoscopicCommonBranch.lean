import scripts.DefectActualMesoscopicBranchMoment
import scripts.DefectActualMesoscopicUpperSeed
import scripts.DefectActualMesoscopicGridTail
/-! One good set for the entire real-height continuum. Only the integer
center tests enter the excluded event; this costs at most a constant / T.
All graph-law hypotheses are discharged by the actual graph estimates. -/
noncomputable section
open Filter Set MeasureTheory GeneralizedBulk GeneralizedBulk.Graph
open scoped Classical Topology
open Vu.DefectCanonicalSourceSpectrum Vu.DefectActualMesoscopicGraphStationarity Vu.DefectActualMesoscopicBranchRestart
open Vu.DefectActualMicroscopicTransfer Vu.DefectActualEdgeResolventMoments Vu.DefectActualMesoscopicDisplacement
namespace Vu.DefectActualMesoscopicCommonBranch
theorem actual {m:ℕ}(hm:0 < m)(N T J:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)
 [∀n,Nonempty (RegularGraph (N n) (m+2))](hT:∀n,0<T n)(hTlim:Tendsto T atTop atTop)
 (hcap:∀ᶠ n in atTop,(J n:ℝ)≤Real.log (N n:ℝ)^402 ∧ (J n:ℝ)^2≤N n)
 (hη:Tendsto (fun n=>(J n:ℝ)/(N n:ℝ)) atTop (𝓝 0))
 (hlo:∀ᶠ n in atTop,Vu.DefectUniformGraphEndpoint.etaLower (N n) 401≤(J n:ℝ)/(N n:ℝ)):
 ∃C:ℝ,0<C ∧∃S:(n:ℕ)→Set (RegularGraph (N n) (m+2)),
 Tendsto (fun n=>(regularGraphLaw (N n) (m+2)).real (S n)ᶜ) atTop (𝓝 0) ∧
 ∀ᶠ n in atTop,∀t∈Icc (T n:ℝ) (J n:ℝ),
 (∫g,if g∈S n then |scalarDeviation (localGraph g) t| else 0 ∂regularGraphLaw (N n) (m+2))≤C/t:=by
 let d:=m+2;have hd:3≤d:=by dsimp [d];omega
 let a:=densityZero d*rad d;have hσ:=densityZero_pos d hd;have hr:0<rad d:=div_pos hσ (by norm_num)
 have ha:0<a:=mul_pos hσ hr
 obtain ⟨K,hK,H⟩:=Vu.DefectActualMesoscopicPolylogTest.actual hm N hn hi 402
 let P:=fun n=>regularGraphLaw (N n) d
 let E(n k:ℕ):Set (RegularGraph (N n) d):={g|a<A₀ (localGraph g) ((k:ℝ)/N n)}
 let F(n:ℕ):Set (RegularGraph (N n) d):={g|rad d<‖signal (localGraph g) ((J n:ℝ)/(N n:ℝ))-root d‖}
 let D(n:ℕ):Set (RegularGraph (N n) d):={g|∃j:ℕ,j<J n-T n ∧g∈E n (T n+j)}
 let S(n:ℕ):Set (RegularGraph (N n) d):=(F n∪D n)ᶜ
 have hF:=Vu.DefectActualMesoscopicUpperSeed.actual d hd N hi hn _ hη hlo
 let k:=K/a^2
 have hk:0<k:=div_pos hK (sq_pos_of_pos ha)
 have hD:∀ᶠ n in atTop,(P n).real (D n)≤2*k/(T n:ℝ):=by
   filter_upwards [H,hcap] with n hn' hcap'
   letI:IsProbabilityMeasure (P n):=regularGraphLaw_isProbability (N n) d
   have h:=Vu.DefectActualMesoscopicGridTail.union (P n) (E n) (T n) (hT n) k hk.le (J n-T n) (by
     intro j hj
     have ht:1≤((T n+j:ℕ):ℝ):=by exact_mod_cast (show 1≤T n+j by have :=hT n;omega)
     have hb:((T n+j:ℕ):ℝ)≤J n:=by exact_mod_cast (show T n+j≤J n by omega)
     have hh:=hn' _ ht (hb.trans hcap'.1)
     exact (Vu.DefectActualMesoscopicGridTail.mark ((T n+j:ℕ)/ (N n:ℝ)) a ha).trans ((div_le_div_of_nonneg_right hh (sq_nonneg a)).trans_eq (by dsimp [k];ring)))
   exact h.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity:0≤2*k)).trans_eq (by ring))
 have hT':Tendsto (fun n=>(T n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hTlim
 have hinv:Tendsto (fun n=>1/(T n:ℝ)) atTop (𝓝 0):=by simpa only [one_div] using tendsto_inv_atTop_zero.comp hT'
 have hDlim:Tendsto (fun n=>(P n).real (D n)) atTop (𝓝 0):=by
   apply squeeze_zero' (Eventually.of_forall (fun _=>measureReal_nonneg)) hD
   simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp hT').const_mul (2*k)
 have hS:Tendsto (fun n=>(P n).real (S n)ᶜ) atTop (𝓝 0):=by
   apply squeeze_zero' (Eventually.of_forall (fun _=>measureReal_nonneg)) _ (by simpa only [add_zero] using hF.add hDlim)
   filter_upwards with n;letI:=regularGraphLaw_isProbability (N n) d
   simpa only [S,compl_compl] using measureReal_union_le (μ:=P n) (F n) (D n)
 let b:=Vu.DefectActualMesoscopicBranchMoment.B d
 have hb:0<b:=by dsimp [b,Vu.DefectActualMesoscopicBranchMoment.B];positivity
 refine ⟨b*(1+K),by positivity,S,hS,?_⟩
 have hx:Tendsto (fun n=>1/(N n:ℝ)) atTop (𝓝 0):=by simpa only [one_div] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hi)
 have he:Tendsto (fun n=>(J n:ℝ)/(N n:ℝ)+1/(N n:ℝ)) atTop (𝓝 0):=by simpa only [add_zero] using hη.add hx
 have hε:Tendsto (fun n=>252*((J n:ℝ)/(N n:ℝ)+1/(N n:ℝ))) atTop (𝓝 0):=by simpa using he.const_mul 252
 filter_upwards [H,hcap,hinv.eventually_le_const (show 0<rad d/4 by positivity),hη.eventually_le_const zero_lt_one,he.eventually_le_const (by norm_num:0<(1/10000:ℝ)),hε.eventually_le_const ha] with n hn' hj hst hη₁ hsmall hε'
 intro t ht
 have hT₁:1≤(T n:ℝ):=by exact_mod_cast hT n
 have ht':=hT₁.trans ht.1
 have hx':0<(N n:ℝ):=Nat.cast_pos.mpr (hn n)
 have comp:=div_le_div_of_nonneg_right ht.2 hx'.le
 apply Vu.DefectActualMesoscopicBranchMoment.moment (S n) (hn n) hd t K ht' ((pow_le_pow_left₀ (zero_le_one.trans ht') ht.2 2).trans hj.2) ((add_le_add_right comp _).trans hsmall) _ (hn' t ht' (ht.2.trans hj.1))
 intro g hg
 have hf:g∉F n:=fun h=>hg (Or.inl h)
 have hg':g∉D n:=fun h=>hg (Or.inr h)
 apply Vu.DefectActualMesoscopicGridDescent.actual (localGraph g) (hn n) hd (T n) (J n) (hT n) hst hη₁ hsmall hε' (le_of_not_gt hf) _ t ht.1 ht.2
 intro i hi' hj';apply le_of_not_gt;intro h
 apply hg';refine ⟨i-T n,by omega,?_⟩
 simpa only [Nat.add_sub_of_le hi'] using h
#print axioms actual
end Vu.DefectActualMesoscopicCommonBranch
