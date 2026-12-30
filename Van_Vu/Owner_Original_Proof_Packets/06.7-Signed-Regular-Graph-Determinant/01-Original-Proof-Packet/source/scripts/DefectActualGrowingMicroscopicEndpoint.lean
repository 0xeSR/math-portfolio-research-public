import scripts.DefectActualFixedMicroscopicEndpoint
/-! Actual growing lower window, without a common event in height:
the fixed scale-one cap and gap suffice whenever Y_n²=o(sqrt(log N)).
In particular one may anchor the intermediate anti-inversion argument at
a diverging height, not at an unproved microscopic rate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
open Vu.DefectActualMicroscopicTransfer Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualGrowingMicroscopicEndpoint
theorem actual (d:ℕ)(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hlim:Tendsto N atTop atTop)
 [hh:∀n,Nonempty (RegularGraph (N n) d)](Y:ℕ→ℝ)(hY:∀n,0<Y n)
 (hscale:Tendsto (fun n=>Real.sqrt (Real.log (N n:ℝ))/(Y n)^2) atTop atTop):
 ∀b>0,Tendsto (fun n=>(regularGraphLaw (N n) d).real {g|b< |microError g (Y n)/Real.sqrt (Real.log (N n:ℝ))|}) atTop (𝓝 0):=by
 let σ:ℝ→ℝ:=fun r=>Real.sqrt (Real.log (N ⌊r⌋₊:ℝ))/(Y ⌊r⌋₊)^2
 have hσ:Tendsto (fun n:ℕ=>σ n) atTop atTop:=by simpa only [σ,Nat.floor_natCast] using hscale
 have hg:∀ε>0,∃δ>0,∀ᶠ n in atTop,(regularGraphLaw (N n) d).real {g|microscopicGap (hn n) g<δ}<ε:=by
   intro ε he
   obtain ⟨δ,hδ,hw⟩:=@Vu.DefectActualPhysicalGraphGap.actual d hd N hn hlim hh ε he
   exact ⟨δ,hδ,by simpa only [microscopicGap_lt_iff] using hw⟩
 have h:=Vu.DefectGapCapProbability.normalized_gap_cap (fun n=>regularGraphLaw (N n) d)
   (fun n g=>microscopicGap (hn n) g) (fun _ g=>microscopicCap g) (fun n g=>microError g (Y n)/(Y n)^2)
   (fun δ=>(1+1/δ^2)/2) σ (fun _ _=>by positivity) hσ hg (Vu.DefectActualFixedMicroscopicEndpoint.cap d hd N hn hlim) (by
     intro δ hδ n G hG;rw [abs_div,abs_of_pos (sq_pos_of_pos (hY n)),div_le_iff₀ (sq_pos_of_pos (hY n))]
     have hb:=microError_bound G (hn n) hd (Y n) δ (hY n) hδ hG
     linarith only [hb])
 have he(n:ℕ)(G:RegularGraph (N n) d):microError G (Y n)/(Y n)^2/σ n=microError G (Y n)/Real.sqrt (Real.log (N n:ℝ)):=by
   simp only [σ,Nat.floor_natCast,div_div_div_cancel_right₀ (pow_ne_zero 2 (hY n).ne')]
 simpa only [he] using h
def eighthRoot (N:ℕ):ℝ:=Real.sqrt (Real.sqrt (Real.sqrt (Real.log (N:ℝ))))
theorem explicit (d:ℕ)(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,1<N n)(hlim:Tendsto N atTop atTop)
 [∀n,Nonempty (RegularGraph (N n) d)]:
 ∀b>0,Tendsto (fun n=>(regularGraphLaw (N n) d).real {g|b< |microError g (eighthRoot (N n))/Real.sqrt (Real.log (N n:ℝ))|}) atTop (𝓝 0):=by
 apply actual d hd N (fun n=>Nat.zero_lt_one.trans (hn n)) hlim
 · intro n;unfold eighthRoot;apply Real.sqrt_pos.2;apply Real.sqrt_pos.2;apply Real.sqrt_pos.2
   exact Real.log_pos (by exact_mod_cast hn n)
 · have hsqrt:Tendsto Real.sqrt atTop atTop:=by change Tendsto (fun x:ℝ=>Real.sqrt x) atTop atTop;simpa only [Real.sqrt_eq_rpow] using tendsto_rpow_atTop (show 0<(1/2:ℝ) by norm_num)
   have ht:=hsqrt.comp (hsqrt.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hlim)))
   apply ht.congr';apply Eventually.of_forall;intro n
   let s:=Real.sqrt (Real.log (N n:ℝ));have hs:0<s:=Real.sqrt_pos.2 (Real.log_pos (by exact_mod_cast hn n))
   change Real.sqrt s=s/Real.sqrt (Real.sqrt s)^2
   rw [Real.sq_sqrt (Real.sqrt_nonneg _),eq_div_iff (Real.sqrt_pos.2 hs).ne',←sq,Real.sq_sqrt hs.le]
#print axioms actual
#print axioms explicit
end Vu.DefectActualGrowingMicroscopicEndpoint
