import scripts.DefectActualGrowingMicroscopicEndpoint
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Classical
open Vu.DefectActualMicroscopicTransfer Vu.DefectUniformGraphEndpoint Vu.DefectActualPotentialDeriv
namespace Vu.DefectActualCenteredGrowingEndpoint
theorem finite {N d:ℕ}(η:ℝ)(hn:0<N)(hd:3≤d)(hy:0<η):
 |(N:ℝ)*(mckayPotential d (microHeight N d η)-center d)|≤η/(2*densityZero d):=by
 have hn':0<(N:ℝ):=by exact_mod_cast hn
 have hσ:=densityZero_pos d hd
 have hh:0≤ microHeight N d η:=div_nonneg hy.le (microScale_pos N d hn hd).le
 rw [abs_mul,abs_of_pos hn']
 apply (mul_le_mul_of_nonneg_left (mckayPotential_diff_bound d _ hd hh) hn'.le).trans_eq
 unfold microHeight microScale;field_simp [hn'.ne',hσ.ne'];ring
theorem actual (N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)
 [∀n,Nonempty (RegularGraph (N n) d)](Y:ℕ→ℝ)(hY:∀n,0<Y n)
 (hs:Tendsto (fun n=>Real.sqrt (Real.log (N n:ℝ))/(Y n)^2) atTop atTop)
 (ht:Tendsto (fun n=>Y n/Real.sqrt (Real.log (N n:ℝ))) atTop (𝓝 0)):
 ∀b>0,Tendsto (fun n=>(regularGraphLaw (N n) d).real {g|b< |microscopicCenteredNormalized (N n) d (Y n) g-realNormalized (N n) d g|}) atTop (𝓝 0):=by
 have hm:=Vu.DefectActualGrowingMicroscopicEndpoint.actual d hd N (fun n=>Nat.zero_lt_one.trans (hn n)) hi Y hY hs
 intro b hb;let C:=2*densityZero d;have hC:0<C:=mul_pos (by norm_num) (densityZero_pos d hd)
 have ht':=ht.eventually (gt_mem_nhds (show (0:ℝ)<b/2*C by positivity))
 apply Metric.tendsto_nhds.2;intro ε he
 filter_upwards [ht',(hm (b/2) (half_pos hb)).eventually (gt_mem_nhds he)] with n hn' hh
 let s:=Real.sqrt (Real.log (N n:ℝ));have hpos:0<s:=Real.sqrt_pos.2 (Real.log_pos (by exact_mod_cast hn n))
 have hevt:{g:RegularGraph (N n) d|b< |microscopicCenteredNormalized (N n) d (Y n) g-realNormalized (N n) d g|}⊆{g|b/2< |microError g (Y n)/s|}:=by
   intro G hg;by_contra hz
   have hz':|microError G (Y n)/s|≤b/2:=le_of_not_gt hz
   have hbound:=finite (N:=N n) (Y n) (Nat.zero_lt_one.trans (hn n)) hd (hY n)
   have hv:|(N n:ℝ)*(mckayPotential d (microHeight (N n) d (Y n))-center d)/s|≤b/2:=by
     rw [abs_div,abs_of_pos hpos];apply (div_le_div_of_nonneg_right hbound hpos.le).trans
     change Y n/C/s≤b/2;rw [div_right_comm];exact (div_le_iff₀ hC).mpr hn'.le
   have hid:microscopicCenteredNormalized (N n) d (Y n) G-realNormalized (N n) d G=microError G (Y n)/s-(N n:ℝ)*(mckayPotential d (microHeight (N n) d (Y n))-center d)/s:=by
     unfold microscopicCenteredNormalized realNormalized microError s;ring
   have ha:=abs_sub (microError G (Y n)/s) ((N n:ℝ)*(mckayPotential d (microHeight (N n) d (Y n))-center d)/s)
   have hgt:=hg;change b< |microscopicCenteredNormalized (N n) d (Y n) G-realNormalized (N n) d G| at hgt;rw [hid] at hgt;linarith only [hgt,ha,hv,hz']
 rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg];exact (measureReal_mono hevt).trans_lt hh
#print axioms finite
#print axioms actual
end Vu.DefectActualCenteredGrowingEndpoint
