import scripts.DefectActualSignedEntryGood
import scripts.DefectActualMesoscopicStochasticEndpoint
/-! The graph-dependent genuine normalized log-magnitude mark has vanishing
change under the ordinary switch, in the true proposal law. The absolute
value is computed before the toggle, avoiding conditional sign independence. -/
noncomputable section
open Filter MeasureTheory
open scoped Classical BigOperators Topology
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSignedSwitchCap Vu.DefectActualTwoSidedStarBudget
open Vu.DefectActualSimpleSwitchRatio Vu.DefectUniformGraphEndpoint Vu.DefectActualMesoscopicCompression
namespace Vu.DefectActualSignedSwitchTransfer
variable {N d:ℕ}
theorem graphMass(P:RegularGraph N d→Prop)(hn:0<N)(hd:0<d):
 mass (fun s:Proposal N d=>P (graphOf s))=mass P:=by
 unfold mass
 rw [Vu.DefectActualOrdinaryBoundaryFlux.proposal_real]
 apply Finset.expect_congr rfl;intro G _
 letI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];exact Nat.mul_pos hn hd)
 change (𝔼 a:OrientedEdge G,𝔼 b:OrientedEdge G,if P G then (1:ℝ) else 0)=_
 simp only [Fintype.expect_const]
theorem before_after(P:RegularGraph N d→Prop)(hn:0<N)(hd:0<d)(E:Proposal N d→Prop)(H:∀s,E s→P (graphOf s) ∨ P (graphOf (T N d s))):
 mass E≤2*mass P:=by
 let X:=fun s:Proposal N d=>if P (graphOf s) then (1:ℝ) else 0
 have hf:(𝔼 s:Proposal N d,X (T N d s))=𝔼 s:Proposal N d,X s:=Fintype.expect_equiv (T N d) (fun s=>X (T N d s)) X (fun _=>rfl)
 have hs(s:Proposal N d):(if E s then (1:ℝ) else 0)≤X s+X (T N d s):=by
   by_cases he:E s
   · rw [if_pos he];rcases H s he with h|h <;> unfold X <;> split_ifs <;> simp_all
   · rw [if_neg he];unfold X;split_ifs <;> norm_num
 have hw:=Finset.expect_le_expect (s:=Finset.univ) (fun s _=>hs s)
 rw [Finset.expect_add_distrib,hf,←two_mul] at hw
 have hx:(𝔼 s:Proposal N d,X s)=mass P:=graphMass P hn hd
 rwa [hx] at hw
theorem realMass [Nonempty (RegularGraph N d)] (P:RegularGraph N d→Prop):
 mass P=(regularGraphLaw N d).real {G|P G}:=by
 letI:Nonempty (GeneralizedBulk.Graph.RegularGraph N d):=(inferInstance:Nonempty (RegularGraph N d))
 have havg:=Vu.DefectActualMesoscopicCutTransfer.avg (N:=N) (d:=d) (fun G=>if P G then (1:ℝ) else 0)
 apply Eq.trans havg
 change (∫ G:RegularGraph N d,(if P G then (1:ℝ) else 0) ∂regularGraphLaw N d)=_
 let A:Set (RegularGraph N d):={G|P G}
 have he:(fun G=>if P G then (1:ℝ) else 0)=A.indicator (fun _=>1):=by funext G;by_cases h:P G <;> simp [A,Set.indicator,h]
 rw [he,integral_indicator (Set.to_countable _).measurableSet,setIntegral_const];simp only [smul_eq_mul,mul_one];rfl
theorem smoothdiff(s:Proposal N d)(B:ℝ)(hη:0<etaLower N 401)(hB:0≤B)(h:safe (graphOf s) (etaLower N 401) B)(h':safe (graphOf (T N d s)) (etaLower N 401) B):
 |smoothNormalized N d 401 (graphOf (T N d s))-smoothNormalized N d 401 (graphOf s)|≤Real.log (upper B)/Real.sqrt (Real.log (N:ℝ)):=by
 unfold smoothNormalized;rw [←sub_div,sub_sub_sub_cancel_right,graphRatio_log_increment _ _ _ hη _,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
 exact div_le_div_of_nonneg_right (logcap s _ B hη hB h h') (Real.sqrt_nonneg _)
theorem actual (N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)[hh:∀n,Nonempty (RegularGraph (N n) d)](ε:ℝ)(hε:0<ε):
 Tendsto (fun n=>mass (fun s:Proposal (N n) d=>ε< |realNormalized (N n) d (graphOf (T (N n) d s))-realNormalized (N n) d (graphOf s)|)) atTop (𝓝 0):=by
 let b:=Vu.DefectActualSignedEntryGood.B d;let η:=fun n=>etaLower (N n) 401
 let B₀:=fun (n:ℕ)(g:RegularGraph (N n) d)=>¬safe g (η n) b
 let B₁:=fun (n:ℕ)(g:RegularGraph (N n) d)=>ε/3< |realNormalized (N n) d g-smoothNormalized (N n) d 401 g|
 let Bad:=fun (n:ℕ)(g:RegularGraph (N n) d)=>B₀ n g ∨ B₁ n g
 have hn':∀n,0<N n:=fun n=>Nat.zero_lt_one.trans (hn n)
 have hb:0≤b:=zero_le_one.trans (Vu.DefectActualSignedEntryGood.pos d hd)
 have h₀:Tendsto (fun n=>mass (B₀ n)) atTop (𝓝 0):=Vu.DefectActualSignedEntryGood.actual d hd N hn' hi η (Eventually.of_forall (fun _=>le_rfl))
 have h₁:Tendsto (fun n=>mass (B₁ n)) atTop (𝓝 0):=by
   simp only [realMass]
   obtain ⟨m,hm,rfl⟩:∃m:ℕ,0 < m ∧ d=m+2:=⟨d-2,by omega,by omega⟩
   exact Vu.DefectActualMesoscopicStochasticEndpoint.smoothing hm N hn hi (ε/3) (by positivity)
 have hbad:Tendsto (fun n=>mass (Bad n)) atTop (𝓝 0):=by
   apply squeeze_zero' (Eventually.of_forall (fun _=>Finset.expect_nonneg (fun _ _=>by split <;> norm_num))) _ (by simpa only [add_zero] using h₀.add h₁)
   filter_upwards with n;unfold mass;rw [←Finset.expect_add_distrib];apply Finset.expect_le_expect;intro G _
   by_cases a:B₀ n G <;> by_cases b:B₁ n G <;> simp [Bad,a,b]
 have hs:Tendsto (fun n=>Real.sqrt (Real.log (N n:ℝ))) atTop atTop:=by
   have hroot:Tendsto Real.sqrt atTop atTop:=by change Tendsto (fun x:ℝ=>Real.sqrt x) atTop atTop;simpa only [Real.sqrt_eq_rpow] using tendsto_rpow_atTop (show 0<(1/2:ℝ) by norm_num)
   exact hroot.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hi))
 have hcap:Tendsto (fun n=>Real.log (upper b)/Real.sqrt (Real.log (N n:ℝ))) atTop (𝓝 0):=by
   simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp hs).const_mul (Real.log (upper b))
 apply squeeze_zero' (Eventually.of_forall (fun _=>Finset.expect_nonneg (fun _ _=>by split <;> norm_num))) _ (by simpa only [mul_zero] using hbad.const_mul 2)
 filter_upwards [hcap.eventually_le_const (show 0<ε/3 by positivity)] with n hc
 apply before_after (Bad n) (hn' n) (by omega);intro s h
 by_contra hnB;push_neg at hnB
 have Bgood(g:RegularGraph (N n) d)(H:¬Bad n g):safe g (η n) b ∧ |realNormalized (N n) d g-smoothNormalized (N n) d 401 g|≤ε/3:=by
   exact ⟨by by_contra hh;exact H (Or.inl hh),le_of_not_gt (fun hw=>H (Or.inr hw))⟩
 have a:=Bgood _ hnB.1;have a':=Bgood _ hnB.2
 have he:0<etaLower (N n) 401:=by
   have hN:1<(N n:ℝ):=by exact_mod_cast hn n
   exact div_pos (pow_pos (Real.log_pos hN) _) (Nat.cast_pos.mpr (hn' n))
 have hmid:=(smoothdiff s b he hb a.1 a'.1).trans hc
 let X:=realNormalized (N n) d;let Y:=smoothNormalized (N n) d 401;let g:=graphOf s;let g':=graphOf (T (N n) d s)
 have ht:=abs_sub_le (X g') (Y g') (X g);have hw:=abs_sub_le (Y g') (Y g) (X g)
 have ha:|Y g-X g|≤ε/3:=by rw [abs_sub_comm];exact a.2
 exact (not_lt_of_ge (ht.trans (by linarith only [hw,hmid,a'.2,ha]))) h
theorem mark (N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)](u ε:ℝ)(hε:0<ε):
 Tendsto (fun n=>mass (fun s:Proposal (N n) d=>ε< ‖Vu.DefectLevyBridge.phase u (realNormalized (N n) d (graphOf (T (N n) d s)))-Vu.DefectLevyBridge.phase u (realNormalized (N n) d (graphOf s))‖)) atTop (𝓝 0):=by
 let a:ℝ:=1+|u|;have ha:0<a:=by dsimp [a];positivity
 have hm:=actual N d hd hn hi (ε/a) (div_pos hε ha)
 apply squeeze_zero' (Eventually.of_forall (fun _=>Finset.expect_nonneg (fun _ _=>by split <;> norm_num))) _ hm
 filter_upwards with n
 unfold mass;apply Finset.expect_le_expect;intro s _
 let x:=realNormalized (N n) d (graphOf s);let y:=realNormalized (N n) d (graphOf (T (N n) d s))
 have h:ε< ‖Vu.DefectLevyBridge.phase u y-Vu.DefectLevyBridge.phase u x‖→ε/a< |y-x|:=by
   intro h;apply (div_lt_iff₀ ha).mpr
   have h₁:=h.trans_le (Vu.DefectActualChartPhaseTransport.phase_lip u x y)
   exact h₁.trans_le (by dsimp [a];nlinarith only [abs_nonneg (y-x)])
 change (if ε< ‖Vu.DefectLevyBridge.phase u y-Vu.DefectLevyBridge.phase u x‖ then (1:ℝ) else 0)≤(if ε/a< |y-x| then 1 else 0)
 split_ifs <;> simp_all
#print axioms mark
#print axioms smoothdiff
#print axioms actual
end Vu.DefectActualSignedSwitchTransfer
