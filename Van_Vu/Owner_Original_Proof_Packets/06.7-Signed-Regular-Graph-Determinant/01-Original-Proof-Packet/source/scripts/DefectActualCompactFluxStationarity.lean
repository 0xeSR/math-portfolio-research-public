import scripts.DefectActualMesoscopicCompression
noncomputable section
open scoped BigOperators Classical
namespace Vu.DefectActualCompactFluxStationarity
theorem actual {S:Type*}[Fintype S] (T:S≃S)(hT:Function.Involutive T)(P:S→Prop)[DecidablePred P](F k:S→ℂ)(V:S→ℝ)
 (hk:∀s,k (T s)= -k s)(hF:∀s,‖F s‖≤1)(hcap:∀s,‖k s‖≤1)(hv:∀s,0≤V s)
 (hresponse:∀s,P s→P (T s)→‖(F s-F (T s))*k s‖≤V s):
 2*‖𝔼 s:S,(if P s then F s*k s else 0)‖≤(𝔼 s:S,if P s then V s else 0)+2*(𝔼 s:S,if P s ∧ ¬P (T s) then (1:ℝ) else 0):=by
 let f:=fun s=>if P s then F s else 0
 let out:=fun s=>if P s ∧ ¬P (T s) then (1:ℝ) else 0
 let inp:=fun s=>if ¬P s ∧ P (T s) then (1:ℝ) else 0
 have he:(𝔼 s:S,inp s)=𝔼 s:S,out s:=by
   apply Fintype.expect_equiv T inp out
   intro s;simp only [inp,out,hT s,and_comm]
 have hp(s:S):‖(f s-f (T s))*k s‖≤(if P s then V s else 0)+out s+inp s:=by
   by_cases ha:P s <;> by_cases hb:P (T s)
   · simpa only [f,out,inp,if_pos ha,if_pos hb,ha,hb,not_true_eq_false,and_false,false_and,ite_false,add_zero] using hresponse s ha hb
   · simp only [f,out,inp,if_pos ha,if_neg hb,ha,hb,not_false_eq_true,not_true_eq_false,and_true,false_and,and_self,ite_true,ite_false,add_zero,sub_zero,norm_mul]
     exact (mul_le_mul (hF s) (hcap s) (norm_nonneg _) zero_le_one).trans (by linarith only [hv s])
   · simp only [f,out,inp,if_neg ha,if_pos hb,ha,hb,not_false_eq_true,not_true_eq_false,and_true,false_and,and_self,ite_true,ite_false,zero_add,zero_sub,norm_mul,norm_neg]
     exact (mul_le_mul (hF (T s)) (hcap s) (norm_nonneg _) zero_le_one).trans_eq (by norm_num)
   · simp [f,out,inp,ha,hb]
 have hs:=Vu.DefectActualMesoscopicCompression.stationary T f k hk
 have hh:=congrArg norm hs
 have hleft:(𝔼 s:S,f s*k s)=𝔼 s:S,if P s then F s*k s else 0:=by
   apply Finset.expect_congr rfl;intro s _;by_cases h:P s <;> simp [f,h]
 rw [norm_mul,hleft,show ‖(2:ℂ)‖=(2:ℝ) by norm_num] at hh
 rw [hh];apply (RCLike.norm_expect_le (K:=ℝ)).trans
 have H:=Finset.expect_le_expect (s:=Finset.univ) (fun s _=>hp s)
 simp only [Finset.expect_add_distrib,he] at H
 exact H.trans_eq (by dsimp only [out];ring)
#print axioms actual
end Vu.DefectActualCompactFluxStationarity
