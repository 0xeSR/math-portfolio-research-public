import KenyonMarginalStability
namespace KenyonSpokeExtension
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount KenyonPolynomialBridge
variable {K:Type} [Field K]
local instance:NatCast K:=Semiring.natCast
theorem shift_mulRoot (a:K)(p:PolyCoeff K):mulRoot a (shiftPoly p)=shiftPoly (mulRoot a p):=by
 funext i;cases i with
 |zero=>change 0-a*0=0;grind
 |succ i=>rfl
theorem rootPoly_append_zero (ls:List K):rootPoly (ls++[0])=shiftPoly (rootPoly ls):=by
 induction ls with
 |nil=>funext i;change shiftPoly onePoly i-0*onePoly i=shiftPoly onePoly i;grind
 |cons a ls ih=>change mulRoot a (rootPoly (ls++[0]))=shiftPoly (mulRoot a (rootPoly ls));rw[ih,shift_mulRoot]
theorem deriv_shift (p:PolyCoeff K)(d:Nat)(x:K)(h:degreeBound p d):
 derivEval (shiftPoly p) (d+1) x=evalPoly p d x+x*derivEval p d x:=by
 have he:mulRoot (0:K) p=shiftPoly p:=by funext i;unfold mulRoot;grind
 have hp:=deriv_eval_mulRoot (0:K) p d x h
 rw[he] at hp
 grind
theorem root_list_append_zero {l:Nat}(p:PolyCoeff K)(d:Nat)(hD:degreeBound p d)(r:V (K:=K) l)
 (hRoot:SourceRealRoots p d r)(h0:evalPoly p d 0≠0):
 SourceRealRoots (shiftPoly p) (d+1) (Fin.lastCases 0 r):=by
 rcases hRoot with ⟨hi,hr,hs⟩
 have hn:∀i,r i≠0:=by
   intro i h
   have hz:evalPoly p d (r i)=0:=(hr (r i)).mpr ⟨i,rfl⟩
   rw[h] at hz
   exact h0 hz
 refine ⟨?_,?_,?_⟩
 · intro i j h
   induction i using Fin.lastCases with
   |last=>
     induction j using Fin.lastCases with
     |last=>rfl
     |cast j=>simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at h;exact False.elim (hn j h.symm)
   |cast i=>
     induction j using Fin.lastCases with
     |last=>simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at h;exact False.elim (hn i h)
     |cast j=>simp only [Fin.lastCases_castSucc] at h;rw[hi _ _ h]
 · intro x;rw[eval_shift]
   constructor
   · intro hx
     by_cases hz:x=0
     · exact ⟨Fin.last l,by simpa only [Fin.lastCases_last] using hz⟩
     · have h:evalPoly p d x=0:=by grind
       obtain ⟨i,hx⟩:=(hr x).mp h
       exact ⟨i.castSucc,by simpa only [Fin.lastCases_castSucc] using hx⟩
   · rintro ⟨i,rfl⟩
     induction i using Fin.lastCases with
     |last=>simp only [Fin.lastCases_last];grind
     |cast i=>simp only [Fin.lastCases_castSucc,(hr (r i)).mpr ⟨i,rfl⟩];grind
 · intro i
   rw[deriv_shift _ _ _ hD]
   induction i using Fin.lastCases with
   |last=>simp only [Fin.lastCases_last];grind
   |cast i=>simp only [Fin.lastCases_castSucc,(hr (r i)).mpr ⟨i,rfl⟩];have h1:=hn i;have h2:=hs i;grind
open KenyonMarginalStability
theorem equal_delta (r:Nat→K)(i:Nat):delta r r i=0:=by unfold delta;grind
theorem PR_equal_append (r:Nat→K)(m:Nat):PR r r (m+1)=PR r r m++[0]:=by
 unfold PR
 rw[List.range_succ,List.map_append,List.map_cons,List.map_nil,equal_delta]
theorem QR_equal_append (r:Nat→K)(m:Nat)(hz:r m=0):QR r r (m+1)=QR r r m++[0]:=by
 unfold QR
 rw[List.range_succ,List.map_append,List.map_cons,List.map_nil,equal_delta,hz]
 have h:(0:K)+0=0:=by grind
 rw[h]
theorem equal_append_FPoly (r:Nat→K)(m:Nat)(hz:r m=0)(T:K):
 FPoly r r (m+1) T=shiftPoly (FPoly r r m T):=by
 have hp:PP r r (m+1)=shiftPoly (PP r r m):=by unfold PP;rw[PR_equal_append,rootPoly_append_zero]
 have hq:QQ r r (m+1)=shiftPoly (QQ r r m):=by unfold QQ;rw[QR_equal_append r m hz,rootPoly_append_zero]
 have hd:DD r r (m+1)=shiftPoly (DD r r m):=by
   funext i;unfold DD;rw[hp,hq];cases i with
   |zero=>change (0:K)-0=0;grind
   |succ i=>rfl
 have hn:NN r r (m+1)=shiftPoly (NN r r m):=by
   funext i;unfold NN;rw[hp,hd];cases i with
   |zero=>change (0:K)-0=0;grind
   |succ i=>rfl
 funext i;unfold FPoly;rw[hd,hn];cases i with
 |zero=>change T*0-0=0;grind
 |succ i=>rfl
theorem FPoly_degree_bound (R C:Nat→K)(m:Nat)(T:K)(hm:0<m)(hR:pre R m=1)(hC:pre C m=1):
 degreeBound (FPoly R C m T) (m-1):=by
 intro i hi;unfold FPoly
 rw[DD_degree_bound R C m hm i hi,NN_degree_bound R C m hm hR hC i hi];grind
theorem FPoly_eval (R C:Nat→K)(m:Nat)(T x:K)(hm:0<m)(hR:pre R m=1)(hC:pre C m=1):
 evalPoly (FPoly R C m T) (m-1) x=(T+x)*(Pval R C m x-Qval R C m x)-Pval R C m x:=by
 unfold FPoly
 rw[eval_sub,eval_scale,DD_eval _ _ _ hm,NN_eval _ _ _ hm hR hC];grind
theorem prefix_agree (f g:Nat→K)(m:Nat)(h:∀i,i<m→f i=g i):pre f m=pre g m:=by
 induction m with
 |zero=>rfl
 |succ m ih=>rw[prefix_succ,prefix_succ,ih (fun i hi=>h i (by omega)),h m (by omega)]
def spokePerturb (r:Nat→K)(m:Nat)(e:K):Nat→K:=fun i=>if i=m then e else (1-e)*r i
theorem spoke_normalized (r:Nat→K)(m:Nat)(h:pre r m=1)(e:K):pre (spokePerturb r m e) (m+1)=1:=by
 rw[prefix_succ,prefix_agree (spokePerturb r m e) (fun i=>(1-e)*r i) m,prefix_scale,h]
 · simp[spokePerturb];grind
 · intro i hi;unfold spokePerturb;rw[if_neg (by omega)]
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem spoke_convergence (r:Nat→K)(m:Nat)(hz:r m=0)(e:Nat→K)(he:Conv e 0):
 ∀i,Conv (fun k=>spokePerturb r m (e k) i) (r i):=by
 intro i;by_cases hi:i=m
 · subst i;simpa [spokePerturb,hz] using he
 · have h:=conv_mul _ _ _ _ (conv_sub _ _ _ _ (conv_const (1:K)) he) (conv_const (r i))
   have heq:((1:K)-0)*r i=r i:=by grind
   rw[heq] at h
   simpa only[spokePerturb,if_neg hi] using h
theorem one_step_spoke_real_count {l:Nat}(sup:SupExists (K:=K))(r:Nat→K)(d:Nat)(t:K)
 (hSum:pre r (d+1)=1)(hZero:r (d+1)=0)(hPos:∀i,i<d+1→0<r i)
 (ht:0<t)(ht1:t<1)(hT:∀i,i<d+1→t<1-r i)
 (hLead:FPoly r r (d+1) t d≠0)(roots:V (K:=K) l)(hRoots:SourceRealRoots (FPoly r r (d+1) t) d roots)
 (hAt0:evalPoly (FPoly r r (d+1) t) d 0≠0):
 ∃e:K,0<e∧e<1∧
  let R:=spokePerturb r (d+1) e
  pre R (d+2)=1∧(∀i,i<d+2→0<R i)∧(∀i,i<d+2→t<1-R i)∧
  exactDegree (FPoly R R (d+2) t) (d+1)∧
  ∃s:V (K:=K) (l+1),SourceRealRoots (FPoly R R (d+2) t) (d+1) s:=by
 classical
 have hB:degreeBound (FPoly r r (d+1) t) d:=by
   have h:=FPoly_degree_bound r r (d+1) t (by omega) hSum hSum
   simpa using h
 have hShift:=equal_append_FPoly r (d+1) hZero t
 have hLeadNew:FPoly r r (d+2) t (d+1)≠0:=by rw[hShift];exact hLead
 have hRootsNew:SourceRealRoots (FPoly r r (d+2) t) (d+1) (Fin.lastCases 0 roots):=by
   rw[hShift];exact root_list_append_zero _ _ hB roots hRoots hAt0
 obtain ⟨es,hes,he⟩:=positive_null_from_sup sup
 let a:Nat→Nat→K:=fun k=>spokePerturb r (d+1) (es k)
 have hC:∀i,Conv (fun k=>a k i) (r i):=spoke_convergence r (d+1) hZero es he
 obtain ⟨N,hN⟩:=exact_marginal_real_count_stable sup a a r r (fun _=>t) t (d+2) (d+1) hC hC (conv_const t) hLeadNew (Fin.lastCases 0 roots) hRootsNew
 obtain ⟨M,hM⟩:=he ((1-t)/2) (by grind)
 have hConv:=conv_FPoly a a r r (fun _=>t) t (d+2) hC hC (conv_const t) (d+1)
 let L:=FPoly r r (d+2) t (d+1)
 let η:K:=(if 0<L then L else -L)/2
 have hη:0<η:=by
   unfold η
   have h:L≠0:=hLeadNew
   split <;> grind
 obtain ⟨J,hJ⟩:=hConv η hη
 let k:=max N (max M J)
 have hkN:N≤k:=by unfold k;omega
 have hkM:M≤k:=by unfold k;omega
 have hkJ:J≤k:=by unfold k;omega
 have hepos:=hes k
 have heup:=hM k hkM
 unfold Bound at heup
 have heSmall:es k<1-t:=by grind
 have heOne:es k<1:=by grind
 have hLeadK:FPoly (a k) (a k) (d+2) t (d+1)≠0:=by
   have hb:=hJ k hkJ
   unfold Bound at hb
   change -η≤FPoly (a k) (a k) (d+2) t (d+1)-L∧FPoly (a k) (a k) (d+2) t (d+1)-L≤η at hb
   intro h
   rw[h] at hb
   unfold η at hb
   have hL:L≠0:=hLeadNew
   split at hb <;> grind
 have hNorm:=spoke_normalized r (d+1) hSum (es k)
 refine ⟨es k,hepos,heOne,hNorm,?_,?_,⟨?_,hLeadK⟩,hN k hkN⟩
 · intro i hi
   by_cases heq:i=d+1
   · subst i;simpa [spokePerturb] using hepos
   · have hp:=hPos i (by omega)
     unfold spokePerturb;rw[if_neg heq]
     exact OrderedRing.mul_pos (by grind) hp
 · intro i hi
   by_cases heq:i=d+1
   · subst i;simp [spokePerturb];grind
   · have hp:=hPos i (by omega)
     have hpT:=hT i (by omega)
     have hm:0≤es k*r i:=OrderedRing.mul_nonneg (Std.le_of_lt hepos) (Std.le_of_lt hp)
     unfold spokePerturb;rw[if_neg heq];grind
 · have hb:=FPoly_degree_bound (a k) (a k) (d+2) t (by omega) hNorm hNorm
   simpa using hb
end KenyonSpokeExtension
#print axioms KenyonSpokeExtension.root_list_append_zero
#print axioms KenyonSpokeExtension.equal_append_FPoly
#print axioms KenyonSpokeExtension.FPoly_eval
#print axioms KenyonSpokeExtension.FPoly_degree_bound
#print axioms KenyonSpokeExtension.one_step_spoke_real_count

