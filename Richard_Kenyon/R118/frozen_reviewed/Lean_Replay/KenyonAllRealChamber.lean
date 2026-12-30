import KenyonSpokeExtension
namespace KenyonAllRealChamber
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem no_zero_equal (r:Nat→K)(d:Nat)(t:K)(hSum:pre r (d+1)=1)(hPos:∀i,i<d+1→0<r i)(ht:0<t):
 evalPoly (FPoly r r (d+1) t) d 0≠0:=by
 have h:=FPoly_eval r r (d+1) t 0 (by omega) hSum hSum
 have hidx:d+1-1=d:=by omega
 rw[hidx] at h
 have hP:Pval r r (d+1) 0=0:=by
   unfold Pval productPrefix
   rw[equal_delta];grind
 have hQ:Qval r r (d+1) 0≠0:=by
   unfold Qval
   apply product_prefix_nonzero
   intro i hi;rw[equal_delta];have hp:=hPos i hi;grind
 rw[hP] at h
 grind
def baseSpoke :Nat→K:=fun i=>if i<2 then 1/2 else 0
theorem base_sum:pre (baseSpoke (K:=K)) 2=1:=by
 change (0+(1/2:K))+(1/2:K)=1
 grind
theorem base_evaluation (x:K):evalPoly (FPoly baseSpoke baseSpoke 2 (1/8:K)) 1 x= -(x/8)-1/32:=by
 have hs:=base_sum (K:=K)
 have h:=FPoly_eval baseSpoke baseSpoke 2 (1/8:K) x (by omega) hs hs
 change evalPoly (FPoly baseSpoke baseSpoke 2 (1/8:K)) 1 x=_ at h
 rw[h]
 have hp:Pval baseSpoke baseSpoke 2 x=x*x:=by
   unfold Pval
   change (1*(x-delta baseSpoke baseSpoke 1))*(x-delta baseSpoke baseSpoke 2)=x*x
   rw[equal_delta,equal_delta];grind
 have hq:Qval baseSpoke baseSpoke 2 x=(x-1/2)*(x-1/2):=by
   unfold Qval
   change (1*(x-delta baseSpoke baseSpoke 0-1/2))*(x-delta baseSpoke baseSpoke 1-1/2)=(x-1/2)*(x-1/2)
   rw[equal_delta,equal_delta];grind
 rw[hp,hq]
 grind
theorem base_leading :FPoly baseSpoke baseSpoke 2 (1/8:K) 1= -(1/8):=by
 have h0:=base_evaluation (0:K)
 have h1:=base_evaluation (1:K)
 unfold evalPoly at h0 h1
 rw[prefix_succ,prefix_succ,Semiring.pow_zero,Semiring.pow_one] at h0 h1
 change (0+FPoly baseSpoke baseSpoke 2 (1/8:K) 0*1)+FPoly baseSpoke baseSpoke 2 (1/8:K) 1*0=_ at h0
 change (0+FPoly baseSpoke baseSpoke 2 (1/8:K) 0*1)+FPoly baseSpoke baseSpoke 2 (1/8:K) 1*1=_ at h1
 grind
theorem base_exact_roots:SourceRealRoots (FPoly baseSpoke baseSpoke 2 (1/8:K)) 1 (fun _:Fin 1=> -(1/4:K)):=by
 refine ⟨?_,?_,?_⟩
 · intro i j _;omega
 · intro x;rw[base_evaluation]
   constructor
   · intro hx;exact ⟨0,by grind⟩
   · rintro ⟨i,rfl⟩;grind
 · intro i;unfold derivEval
   change 0+(((0:Nat):K)+1)*FPoly baseSpoke baseSpoke 2 (1/8:K) 1*(-(1/4:K))^0≠0
   rw[Semiring.natCast_zero,Semiring.pow_zero,base_leading];grind
def AllRealSpokes (d:Nat):Prop:=
 ∃r:Nat→K,pre r (d+1)=1∧(∀i,d+1≤i→r i=0)∧(∀i,i<d+1→0<r i)∧(∀i,i<d+1→(1/8:K)<1-r i)∧
  exactDegree (FPoly r r (d+1) (1/8:K)) d∧∃s:V (K:=K) d,SourceRealRoots (FPoly r r (d+1) (1/8:K)) d s
theorem all_real_base:AllRealSpokes (K:=K) 1:=by
 refine ⟨baseSpoke,base_sum,?_,?_,?_,⟨?_,?_⟩,⟨fun _=> -(1/4),base_exact_roots⟩⟩
 · intro i hi;unfold baseSpoke;rw[if_neg (by omega)]
 · intro i hi;unfold baseSpoke;rw[if_pos (by omega)];grind
 · intro i hi;unfold baseSpoke;rw[if_pos (by omega)];grind
 · exact FPoly_degree_bound _ _ 2 _ (by omega) base_sum base_sum
 · rw[base_leading];grind
theorem all_real_step (sup:SupExists (K:=K))(d:Nat)(h:AllRealSpokes (K:=K) d):AllRealSpokes (K:=K) (d+1):=by
 obtain ⟨r,hSum,hTail,hPos,hT,hD,s,hs⟩:=h
 obtain ⟨e,he,he1,hN,hP,hTN,hDN,w,hw⟩:=one_step_spoke_real_count sup r d (1/8) hSum (hTail _ (by omega)) hPos (by grind) (by grind) hT hD.2 s hs (no_zero_equal r d _ hSum hPos (by grind))
 refine ⟨spokePerturb r (d+1) e,hN,?_,hP,hTN,hDN,w,hw⟩
 intro i hi;unfold spokePerturb;rw[if_neg (by omega),hTail i (by omega)];grind
theorem all_real_chamber_exist (sup:SupExists (K:=K))(d:Nat)(hd:1≤d):AllRealSpokes (K:=K) d:=by
 obtain ⟨k,rfl⟩:∃k,d=k+1:=⟨d-1,by omega⟩
 induction k with
 |zero=>exact all_real_base
 |succ k ih=>exact all_real_step sup _ (ih (by omega))
end KenyonAllRealChamber
#print axioms KenyonAllRealChamber.all_real_chamber_exist

