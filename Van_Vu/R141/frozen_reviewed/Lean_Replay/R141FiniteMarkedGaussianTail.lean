import R141ScalarStein

namespace R141ScalarStein
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonAnalytic R141PoissonMarked R141Determinant R141Admissible R141Stein R141PoissonCovariance
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

-- Finite-mark Poisson second-order normal inequality with scalar Taylor
-- conditions now derived, not assumed. Named normal integration still explicit.
theorem finite_marked_gaussian_tail_test {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L S0:K)(hL:0≤L)(hS:0≤S0)
 (G:S→K)(test g J a b c:K→K)(target:K)(hG:UniformlyBounded G)
 (hCapture:GaussianTailMoments (fun x=>test x-target) g J a b c)
 (hCentered:∀x,Bound (mag x+1) (test x-target))
 (hLip:∀x y,Bound (mag (y-x)) (test y-test x))(hDer:LocalSlope g J)
 (hMean:markedSingle sup p ins s L G=0)(hSecond:markedSingle sup p ins s L (fun z=>G z*G z)=1)
 (A Pow:Fin m→K)(B:Fin m→Fin m→K)(hA:∀i,0≤A i)(hB:∀i j,0≤B i j)
 (hAf:∀i,fourth (markedExpectation sup p ins s hp hp0 L hL) (addOne ins G i)≤(A i*A i)*(A i*A i))
 (hBf:∀i j,fourth (markedExpectation sup p ins s hp hp0 L hL) (secondAdd ins G i j)≤(B i j*B i j)*(B i j*B i j))
 (hPow:∀i,(A i≤1→A i*A i*A i≤Pow i)∧(1≤A i→A i*A i≤Pow i))
 (hBudget:2*L*R141Polar.sumV (fun j=>p j*(secondOrderBudget p A B j*secondOrderBudget p A B j))≤S0*S0):
 Bound (L*10*(S0+R141Polar.sumV (fun i=>p i*Pow i)))
   (markedSingle sup p ins s L (fun z=>test (G z))-target):=by
 have hLip':∀x y,Bound (mag (y-x)) ((test y-target)-(test x-target)):=by
   intro x y
   have h:=hLip x y
   unfold Bound at *;grind
 obtain ⟨hg,hJ,hR⟩:=scalar_stein_squared_remainders sup (fun x=>test x-target) g J a b c hCapture hCentered hLip' hDer
 have hGb:UniformlyBounded (fun z=>g (G z)):=⟨10,by grind,fun z=>hg (G z)⟩
 have hJb:∀z,bounded 10 (J (G z)):=fun z=>hJ (G z)
 obtain ⟨M,hM,hMG⟩:=hG
 have hTest:UniformlyBounded (fun z=>test (G z)):=by
   refine ⟨M+1+mag target,by have h:=mag_nonneg target;grind,?_⟩
   intro z
   have hz:=hCentered (G z)
   have hT:=mag_bound target
   have hB:=mag_le (G z) M (hMG z)
   unfold bounded Bound at *;grind
 have hStein:∀z,test (G z)-target=J (G z)-g (G z)*G z:=by
   intro z
   have h: J (G z)=test (G z)-target+G z*g (G z):=(hCapture (G z)).2.2.2.2.2.2.2
   grind
 have hR2:∀i z,(addOne ins (fun z=>g (G z)) i z-J (G z)*addOne ins G i z)*
    (addOne ins (fun z=>g (G z)) i z-J (G z)*addOne ins G i z)≤
    (10*10)*(addOne ins G i z*addOne ins G i z):=by
   intro i z
   exact (hR (G z) (G (ins z i))).1
 have hR4:∀i z,(addOne ins (fun z=>g (G z)) i z-J (G z)*addOne ins G i z)*
    (addOne ins (fun z=>g (G z)) i z-J (G z)*addOne ins G i z)≤
    (10*10)*((addOne ins G i z*addOne ins G i z)*(addOne ins G i z*addOne ins G i z)):=by
   intro i z
   exact (hR (G z) (G (ins z i))).2
 exact finite_marked_normal_test sup p ins s hp hp0 hIns L 10 S0 hL (by grind) hS
   G (fun z=>g (G z)) (fun z=>J (G z)) (fun z=>test (G z)) target ⟨M,hM,hMG⟩ hGb hJb hTest hStein
   hMean hSecond A Pow B hA hB hAf hBf hPow hR2 hR4 hBudget
end R141ScalarStein
#print axioms R141ScalarStein.finite_marked_gaussian_tail_test

