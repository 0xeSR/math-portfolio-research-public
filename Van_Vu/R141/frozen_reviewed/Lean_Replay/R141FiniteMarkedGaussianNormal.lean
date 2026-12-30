
import R141GaussianSteinSolution
import R141FiniteMarkedGaussianTail
namespace R141GaussianSteinSolution
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonAnalytic R141PoissonMarked R141Determinant R141Admissible R141Stein R141PoissonCovariance R141ScalarStein R141GaussianIntegral
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem finite_marked_gaussian_normal_test {S:Type}{m:Nat}(sup:SupExists (K:=K))(P:TailIntegral K)
 (h:K→K)(hLip:∀x y,Bound (mag (y-x)) (h y-h x))
 (hk:∀w,0≤w→P.valid (kernel sup w))
 (htk:∀w,0≤w→P.valid (fun t=>t*kernel sup w t))
 (hl:∀w,0<w→P.valid (fun t=>t*linearKernel sup w t))
 (httk:P.valid (fun t=>t*t*rho sup t))
 (hhp:P.valid (fun t=>h t*rho sup t))(hhm:P.valid (fun t=>h (-t)*rho sup t))
 (Q:TailPieces P (fun t=>(h t-normalMean sup P h)*rho sup t))
 (hv:∀x,P.valid (fun t=>(h (oriented x t)-normalMean sup P h)*kernel sup (mag x) t))
 (p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L S0:K)(hL:0≤L)(hS:0≤S0)
 (G:S→K)(hG:UniformlyBounded G)
 (hMean:markedSingle sup p ins s L G=0)(hSecond:markedSingle sup p ins s L (fun z=>G z*G z)=1)
 (A Pow:Fin m→K)(B:Fin m→Fin m→K)(hA:∀i,0≤A i)(hB:∀i j,0≤B i j)
 (hAf:∀i,fourth (markedExpectation sup p ins s hp hp0 L hL) (addOne ins G i)≤(A i*A i)*(A i*A i))
 (hBf:∀i j,fourth (markedExpectation sup p ins s hp hp0 L hL) (secondAdd ins G i j)≤(B i j*B i j)*(B i j*B i j))
 (hPow:∀i,(A i≤1→A i*A i*A i≤Pow i)∧(1≤A i→A i*A i≤Pow i))
 (hBudget:2*L*R141Polar.sumV (fun j=>p j*(secondOrderBudget p A B j*secondOrderBudget p A B j))≤S0*S0):
 Bound (L*10*(S0+R141Polar.sumV (fun i=>p i*Pow i)))
   (markedSingle sup p ins s L (fun z=>h (G z))-normalMean sup P h):=by
 let H:=fun x=>h x-normalMean sup P h
 obtain ⟨hC,hM,hD⟩:=normal_stein_solution sup P h hk htk hl httk hhp hhm hLip Q hv
 exact finite_marked_gaussian_tail_test sup p ins s hp hp0 hIns L S0 hL hS G h
   (steinG sup P H) (steinJ sup P H) (tailA sup P) (tailB sup P) (tailC sup P H) (normalMean sup P h)
   hG hM hC hLip hD hMean hSecond A Pow B hA hB hAf hBf hPow hBudget
end R141GaussianSteinSolution
#print axioms R141GaussianSteinSolution.finite_marked_gaussian_normal_test

