import R141Wasserstein
namespace R141PoissonCovariance
open Lean.Grind R141Admissible R141L2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def addDiff {X S:Type}(ins:S→X→S)(G:S→K)(x:X)(s:S):K:=G (ins s x)-G s
def covariance {Ω:Type}(P:Expectation Ω K)(f g:Ω→K):K:=cross P f g-P.E f*P.E g
def commonDifference {X S:Type}(ins:S→X→S)(G H:S→K)(x:X)(l r:S):K:=
 H (ins l x)*G (ins r x)-H l*G r
def leftDifference {X S:Type}(ins:S→X→S)(G H:S→K)(x:X)(l r:S):K:=
 H (ins l x)*G r-H l*G r
def rightDifference {X S:Type}(ins:S→X→S)(G H:S→K)(x:X)(l r:S):K:=
 H l*G (ins r x)-H l*G r
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem common_cancellation {X S:Type}(ins:S→X→S)(G H:S→K)(x:X)(l r:S):
 commonDifference ins G H x l r-leftDifference ins G H x l r-rightDifference ins G H x l r=
 addDiff ins H x l*addDiff ins G x r:=by unfold commonDifference leftDifference rightDifference addDiff;grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem covariance_variance {Ω:Type}(P:Expectation Ω K)(f:Ω→K)(hf:P.valid f):covariance P f f=sdSq P f:=by
 unfold covariance
 rw[center_second P f hf]
 rfl
-- Coupled Poisson interpolation indices may be (thinning parameter, extra point).
-- The derivative/interchange of Poisson series is the explicitly supplied
-- calculus interface, not an axiom in the Lean kernel.
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem covariance_mehler {I Ω X S:Type}
 (P:Expectation Ω K)(Q:Expectation I K)(R:I→Expectation Ω K)
 (mass:K)(f g:Ω→K)(ins:S→X→S)(G H:S→K)(x:I→X)(l r:I→Ω→S)
 (T:Ω→K)
 (hinterp:covariance P f g=mass*Q.E (fun i=>(R i).E (fun ω=>
     commonDifference ins G H (x i) (l i ω) (r i ω)-
     leftDifference ins G H (x i) (l i ω) (r i ω)-
     rightDifference ins G H (x i) (l i ω) (r i ω))))
 -- Conditional law of the shared/thinned configurations and Fubini.
 (hconditional:mass*Q.E (fun i=>(R i).E (fun ω=>
     addDiff ins H (x i) (l i ω)*addDiff ins G (x i) (r i ω)))=P.E T):
 covariance P f g=P.E T:=by
 rw[hinterp]
 have he:(fun i=>(R i).E (fun ω=>
     commonDifference ins G H (x i) (l i ω) (r i ω)-
     leftDifference ins G H (x i) (l i ω) (r i ω)-
     rightDifference ins G H (x i) (l i ω) (r i ω)))=
   (fun i=>(R i).E (fun ω=>addDiff ins H (x i) (l i ω)*addDiff ins G (x i) (r i ω))):=by
   funext i;congr 1;funext ω;exact common_cancellation ins G H _ _ _
 rw[he];exact hconditional
theorem square_product_upper {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)(hf:P.valid f)(hg:P.valid g)
 (B:K)(h1:second P f=B)(h2:second P g=B):cross P f g≤B:=by
 have hd:=domain_sub P.toDomain f g hf hg
 have hh:=second_nonnegative P _ hd
 have he:(fun ω=>(1:K)*f ω+(-1)*g ω)=(fun ω=>f ω-g ω):=by funext ω;grind
 have ht:=second_lin P f g hf hg 1 (-1)
 rw[he,h1,h2] at ht
 grind
theorem square_mean_lower {Ω:Type}(P:Expectation Ω K)(f:Ω→K)(hf:P.valid f):
 (P.E f)*(P.E f)≤second P f:=by
 have hh:=second_nonnegative P _ (center_valid P f hf)
 change 0≤sdSq P f at hh
 rw[center_second P f hf] at hh
 grind
theorem kernel_variance_bounds {I Ω Θ:Type}
 (P:Expectation Ω K)(Q:Expectation I K)(R:I→Expectation Ω K)(C:I→Expectation Θ K)
 (mass:K)(hmass:0≤mass)(G:Ω→K)(hG:P.valid G)(A B:I→Ω→K)(M:I→Θ→K)
 (b a:I→K)
 (hA:∀i,(R i).valid (A i))(hB:∀i,(R i).valid (B i))(hM:∀i,(C i).valid (M i))
 (hMargA:∀i,second (R i) (A i)=b i)(hMargB:∀i,second (R i) (B i)=b i)
 -- Conditional independence of two draws given the common configuration.
 (hCond:∀i,cross (R i) (A i) (B i)=second (C i) (M i))
 (hMean:∀i,(C i).E (M i)=a i)
 (hCrossValid:Q.valid (fun i=>cross (R i) (A i) (B i)))
 (ha:Q.valid a)(hb:Q.valid b)
 (hCov:covariance P G G=mass*Q.E (fun i=>cross (R i) (A i) (B i))):
 mass*Q.E (fun i=>a i*a i)≤sdSq P G∧sdSq P G≤mass*Q.E b:=by
 have h1:∀i,a i*a i≤cross (R i) (A i) (B i):=by
   intro i
   have hh:=square_mean_lower (C i) (M i) (hM i)
   rw[hMean i,←hCond i] at hh;exact hh
 have h2:∀i,cross (R i) (A i) (B i)≤b i:=fun i=>square_product_upper _ _ _ (hA i) (hB i) _ (hMargA i) (hMargB i)
 have hlow:=Q.monotone _ _ (Q.mul _ _ ha ha) hCrossValid h1
 have hhigh:=Q.monotone _ _ hCrossValid hb h2
 have hh1:=OrderedRing.mul_le_mul_of_nonneg_left hlow hmass
 have hh2:=OrderedRing.mul_le_mul_of_nonneg_left hhigh hmass
 rw[covariance_variance P G hG] at hCov
 grind
end R141PoissonCovariance
#print axioms R141PoissonCovariance.common_cancellation
#print axioms R141PoissonCovariance.covariance_variance
#print axioms R141PoissonCovariance.covariance_mehler
#print axioms R141PoissonCovariance.square_product_upper
#print axioms R141PoissonCovariance.square_mean_lower
#print axioms R141PoissonCovariance.kernel_variance_bounds
