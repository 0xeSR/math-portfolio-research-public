import R141PoissonFiniteExpectationVariance
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness R141Admissible R141L2 R141PoissonCovariance
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem markedCoupled_nested {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S×S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(L u M:K)(_hu:0≤u)(huL:u≤L)(hM:0≤M)
 (f:S×S→K)(hf:∀z,bounded M (f z)):
 markedCoupled sup p ins s L u f=
 markedSingle sup p (sharedAction ins) s u
   (fun z=>markedSingle sup p (leftAction ins) z (L-u)
     (fun z=>markedSingle sup p (rightAction ins) z (L-u) f)):=by
 let a:=L-u
 have ha:0≤a:=by grind
 let A:=markStep p (sharedAction ins)
 let B:=markStep p (leftAction ins)
 let C:=markStep p (rightAction ins)
 let F:=fun k=>iterStep C k f
 have hF:∀k z,bounded M (F k z):=fun k=>iterStep_bound p (rightAction ins) hp hp0 k f M hf
 let V:=fun z=>PoissonExpectation sup a (fun k=>F k z)
 have hV:∀z,bounded M (V z):=fun z=>poisson_expectation_bound sup a M ha hM _ (fun k=>hF k z)
 let W:=fun j=>iterStep B j V
 have hW:∀j z,bounded M (W j z):=fun j=>iterStep_bound p (leftAction ins) hp hp0 j V M hV
 have hEq:∀i j,PoissonExpectation sup a (fun k=>iterStep A i (iterStep B j (F k)) s)=iterStep A i (W j) s:=by
   intro i j
   have hB:∀k z,bounded M (iterStep B j (F k) z):=fun k=>iterStep_bound p (leftAction ins) hp hp0 j (F k) M (hF k)
   rw[←show iterStep A i (fun z=>PoissonExpectation sup a (fun k=>iterStep B j (F k) z)) s=
     PoissonExpectation sup a (fun k=>iterStep A i (iterStep B j (F k)) s) from
     congrFun (iterStep_poisson_comm sup p (sharedAction ins) hp hp0 a M ha hM _ hB i) s]
   rw[←iterStep_poisson_comm sup p (leftAction ins) hp hp0 a M ha hM F hF j]
 have hOut:∀i,PoissonExpectation sup a (fun j=>PoissonExpectation sup a (fun k=>iterStep A i (iterStep B j (F k)) s))=
     iterStep A i (fun z=>PoissonExpectation sup a (fun j=>W j z)) s:=by
   intro i
   rw[show (fun j=>PoissonExpectation sup a (fun k=>iterStep A i (iterStep B j (F k)) s))=(fun j=>iterStep A i (W j) s) from funext (hEq i)]
   exact (congrFun (iterStep_poisson_comm sup p (sharedAction ins) hp hp0 a M ha hM W hW i) s).symm
 unfold markedCoupled sharedTripleRange markedSingle
 change PoissonExpectation sup u (fun i=>PoissonExpectation sup a (fun j=>PoissonExpectation sup a (fun k=>iterStep A i (iterStep B j (F k)) s)))=
     PoissonExpectation sup u (fun i=>iterStep A i (fun z=>PoissonExpectation sup a (fun j=>W j z)) s)
 congr 1;funext i;exact hOut i
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem markedSingle_shift_comm {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(a:S→Fin m→S)(b:S→S)
 (hcomm:∀z i,b (a z i)=a (b z) i)(s:S)(L:K)(f:S→K):
 markedSingle sup p a (b s) L f=markedSingle sup p a s L (fun z=>f (b z)):=by
 have h:∀n z,iterStep (markStep p a) n f (b z)=iterStep (markStep p a) n (fun z=>f (b z)) z:=by
   intro n;induction n with
   |zero=>intro z;rfl
   |succ n ih=>
     intro z
     simp only[iterStep,markStep]
     congr 1;funext i
     rw[←hcomm z i,ih (a z i)]
 unfold markedSingle
 congr 1;funext n;exact h n s
theorem markedSingle_addOne_comm {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(a b:S→Fin m→S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hcomm:∀z i j,b (a z i) j=a (b z j) i)
 (s:S)(L M:K)(hL:0≤L)(hM:0≤M)(f:S→K)(hf:∀z,bounded M (f z))(j:Fin m):
 addOne b (fun z=>markedSingle sup p a z L f) j s=markedSingle sup p a s L (addOne b f j):=by
 unfold addOne
 change markedSingle sup p a (b s j) L f-markedSingle sup p a s L f=markedSingle sup p a s L (fun z=>f (b z j)-f z)
 rw[markedSingle_shift_comm sup p a (fun z=>b z j) (fun z i=>hcomm z i j)]
 let P:=markedExpectation sup p a s hp hp0 L hL
 have hv:P.valid f:=⟨M,hM,hf⟩
 have hb:P.valid (fun z=>f (b z j)):=⟨M,hM,fun z=>hf (b z j)⟩
 exact (E_sub P _ _ hb hv).symm
end R141PoissonMarked
#print axioms R141PoissonMarked.markedCoupled_nested
#print axioms R141PoissonMarked.markedSingle_addOne_comm
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness R141Admissible R141L2 R141PoissonCovariance
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
structure BoundedKernel (S:Type)(K:Type)[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K] where
 E:(S→K)→S→K
 const:∀c,E (fun _=>c)=(fun _=>c)
 add:∀f g,UniformlyBounded f→UniformlyBounded g→E (fun z=>f z+g z)=(fun z=>E f z+E g z)
 scale:∀c f,UniformlyBounded f→E (fun z=>c*f z)=(fun z=>c*E f z)
 mono:∀f g,UniformlyBounded f→UniformlyBounded g→(∀z,f z≤g z)→∀z,E f z≤E g z
 bound:∀M,0≤M→∀f,(∀z,bounded M (f z))→∀z,bounded M (E f z)
noncomputable def poissonKernel {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(a:S→Fin m→S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(L:K)(hL:0≤L):BoundedKernel S K where
 E:=fun f z=>markedSingle sup p a z L f
 const:=fun c=>funext (fun z=>markedSingle_const sup p a z hp L hL c)
 add:=fun f g hf hg=>funext (fun z=>markedSingle_add sup p a z hp hp0 L hL f g hf hg)
 scale:=fun c f hf=>funext (fun z=>markedSingle_scale sup p a z hp hp0 L hL c f hf)
 mono:=fun f g hf hg hfg z=>markedSingle_mono sup p a z hp hp0 L hL f g hf hg hfg
 bound:=fun M hM f hf z=>markedSingle_bound sup p a z hp hp0 L M hL hM f hf
theorem kernel_ub {S:Type}(P:BoundedKernel S K)(f:S→K)(hf:UniformlyBounded f):UniformlyBounded (P.E f):=by
 obtain ⟨M,hM,h⟩:=hf
 exact ⟨M,hM,P.bound M hM f h⟩
noncomputable def kernelExpectation {S:Type}(P:BoundedKernel S K)(s:S):Expectation S K where
 toDomain:=boundedDomain S
 E:=fun f=>P.E f s
 linear_add:=fun f g hf hg=>congrFun (P.add f g hf hg) s
 linear_scale:=fun c f hf=>congrFun (P.scale c f hf) s
 monotone:=fun f g hf hg hfg=>P.mono f g hf hg hfg s
 norm:=congrFun (P.const 1) s
def kernelVariance {S:Type}(P:BoundedKernel S K)(f:S→K)(z:S):K:=P.E (fun x=>f x*f x) z-(P.E f z)*(P.E f z)
theorem kernel_sq_jensen {S:Type}(P:BoundedKernel S K)(f:S→K)(hf:UniformlyBounded f)(z:S):
 P.E f z*P.E f z≤P.E (fun x=>f x*f x) z:=square_mean_lower (kernelExpectation P z) f hf
theorem kernel_sub {S:Type}(P:BoundedKernel S K)(f g:S→K)(hf:UniformlyBounded f)(hg:UniformlyBounded g):
 P.E (fun z=>f z-g z)=(fun z=>P.E f z-P.E g z):=funext (fun z=>E_sub (kernelExpectation P z) f g hf hg)
theorem kernel_variance_ub {S:Type}(P:BoundedKernel S K)(f:S→K)(hf:UniformlyBounded f):UniformlyBounded (kernelVariance P f):=by
 have h1:=kernel_ub P _ (ub_mul f f hf hf)
 have h2:=ub_mul (P.E f) (P.E f) (kernel_ub P f hf) (kernel_ub P f hf)
 obtain ⟨A,hA,h1⟩:=h1
 obtain ⟨B,hB,h2⟩:=h2
 exact ⟨A+B,by grind,fun z=>bound_sub _ _ _ _ (h1 z) (h2 z)⟩
noncomputable def composeKernel {S:Type}(P Q:BoundedKernel S K):BoundedKernel S K where
 E:=fun f=>P.E (Q.E f)
 const:=fun c=>by rw[Q.const,P.const]
 add:=fun f g hf hg=>by rw[Q.add f g hf hg,P.add _ _ (kernel_ub Q f hf) (kernel_ub Q g hg)]
 scale:=fun c f hf=>by rw[Q.scale c f hf,P.scale c _ (kernel_ub Q f hf)]
 mono:=fun f g hf hg hfg=>P.mono _ _ (kernel_ub Q f hf) (kernel_ub Q g hg) (Q.mono f g hf hg hfg)
 bound:=fun M hM f hf=>P.bound M hM _ (Q.bound M hM f hf)
theorem total_variance_kernel {S:Type}(P Q:BoundedKernel S K)(f:S→K)(hf:UniformlyBounded f)(z:S):
 kernelVariance (composeKernel P Q) f z=P.E (kernelVariance Q f) z+kernelVariance P (Q.E f) z:=by
 have hQ:=kernel_ub Q f hf
 have h1:=kernel_ub Q _ (ub_mul f f hf hf)
 have h2:=ub_mul (Q.E f) (Q.E f) hQ hQ
 have he:kernelVariance Q f=(fun z=>Q.E (fun x=>f x*f x) z-Q.E f z*Q.E f z):=rfl
 unfold kernelVariance
 change P.E (Q.E (fun x=>f x*f x)) z-P.E (Q.E f) z*P.E (Q.E f) z=
    P.E (kernelVariance Q f) z+(P.E (fun x=>Q.E f x*Q.E f x) z-P.E (Q.E f) z*P.E (Q.E f) z)
 rw[he,kernel_sub P _ _ h1 h2];grind
def kernelCommutes {S:Type}{m:Nat}(P:BoundedKernel S K)(a:S→Fin m→S):Prop:=
 ∀f,UniformlyBounded f→∀j z,addOne a (P.E f) j z=P.E (addOne a f j) z
theorem poisson_kernel_commutes {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(a b:S→Fin m→S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hcomm:∀z i j,b (a z i) j=a (b z j) i)(L:K)(hL:0≤L):
 kernelCommutes (poissonKernel sup p a hp hp0 L hL) b:=by
 intro f hf j z
 obtain ⟨M,hM,hf⟩:=hf
 exact markedSingle_addOne_comm sup p a b hp hp0 hcomm z L M hL hM f hf j
theorem addOne_ub {S:Type}{m:Nat}(a:S→Fin m→S)(f:S→K)(hf:UniformlyBounded f)(j:Fin m):
 UniformlyBounded (addOne a f j):=by
 obtain ⟨M,hM,hf⟩:=hf
 refine ⟨M+M,by grind,?_⟩
 intro z;exact bound_sub _ _ _ _ (hf (a z j)) (hf z)
theorem compose_kernel_commutes {S:Type}{m:Nat}(P Q:BoundedKernel S K)(a:S→Fin m→S)
 (hP:kernelCommutes P a)(hQ:kernelCommutes Q a):kernelCommutes (composeKernel P Q) a:=by
 intro f hf j z
 change addOne a (P.E (Q.E f)) j z=P.E (Q.E (addOne a f j)) z
 rw[hP _ (kernel_ub Q f hf)]
 have he:addOne a (Q.E f) j=Q.E (addOne a f j):=funext (hQ f hf j)
 rw[he]
end R141PoissonMarked
#print axioms R141PoissonMarked.total_variance_kernel
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness R141Admissible R141L2 R141PoissonCovariance
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem kernelEnergy_ub {S:Type}{m:Nat}(p:Fin m→K)(a:S→Fin m→S)(hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)
 (f:S→K)(hf:UniformlyBounded f):UniformlyBounded (markEnergy p a f):=by
 obtain ⟨M,hM,hf⟩:=hf
 exact ⟨(2*M)*(2*M),OrderedRing.mul_nonneg (by grind) (by grind),mark_energy_bound p a hp hp0 f M hM hf⟩
theorem kernel_energy_jensen {S:Type}{m:Nat}(Q:BoundedKernel S K)(p:Fin m→K)(a:S→Fin m→S)
 (hp0:∀i,0≤p i)(hQ:kernelCommutes Q a)(f:S→K)(hf:UniformlyBounded f)(z:S):
 markEnergy p a (Q.E f) z≤Q.E (markEnergy p a f) z:=by
 let P:=kernelExpectation Q z
 let D:=addOne a f
 have hD:∀i,P.valid (D i):=fun i=>addOne_ub a f hf i
 let F:=fun i s=>p i*(D i s*D i s)
 have hF:∀i,P.valid (F i):=fun i=>P.scale _ _ (P.mul _ _ (hD i) (hD i))
 have hSum:=expectation_finite_sum P F hF
 have he:(fun i=>P.E (F i))=(fun i=>p i*P.E (fun z=>D i z*D i z)):=funext (fun i=>P.linear_scale _ _ (P.mul _ _ (hD i) (hD i)))
 rw[he] at hSum
 change Q.E (markEnergy p a f) z=R141Polar.sumV (fun i=>p i*Q.E (fun z=>D i z*D i z) z) at hSum
 rw[hSum]
 unfold markEnergy
 apply R141Packing.sum_le
 intro i
 have hh:=kernel_sq_jensen Q (D i) (hD i) z
 have hEq:(Q.E f (a z i)-Q.E f z)=Q.E (D i) z:=hQ f hf i z
 rw[hEq]
 exact OrderedRing.mul_le_mul_of_nonneg_left hh (hp0 i)
def KernelPoincare {S:Type}{m:Nat}(P:BoundedKernel S K)(p:Fin m→K)(a:S→Fin m→S)(L:K):Prop:=
 ∀f,UniformlyBounded f→∀z,kernelVariance P f z≤L*P.E (markEnergy p a f) z
theorem poisson_kernel_poincare {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(a:S→Fin m→S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hcomm:∀z i j,a (a z i) j=a (a z j) i)(L:K)(hL:0≤L):
 KernelPoincare (poissonKernel sup p a hp hp0 L hL) p a L:=by
 intro f hf z
 obtain ⟨M,hM,hf⟩:=hf
 exact finite_marked_poisson_poincare sup p a z hp hp0 hcomm L M hL hM f hf
theorem stage_variance {S:Type}{m:Nat}(P Q:BoundedKernel S K)(p:Fin m→K)(a:S→Fin m→S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(L:K)(hL:0≤L)(hP:KernelPoincare P p a L)(hQ:kernelCommutes Q a)
 (f g:S→K)(hf:UniformlyBounded f)(hg:UniformlyBounded g)
 (hInner:∀z,kernelVariance Q f z≤Q.E g z)(z:S):
 kernelVariance (composeKernel P Q) f z≤(composeKernel P Q).E (fun z=>g z+L*markEnergy p a f z) z:=by
 rw[total_variance_kernel P Q f hf z]
 have h1:=P.mono (kernelVariance Q f) (Q.E g) (kernel_variance_ub Q f hf) (kernel_ub Q g hg) hInner z
 have h2:=hP (Q.E f) (kernel_ub Q f hf) z
 have hE:=kernelEnergy_ub p a hp hp0 f hf
 have h3:=P.mono (markEnergy p a (Q.E f)) (Q.E (markEnergy p a f))
   (kernelEnergy_ub p a hp hp0 _ (kernel_ub Q f hf)) (kernel_ub Q _ hE)
   (kernel_energy_jensen Q p a hp0 hQ f hf) z
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left h3 hL
 change P.E (kernelVariance Q f) z+kernelVariance P (Q.E f) z≤P.E (Q.E (fun z=>g z+L*markEnergy p a f z)) z
 rw[Q.add g _ hg (ub_scale L _ hE),Q.scale L _ hE]
 rw[P.add (Q.E g) _ (kernel_ub Q g hg) (ub_scale L _ (kernel_ub Q _ hE)),P.scale L _ (kernel_ub Q _ hE)]
 grind
theorem coupled_poincare_three {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S×S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L u M:K)(hu:0≤u)(huL:u≤L)(hM:0≤M)(f:S×S→K)(hf:∀z,bounded M (f z)):
 markedCoupled sup p ins s L u (fun z=>f z*f z)-markedCoupled sup p ins s L u f*markedCoupled sup p ins s L u f≤
 markedCoupled sup p ins s L u (fun z=>(L-u)*markEnergy p (rightAction ins) f z+
      (L-u)*markEnergy p (leftAction ins) f z+u*markEnergy p (sharedAction ins) f z):=by
 let a:=L-u
 have ha:0≤a:=by grind
 let A:=sharedAction ins
 let B:=leftAction ins
 let C:=rightAction ins
 let P:=poissonKernel sup p A hp hp0 u hu
 let Q:=poissonKernel sup p B hp hp0 a ha
 let R:=poissonKernel sup p C hp hp0 a ha
 have hAA:∀z i j,A (A z i) j=A (A z j) i:=by intro z i j;unfold A sharedAction;rw[hIns z.1 i j,hIns z.2 i j]
 have hBB:∀z i j,B (B z i) j=B (B z j) i:=by intro z i j;unfold B leftAction;rw[hIns z.1 i j]
 have hCC:∀z i j,C (C z i) j=C (C z j) i:=by intro z i j;unfold C rightAction;rw[hIns z.2 i j]
 have hCB:∀z i j,B (C z i) j=C (B z j) i:=by intro z i j;rfl
 have hCA:∀z i j,A (C z i) j=C (A z j) i:=by intro z i j;unfold A C sharedAction rightAction;rw[hIns z.2 i j]
 have hBA:∀z i j,A (B z i) j=B (A z j) i:=by intro z i j;unfold A B sharedAction leftAction;rw[hIns z.1 i j]
 have hP:KernelPoincare P p A u:=poisson_kernel_poincare sup p A hp hp0 hAA u hu
 have hQ:KernelPoincare Q p B a:=poisson_kernel_poincare sup p B hp hp0 hBB a ha
 have hR:KernelPoincare R p C a:=poisson_kernel_poincare sup p C hp hp0 hCC a ha
 have hRC:kernelCommutes R B:=poisson_kernel_commutes sup p C B hp hp0 hCB a ha
 have hRA:kernelCommutes R A:=poisson_kernel_commutes sup p C A hp hp0 hCA a ha
 have hQA:kernelCommutes Q A:=poisson_kernel_commutes sup p B A hp hp0 hBA a ha
 have hF:UniformlyBounded f:=⟨M,hM,hf⟩
 let G:=fun z=>a*markEnergy p C f z
 have hG:UniformlyBounded G:=ub_scale a _ (kernelEnergy_ub p C hp hp0 f hF)
 have hInner:∀z,kernelVariance R f z≤R.E G z:=by
   intro z
   have h:=hR f hF z
   unfold G
   rw[R.scale a _ (kernelEnergy_ub p C hp hp0 f hF)]
   exact h
 let H:=fun z=>G z+a*markEnergy p B f z
 have hH:UniformlyBounded H:=ub_add _ _ hG (ub_scale a _ (kernelEnergy_ub p B hp hp0 f hF))
 have hMid:∀z,kernelVariance (composeKernel Q R) f z≤(composeKernel Q R).E H z:=fun z=>stage_variance Q R p B hp hp0 a ha hQ hRC f G hF hG hInner z
 have h:=stage_variance P (composeKernel Q R) p A hp hp0 u hu hP (compose_kernel_commutes Q R A hQA hRA) f H hF hH hMid s
 let E:=fun z=>H z+u*markEnergy p A f z
 have hE:UniformlyBounded E:=ub_add _ _ hH (ub_scale u _ (kernelEnergy_ub p A hp hp0 f hF))
 obtain ⟨J,hJ,hEbound⟩:=hE
 have hMM:=OrderedRing.mul_nonneg hM hM
 have hSquare:=markedCoupled_nested sup p ins s hp hp0 L u (M*M) hu huL hMM (fun z=>f z*f z)
   (fun z=>bound_product _ _ _ _ hM hM (hf z) (hf z))
 have hFwd:=markedCoupled_nested sup p ins s hp hp0 L u M hu huL hM f hf
 have hEwd:=markedCoupled_nested sup p ins s hp hp0 L u J hu huL hJ E hEbound
 change (composeKernel P (composeKernel Q R)).E (fun z=>f z*f z) s-
   (composeKernel P (composeKernel Q R)).E f s*(composeKernel P (composeKernel Q R)).E f s≤
   (composeKernel P (composeKernel Q R)).E E s at h
 rw[hSquare,hFwd]
 change _≤markedCoupled sup p ins s L u E
 rw[hEwd]
 exact h
end R141PoissonMarked
#print axioms R141PoissonMarked.coupled_poincare_three
