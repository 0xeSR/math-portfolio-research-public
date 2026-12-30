import SpikeDiagonal
namespace SpikePrincipal
open Lean.Grind SpikeDiscrete SpikeCluster SpikeRobust SpikeDiagonal
variable {K X T:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
noncomputable local instance (p:Prop):Decidable p:=Classical.propDecidable p
structure Base (K X T:Type)[Field K][LE K][LT K] where
 o:X
 positive:X
 negative:X
 member:(X→K)→Prop
 inner:X→Prop
 F:T→X→K
 bound:T→K
 c:K
 cpos:0<c
 sourceMember:∀t,member (F t)
 sourceBound:∀t x,-bound t≤F t x∧F t x≤bound t
 sourceSupport:∀t x,¬inner x→F t x=0
 sourceSign:∀t,c≤F t positive∧F t negative≤-c
 low:(X→K)→X→K
 high:(X→K)→X→K
 dl:K→(X→K)→X→K
 du:K→(X→K)→X→K
 perturb:∀t (pins:List X) (η θ:K),0<η→η<1→0<θ→θ<η→(∀p,p∈pins→0<F t p)→
 ∃t', (∀x,F t x-θ≤F t' x∧F t' x≤F t x+2*η)∧∀p,p∈pins→F t' p=F t p+η
structure DiscreteWitness (D:Base K X T)(t:T)(eps:K) where
 G:GameData K X
 same:G.eps=eps
 P:PointLimit K X
 U:Solution G (D.F t) (D.du eps (D.F t))
 geometry:ClusterGeometry G P (D.du eps (D.F t))
 net:PeakNet G P (D.du eps (D.F t)) (D.F t)
 Allowed:(X→K)→(X→K)→Prop
 compact:CompactExtraction G P (D.du eps (D.F t)) (D.bound t+1) Allowed
 lower:∀f,D.member f→Allowed f (D.dl eps f)∧Nonempty (Solution G f (D.dl eps f))
theorem spike_from_witness (D:Base K X T)(t:T)(eps η μ:K)(_he:0<eps)(hη:0<η)(hμ:0<μ)
 (W:Nonempty (DiscreteWitness D t eps))
 (hSeq:∀η:K,0<η→∃θ:Nat→K,(∀n,0<θ n∧θ n<η)∧Lim θ 0):
 ∃pins:List X,∃θ:K,0<θ∧θ<η∧(∀p,p∈pins→0<D.F t p)∧
 (∀f,D.member f→SpikeConditions (D.F t) f pins (D.bound t+1) θ η→D.du eps (D.F t) D.o-μ≤D.dl eps f D.o):=by
 obtain ⟨W⟩:=W
 obtain ⟨θ,hθ,hLim⟩:=hSeq η hη
 obtain ⟨q,hq,hq2,hRob⟩:=robust_spike W.G W.P (D.du eps (D.F t)) (D.F t) W.U W.geometry W.net
    (D.bound t+1) η μ hη hμ θ hθ hLim W.Allowed W.compact
 refine ⟨W.net.pins,q,hq,hq2,fun p hp=>(W.net.peaks p hp).2.1,?_⟩
 intro f hf hC
 obtain ⟨hA,hS⟩:=W.lower f hf
 exact hRob f (D.dl eps f) hC hA hS D.o
def jVal (b:Bool):K:=if b then 2 else 1
structure Gluing (D:Base K X T) where
 dom:X→Prop
 near:X→Prop
 far:X→Prop
 cover:∀x,dom x→near x∨far x
 nearInside:∀x,near x→dom x
 farInside:∀x,far x→dom x
 origin:near D.o
 LocalSol:(X→Prop)→(X→K)→(X→K)→Prop
 shift:∀S f u,LocalSol S f u→∀c:K,LocalSol S f (fun x=>u x-c)
 congr:∀S f g u v,LocalSol S f u→(∀x,S x→f x=g x∧u x=v x)→LocalSol S g v
 union:∀f u,LocalSol near f u→LocalSol far f u→LocalSol dom f u
 profile:T→X→K
 outer:Bool→X→K
 profileSol:∀t,LocalSol near (D.F t) (profile t)
 outerSol:∀b,LocalSol far (fun _=>0) (outer b)
 overlap:∀t b x,near x→far x→profile t x=outer b x
 farZero:∀t x,far x→D.F t x=0
 boundary:∀b x,¬dom x→outer b x=jVal (K:=K) b
def GlobalSol (D:Base K X T)(G:Gluing D)(f u:X→K):Prop:=
 G.LocalSol G.dom f u∧∀x,¬G.dom x→u x=0
noncomputable def glued (D:Base K X T)(G:Gluing D)(t:T)(b:Bool)(x:X):K:=
 if G.near x then G.profile t x-jVal b else G.outer b x-jVal b
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem glued_solution (D:Base K X T)(G:Gluing D)(t:T)(b:Bool):GlobalSol D G (D.F t) (glued D G t b):=by
 constructor
 · apply G.union
   · apply G.congr _ _ _ _ _ (G.shift _ _ _ (G.profileSol t) (jVal b))
     intro x hx
     refine ⟨rfl,?_⟩
     unfold glued
     rw[if_pos hx]
   · apply G.congr _ _ _ _ _ (G.shift _ _ _ (G.outerSol b) (jVal b))
     intro x hx
     refine ⟨(G.farZero t x hx).symm,?_⟩
     unfold glued
     by_cases h:G.near x
     · rw[if_pos h,G.overlap t b x h hx]
     · rw[if_neg h]
 · intro x hx
   unfold glued
   rw[if_neg (fun h=>hx (G.nearInside x h)),G.boundary b x hx]
   grind
theorem glued_gap (D:Base K X T)(G:Gluing D)(t:T)
 (hExt:∀f u,D.member f→GlobalSol D G f u→∀x,D.low f x≤u x∧u x≤D.high f x):
 D.low (D.F t) D.o+1≤D.high (D.F t) D.o:=by
 have h1:=(hExt (D.F t) (glued D G t true) (D.sourceMember t) (glued_solution D G t true) D.o).1
 have h2:=(hExt (D.F t) (glued D G t false) (D.sourceMember t) (glued_solution D G t false) D.o).2
 unfold glued at h1 h2
 rw[if_pos G.origin] at h1 h2
 simp[jVal] at h1 h2
 grind
structure AnalyticData (D:Base K X T)(G:Gluing D):Prop where
 complete:∀f:Nat→X→K,UniformCauchy f→∃g,UniformLimit f g
 closed:∀f:Nat→X→K,∀g,(∀n,D.member (f n))→UniformLimit f g→D.member g
 lowSol:∀f,D.member f→GlobalSol D G f (D.low f)
 highSol:∀f,D.member f→GlobalSol D G f (D.high f)
 extremal:∀f u,D.member f→GlobalSol D G f u→∀x,D.low f x≤u x∧u x≤D.high f x
 compact:∀f u:Nat→X→K,∀g,(∀n,D.member (f n))→(∀n,GlobalSol D G (f n) (u n))→UniformLimit f g→
   ∃i:Nat→Nat,∃v:X→K,(∀n,n≤i n)∧UniformLimit (fun n=>u (i n)) v∧GlobalSol D G g v
noncomputable def makeSetup (D:Base K X T)(G:Gluing D)(A:AnalyticData D G)
 (W:∀t eps,0<eps→Nonempty (DiscreteWitness D t eps))
 (hSeq:∀η:K,0<η→∃θ:Nat→K,(∀n,0<θ n∧θ n<η)∧Lim θ 0):Setup K X T where
 o:=D.o
 positive:=D.positive
 negative:=D.negative
 member:=D.member
 inner:=D.inner
 F:=D.F
 bound:=D.bound
 c:=D.c
 cpos:=D.cpos
 sourceMember:=D.sourceMember
 sourceBound:=D.sourceBound
 sourceSupport:=D.sourceSupport
 sourceSign:=D.sourceSign
 low:=D.low
 high:=D.high
 dl:=D.dl
 du:=D.du
 gap:=fun t=>glued_gap D G t A.extremal
 spike:=fun t eps η μ he hη hμ=>spike_from_witness D t eps η μ he hη hμ (W t eps he) hSeq
 perturb:=D.perturb
theorem complete_counterexample (D:Base K X T)(G:Gluing D)(A:AnalyticData D G)
 (W:∀t eps,0<eps→Nonempty (DiscreteWitness D t eps))
 (hSeq:∀η:K,0<η→∃θ:Nat→K,(∀n,0<θ n∧θ n<η)∧Lim θ 0)
 (t0:T)(μ:Nat→K)(hμ:∀n,0<μ n)(hμLim:Lim μ 0):
 ∃f,D.member f∧(∀x,¬D.inner x→f x=0)∧0<f D.positive∧f D.negative<0∧
 D.low f D.o+1≤D.high f D.o∧
 ¬(ConvZero (fun eps=>D.dl eps f D.o) (D.low f D.o)∧ConvZero (fun eps=>D.du eps f D.o) (D.high f D.o)):=by
 let S:=makeSetup D G A W hSeq
 let C:ContinuumData S:=⟨GlobalSol D G,A.complete,A.closed,A.lowSol,A.highSol,A.extremal,A.compact⟩
 exact full_diagonal_counterexample S C t0 μ hμ hμLim
end SpikePrincipal
#print axioms SpikePrincipal.spike_from_witness
#print axioms SpikePrincipal.glued_solution
#print axioms SpikePrincipal.glued_gap
#print axioms SpikePrincipal.complete_counterexample

