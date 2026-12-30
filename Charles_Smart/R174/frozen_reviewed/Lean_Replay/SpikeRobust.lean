import SpikeCluster
namespace SpikeRobust
open Lean.Grind SpikeDiscrete SpikeCluster
variable {K X:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
def BoundedPerturbation (f':X→K)(B:K):Prop:=∀x,-B≤f' x∧f' x≤B
def SpikeConditions (f f':X→K)(pins:List X)(B θ η:K):Prop:=
 BoundedPerturbation f' B∧(∀x,f x-θ≤f' x)∧∀p,p∈pins→f p+η≤f' p
-- The compactness input is the ordinary real compact near-max extraction lemma.
-- It neither asserts propagation nor a contradiction; those are proved above.
structure CompactExtraction (G:GameData K X)(P:PointLimit K X)(u:X→K)(B:K)(Allowed:(X→K)→(X→K)→Prop):Prop where
 extract:∀(f':Nat→X→K)(v:Nat→X→K),
   (∀n,Allowed (f' n) (v n))→(∀n,BoundedPerturbation (f' n) B)→(∀n,Nonempty (Solution G (f' n) (v n)))→
   ∀μ:K,0<μ→(∀n,∃x,μ<u x-v n x)→
   ∃i:Nat→Nat,∃M:Nat→K,∃m:K,(∀n,n≤i n)∧NearMaxSequence G P u (fun n=>v (i n)) M m
theorem robust_spike (G:GameData K X)(P:PointLimit K X)(u f:X→K)(U:Solution G f u)
 (C:ClusterGeometry G P u)(N:PeakNet G P u f)(B η μ:K)(hη:0<η)(hμ:0<μ)
 (θ:Nat→K)(hθ:∀n,0<θ n∧θ n<η)(hθLim:Lim θ 0)
 (Allowed:(X→K)→(X→K)→Prop)(hCompact:CompactExtraction G P u B Allowed):
 ∃t:K,0<t∧t<η∧∀f' v,SpikeConditions f f' N.pins B t η→Allowed f' v→Nonempty (Solution G f' v)→
   ∀x,u x-μ≤v x:=by
 classical
 by_cases h:∃t:K,0<t∧t<η∧∀f' v,SpikeConditions f f' N.pins B t η→Allowed f' v→Nonempty (Solution G f' v)→∀x,u x-μ≤v x
 · exact h
 · exfalso
   have hBad:∀n:Nat,∃f' v,SpikeConditions f f' N.pins B (θ n) η∧Allowed f' v∧Nonempty (Solution G f' v)∧∃x,μ<u x-v x:=by
     intro n
     by_cases hh:∃f' v,SpikeConditions f f' N.pins B (θ n) η∧Allowed f' v∧Nonempty (Solution G f' v)∧∃x,μ<u x-v x
     · exact hh
     · exfalso
       apply h
       refine ⟨θ n,(hθ n).1,(hθ n).2,?_⟩
       intro f' v hf hA hv x
       by_cases hb:u x-μ≤v x
       · exact hb
       · exact False.elim (hh ⟨f',v,hf,hA,hv,x,by grind⟩)
   let f':Nat→X→K:=fun n=>Classical.choose (hBad n)
   let v:Nat→X→K:=fun n=>Classical.choose (Classical.choose_spec (hBad n))
   have hh:∀n,SpikeConditions f (f' n) N.pins B (θ n) η∧Allowed (f' n) (v n)∧Nonempty (Solution G (f' n) (v n))∧∃x,μ<u x-v n x:=
      fun n=>Classical.choose_spec (Classical.choose_spec (hBad n))
   obtain ⟨i,M,m,hi,hSeq⟩:=hCompact.extract f' v (fun n=>(hh n).2.1) (fun n=>(hh n).1.1) (fun n=>(hh n).2.2.1) μ hμ (fun n=>(hh n).2.2.2)
   let V:∀n,Solution G (f' (i n)) (v (i n)):=fun n=>Classical.choice (hh (i n)).2.2.1
   exact spike_cluster_contradiction G P u f (fun n=>v (i n)) (fun n=>f' (i n)) U V C N M (fun n=>θ (i n)) m η hSeq
      (fun n=>by have:=(hθ (i n)).1;grind) (lim_subseq _ _ _ hi hθLim)
      (fun n x=>by have h0:=(hh (i n)).1.2.1 x;grind) hη (fun n p hp=>(hh (i n)).1.2.2 p hp)
end SpikeRobust
#print axioms SpikeRobust.robust_spike

