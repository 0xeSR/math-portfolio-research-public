import PeelingFacetLabels
namespace PeelingHullSupport
open Lean.Grind PeelingProfiles PeelingTaylor PeelingInterlace PeelingFacetLabels
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K X D Label:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
structure FiniteSupport (K D A:Type)[LE K] where
 L:List A
 value:D→A→K
 support:D→K
 upper:∀v j,j∈L→value v j≤support v
 attained:∀v,∃j∈L,value v j=support v
theorem support_close (S T:FiniteSupport K D Label)(hL:S.L=T.L)(e:K)
 (hV:∀v j,j∈S.L→AbsLE (S.value v j-T.value v j) e):
 ∀v,AbsLE (S.support v-T.support v) e:=by
 intro v
 obtain ⟨j,hj,hs⟩:=S.attained v
 obtain ⟨k,hk,ht⟩:=T.attained v
 have hj':j∈T.L:=hL ▸ hj
 have hk':k∈S.L:=hL.symm ▸ hk
 have hS:=S.upper v k hk'
 have hT:=T.upper v j hj'
 have h1:=hV v j hj
 have h2:=hV v k hk'
 unfold AbsLE at *
 grind
structure SupportDepth (K X D:Type)[LE K][LT K] where
 depth:LayerDepth X
 N:Nat
 project:D→X→K
 σ:Nat→D→K
 layer:∀i x,depth.layer i x↔i<N∧∀v,project v x<σ i v
theorem support_interlace (A B:SupportDepth K X D)(hN:A.N=B.N)(hProj:A.project=B.project)(γ e:K)
 (hγ:0<γ)(_he:0≤e)(hE:2*e<γ)
 (hGap:∀i,i+1<A.N→∀v,A.σ (i+1) v+γ≤A.σ i v)
 (hClose:∀i,i<A.N→∀v,AbsLE (A.σ i v-B.σ i v) e):
 ∀x,A.depth.depth x≤B.depth.depth x+1∧B.depth.depth x≤A.depth.depth x+1:=by
 have hAB:∀i x,A.depth.layer (i+1) x→B.depth.layer i x:=by
   intro i x hx
   have h:= (A.layer _ _).mp hx
   apply (B.layer _ _).mpr
   refine ⟨by omega,?_⟩
   intro v
   have hV:=h.2 v
   have hG:=hGap i h.1 v
   have hC:=hClose i (by omega) v
   unfold AbsLE at hC
   rw[←hProj]
   grind
 have hBA:∀i x,B.depth.layer (i+1) x→A.depth.layer i x:=by
   intro i x hx
   have h:=(B.layer _ _).mp hx
   have hI:i+1<A.N:=by omega
   apply (A.layer _ _).mpr
   refine ⟨by omega,?_⟩
   intro v
   have hV:=h.2 v
   have hG:=hGap i hI v
   have hC:=hClose (i+1) hI v
   unfold AbsLE at hC
   rw[hProj]
   grind
 intro x
 exact interlaced_depth A.depth B.depth hAB hBA x
theorem layer_support_from_labels (A B:SupportDepth K X D)(hN:A.N=B.N)(hProj:A.project=B.project)
 (S T:Nat→FiniteSupport K D Label) (γ e:K)(hγ:0<γ)(he:0≤e)(hE:2*e<γ)
 (hGap:∀i,i+1<A.N→∀v,A.σ (i+1) v+γ≤A.σ i v)
 (hS:∀i,i<A.N→∀v,A.σ i v=(S i).support v)
 (hT:∀i,i<A.N→∀v,B.σ i v=(T i).support v)
 (hL:∀i,i<A.N→(S i).L=(T i).L)
 (hVal:∀i,i<A.N→∀v j,j∈(S i).L→AbsLE ((S i).value v j-(T i).value v j) e):
 ∀x,A.depth.depth x≤B.depth.depth x+1∧B.depth.depth x≤A.depth.depth x+1:=by
 apply support_interlace A B hN hProj γ e hγ he hE hGap
 intro i hi v
 rw[hS i hi v,hT i hi v]
 exact support_close (S i) (T i) (hL i hi) e (hVal i hi) v
#print axioms support_close
#print axioms support_interlace
#print axioms layer_support_from_labels
end PeelingHullSupport

