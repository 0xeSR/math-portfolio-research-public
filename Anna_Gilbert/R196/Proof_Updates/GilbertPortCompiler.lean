import GilbertSix
namespace GilbertSixPorts
open GilbertSix
structure BareHost (N M:Nat) where
 left : Fin M→Fin N
 right : Fin M→Fin N
 increasing : ∀e,(left e).val<(right e).val
 simple : ∀e f,left e=left f→right e=right f→e=f
def endpoint {N M:Nat}(H:BareHost N M)(d:Fin M×Bool):Fin N:=if d.2 then H.right d.1 else H.left d.1
def darts (M:Nat):List (Fin M×Bool):=(List.finRange M).flatMap (fun e=>[(e,false),(e,true)])
theorem mem_darts {M:Nat}(d:Fin M×Bool):d∈darts M:=by
 unfold darts
 apply List.mem_flatMap.mpr
 refine ⟨d.1,List.mem_finRange _,?_⟩
 cases d with
 | mk e r => cases r <;> simp
def incident {N M:Nat}(H:BareHost N M)(v:Fin N):List (Fin M×Bool):=(darts M).filter (fun d=>decide (endpoint H d=v))
theorem mem_incident {N M:Nat}(H:BareHost N M)(v:Fin N)(d:Fin M×Bool):
 d∈incident H v ↔ endpoint H d=v :=by
 unfold incident
 rw [List.mem_filter]
 simp [mem_darts]
structure PortOrder {N M:Nat}(H:BareHost N M) where
 order : Fin N→List (Fin M×Bool)
 complete : ∀v d,d∈order v↔endpoint H d=v
 maxDegree : ∀v,(order v).length≤3
def numericOrder {N M:Nat}(H:BareHost N M)(h:∀v,(incident H v).length≤3):PortOrder H where
 order:=incident H
 complete:=mem_incident H
 maxDegree:=h
def compiledPort {N M:Nat}{H:BareHost N M}(O:PortOrder H)(d:Fin M×Bool):Fin 3 :=
 ⟨List.idxOf d (O.order (endpoint H d)), Nat.lt_of_lt_of_le
   (List.idxOf_lt_length_iff.mpr ((O.complete _ _).mpr rfl)) (O.maxDegree _)⟩
theorem compiled_injective {N M:Nat}{H:BareHost N M}(O:PortOrder H)(d f:Fin M×Bool)
 (he:endpoint H d=endpoint H f)(hp:compiledPort O d=compiledPort O f):d=f:=by
 have hv:=congrArg Fin.val hp
 change List.idxOf d (O.order (endpoint H d))=List.idxOf f (O.order (endpoint H f)) at hv
 let l:=O.order (endpoint H d)
 have h1:List.idxOf d l<l.length:=List.idxOf_lt_length_iff.mpr ((O.complete _ _).mpr rfl)
 have h2:List.idxOf f l<l.length:=List.idxOf_lt_length_iff.mpr ((O.complete _ _).mpr he.symm)
 have hv':List.idxOf d l=List.idxOf f l:=by dsimp [l]; rwa [he] at hv ⊢
 have hd:=List.getElem_idxOf h1
 have hf:=List.getElem_idxOf h2
 have hh : (⟨List.idxOf d l,h1⟩:Fin l.length)=⟨List.idxOf f l,h2⟩:=Fin.ext hv'
 have heq:=congrArg l.get hh
 exact hd.symm.trans (heq.trans hf)
def compileHost {N M:Nat}(H:BareHost N M)(O:PortOrder H):Host N M where
 left:=H.left
 right:=H.right
 increasing:=H.increasing
 simple:=H.simple
 port e r:=compiledPort O (e,r)
 port_distinct e r f s h hp:=by
   have hh:=compiled_injective O (e,r) (f,s) h hp
   exact Prod.mk.inj hh
theorem port_is_position {N M:Nat}(H:BareHost N M)(O:PortOrder H)(e:Fin M)(r:Bool):
 ((compileHost H O).port e r).val=List.idxOf (e,r) (O.order (endpoint H (e,r))) :=rfl
#print axioms compiled_injective
#print axioms compileHost
section
open Lean.Grind
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem ordinary_subcubic {N M:Nat}(H:BareHost N M)(h:∀v,(incident H v).length≤3)(k:Nat):
 (∃C:List (Fin N),C.length≤k∧∀e:Fin M,H.left e∈C∨H.right e∈C) ↔
 Nonempty (Repair (K:=K) (compileHost H (numericOrder H h)) k) :=
 GilbertSix.reduction_MR (K:=K) (compileHost H (numericOrder H h)) k
theorem increase_subcubic {N M:Nat}(H:BareHost N M)(h:∀v,(incident H v).length≤3)(k:Nat):
 (∃C:List (Fin N),C.length≤k∧∀e:Fin M,H.left e∈C∨H.right e∈C) ↔
 ∃R:Repair (K:=K) (compileHost H (numericOrder H h)) k,IncreaseOnly R :=
 GilbertSix.reduction (K:=K) (compileHost H (numericOrder H h)) k
end
#print axioms ordinary_subcubic
#print axioms increase_subcubic
end GilbertSixPorts
