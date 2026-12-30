import GilbertSix
import GilbertCliqueCut
set_option linter.unusedSectionVars false
namespace GilbertCliqueField
open Lean.Grind GilbertCliqueCut
section
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
theorem cast_add (a b:Nat):((a+b:Nat):K)=(a:K)+(b:K):=GilbertSix.cast_add_nat a b
theorem cast_reflect (a b:Nat)(h:(a:K)≤(b:K)):a≤b:=by
  by_cases hh:a≤b
  · exact hh
  · exfalso
    have he:a=b+(a-b):=by omega
    have hpos:0<((a-b:Nat):K):=GilbertSix.cast_pos_nat _ (by omega)
    rw [he,cast_add] at h
    grind
inductive Trail {I:Inst}(w:RE I→K):RV I→RV I→K→Prop where
 | nil (u):Trail w u u 0
 | step {u v n}(e:RE I):Trail w u (rsrc e) n→rvalid e→v=rdst e→Trail w u v (n+w e)
 | back {u v n}(e:RE I):Trail w u (rdst e) n→rvalid e→v=rsrc e→Trail w u v (n+w e)
def RepairF {I:Inst}(F:List (RE I))(w:RE I→K):Prop :=
 F.length≤I.K ∧ (∀e,rvalid e→0<w e) ∧
 (∀e,rvalid e→e∉F→w e=(wt e:K)) ∧
 (∀ e,rvalid e→∀ n,Trail w (rsrc e) (rdst e) n→w e≤n)
def IOF {I:Inst}(F:List (RE I))(w:RE I→K):Prop :=RepairF F w ∧ ∀e,rvalid e→(wt e:K)≤w e
theorem lift_oldF {I:Inst}{F:List (RE I)}{w:RE I→K}(h:RepairF F w)
    {u v:V I}{n:Nat}(p:Reach (oldFilter F) u v n):
    Trail w (.old u) (.old v) ((2*n:Nat):K):=by
 induction p with
 | nil => simpa [Semiring.natCast_zero] using Trail.nil (w:=w) (.old u)
 | step e _ hv hF he ih =>
   have hwt:w (.old e)=((2:Nat):K):=h.2.2.1 _ hv (fun hh=>hF ((oldFilter_mem F e).mpr hh))
   have hh:=Trail.step (.old e) ih hv (congrArg RV.old he)
   rw [hwt] at hh
   simpa [Nat.mul_add,cast_add] using hh
 | back e _ hv hF he ih =>
   have hwt:w (.old e)=((2:Nat):K):=h.2.2.1 _ hv (fun hh=>hF ((oldFilter_mem F e).mpr hh))
   have hh:=Trail.back (.old e) ih hv (congrArg RV.old he)
   rw [hwt] at hh
   simpa [Nat.mul_add,cast_add] using hh
theorem trail_append {I:Inst}{w:RE I→K}{u v z:RV I}{n m:K}
    (p:Trail w u v n)(q:Trail w v z m):Trail w u z (n+m):=by
 induction q with
 | nil => simpa [Semiring.add_zero] using p
 | step e _ he hz ih =>
   have hh:=Trail.step e ih he hz
   simpa [Semiring.add_assoc] using hh
 | back e _ he hz ih =>
   have hh:=Trail.back e ih he hz
   simpa [Semiring.add_assoc] using hh
theorem cut_of_repairF {I:Inst}{F:List (RE I)}{w:RE I→K}(h:RepairF F w):
 Cut (oldFilter F):=by
 refine ⟨Nat.le_trans (oldFilter_len F) h.1,?_⟩
 intro n p
 obtain ⟨j,h1,h2,h3⟩:=one_intact h.1
 have h1':w (.pend j false)=((2:Nat):K):=h.2.2.1 _ trivial h1
 have h2':w (.pend j true)=((2:Nat):K):=h.2.2.1 _ trivial h2
 have h3':w (.heavy j)=((2*I.ell+5:Nat):K):=h.2.2.1 _ trivial h3
 have hA:Trail w (.leaf j false) (.old (.main .S)) ((2:Nat):K):=by
   have hh:=Trail.step (w:=w) (.pend j false) (Trail.nil (.leaf j false)) trivial rfl
   rw [h1'] at hh
   have hz:(0:K)+((2:Nat):K)=((2:Nat):K):=by grind
   rw [hz] at hh
   exact hh
 have hB:=trail_append hA (lift_oldF h p)
 have hC:Trail w (.leaf j false) (.leaf j true) ((2+2*n+2:Nat):K):=by
   have hh:=Trail.back (.pend j true) hB trivial rfl
   rw [h2'] at hh
   simpa [cast_add,rsrc] using hh
 have hD:=h.2.2.2 (.heavy j) trivial _ hC
 rw [h3'] at hD
 have hn:=cast_reflect (K:=K) _ _ hD
 omega
theorem trail_to_nat {I:Inst}{w:RE I→Nat}{u v:RV I}{n:K}
 (h:Trail (fun e=>(w e:K)) u v n):∃m:Nat,RWalk w u v m∧n=(m:K):=by
 induction h with
 | nil => exact ⟨0,RWalk.nil _,by rw [Semiring.natCast_zero]⟩
 | step e _ hv he ih =>
   obtain ⟨m,hm,hc⟩:=ih
   exact ⟨m+w e,RWalk.step e hm hv he,by rw [hc,cast_add]⟩
 | back e _ hv he ih =>
   obtain ⟨m,hm,hc⟩:=ih
   exact ⟨m+w e,RWalk.back e hm hv he,by rw [hc,cast_add]⟩
theorem repairs_from_clique {I:Inst}(h:I.Clique):
 ∃(F:List (RE I))(w:RE I→K),IOF F w:=by
 obtain ⟨x,rho,hr,ha,hb⟩:=clique_select h
 let F:=(cliqueCuts x rho).map RE.old
 let w:=metricW (phi x rho)
 have hi:IORepair F w:=⟨⟨by simp [F,cliqueCuts_len],
   fun e hv hn => (clique_repair_weights x rho hr ha hb e hv).2 hn,metricW_consistent _⟩,
   fun e hv => (clique_repair_weights x rho hr ha hb e hv).1⟩
 have hp (e:RE I) (hv:rvalid e):0<w e:=by
   have hh:=hi.2 e hv
   cases e <;> simp [wt] at hh <;> omega
 refine ⟨F,fun e=>(w e:K),⟨⟨hi.1.1,fun e hv=>GilbertSix.cast_pos_nat _ (hp e hv),?_ ,?_⟩,?_⟩⟩
 · intro e hv hn
   change (w e:K)=(wt e:K)
   rw [hi.1.2.1 e hv hn]
 · intro e hv n ht
   obtain ⟨m,hm,hc⟩:=trail_to_nat ht
   rw [hc]
   exact GilbertSix.cast_mono_nat _ _ (hi.1.2.2 e hv _ hm)
 · intro e hv
   exact GilbertSix.cast_mono_nat _ _ (hi.2 e hv)
theorem clique_iff_field_repairs (I:Inst):
 (I.Clique ↔ ∃(F:List (RE I))(w:RE I→K),RepairF F w) ∧
 (I.Clique ↔ ∃(F:List (RE I))(w:RE I→K),IOF F w):=by
 refine ⟨⟨?_,fun ⟨_,_,h⟩=>clique_of_cut (cut_of_repairF h)⟩,
   ⟨repairs_from_clique,fun ⟨_,_,h⟩=>clique_of_cut (cut_of_repairF h.1)⟩⟩
 intro h
 obtain ⟨F,w,h⟩:=repairs_from_clique (K:=K) h
 exact ⟨F,w,h.1⟩
end
#print axioms clique_iff_field_repairs
end GilbertCliqueField
