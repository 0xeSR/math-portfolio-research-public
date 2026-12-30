import ThermalCubeCycles
import ThermalTrace
namespace ThermalSyndromeCycles
open ThermalTrace ThermalCoefficient ThermalCycle ThermalCubeCycles
set_option autoImplicit false
set_option linter.unusedSectionVars false
theorem sxor_zero {r:Nat}(s:Fin r→Bool):sxor s (fun _=>false)=s:=by funext i;unfold sxor;simp
theorem sxor_comm {r:Nat}(s t:Fin r→Bool):sxor s t=sxor t s:=by funext i;exact Bool.xor_comm _ _
theorem sxor_assoc {r:Nat}(s t u:Fin r→Bool):sxor (sxor s t) u=sxor s (sxor t u):=by funext i;exact Bool.xor_assoc _ _ _
theorem sxor_self {r:Nat}(s:Fin r→Bool):sxor s s=(fun _=>false):=by funext i;exact Bool.xor_self _
theorem sxor_cancel {r:Nat}(s u:Fin r→Bool)(h:sxor s u=s):u=(fun _=>false):=by
 have he:=congrArg (sxor s) h
 rw[←sxor_assoc,sxor_self] at he
 rw[sxor_comm (fun _=>false) u,sxor_zero] at he
 exact he
def move {m r:Nat}(cols:Fin m→Fin r→Bool)(j:Fin m)(s:Fin r→Bool):Fin r→Bool:=sxor s (cols j)
theorem move_invol {m r:Nat}(cols:Fin m→Fin r→Bool)(j:Fin m)(s:Fin r→Bool):
 move cols j (move cols j s)=s:=by unfold move;rw[sxor_assoc,sxor_self,sxor_zero]
theorem walk_syn {m r:Nat}(cols:Fin m→Fin r→Bool)(w:List (Fin m))(s:Fin r→Bool):
 walkF (move cols) w s=sxor s (wordSyn cols w):=by
 induction w generalizing s with
 |nil=>simp only[walkF,wordSyn,sxor_zero]
 |cons j w ih=>simp only[walkF,ih,move,wordSyn,sxor_assoc]
def rawOrbit {m r:Nat}(cols:Fin m→Fin r→Bool):List (Fin m)→List (Fin r→Bool)
 |[]=>[fun _=>false]
 |j::w=>rawOrbit cols w++(rawOrbit cols w).map (move cols j)
theorem raw_contains_zero {m r:Nat}(cols:Fin m→Fin r→Bool)(w:List (Fin m)):
 (fun _=>false)∈rawOrbit cols w:=by
 induction w with
 |nil=>exact List.mem_cons_self
 |cons j w ih=>exact List.mem_append_left _ ih
theorem raw_reachable {m r:Nat}(cols:Fin m→Fin r→Bool)(w:List (Fin m))(s:Fin r→Bool)
 (hs:s∈rawOrbit cols w):∃v:List (Fin m),wordSyn cols v=s:=by
 induction w generalizing s with
 |nil=>
   simp only[rawOrbit,List.mem_cons,List.not_mem_nil,or_false] at hs
   exact ⟨[],hs.symm⟩
 |cons j w ih=>
   rw[rawOrbit,List.mem_append] at hs
   rcases hs with hs|hs
   · exact ih s hs
   · obtain ⟨t,ht,he⟩:=List.mem_map.mp hs
     obtain ⟨v,hv⟩:=ih t ht
     refine ⟨j::v,?_⟩
     rw[wordSyn,hv,sxor_comm,←move]
     exact he
theorem raw_closed {m r:Nat}(cols:Fin m→Fin r→Bool)(w:List (Fin m))(j:Fin m)(hj:j∈w)
 (s:Fin r→Bool)(hs:s∈rawOrbit cols w):move cols j s∈rawOrbit cols w:=by
 induction w generalizing s with
 |nil=>exact False.elim (List.not_mem_nil hj)
 |cons k w ih=>
   rw[rawOrbit,List.mem_append] at hs ⊢
   rw[List.mem_cons] at hj
   rcases hj with he|hj
   · subst j
     rcases hs with hs|hs
     · exact Or.inr (List.mem_map.mpr ⟨s,hs,rfl⟩)
     · obtain ⟨t,ht,h⟩:=List.mem_map.mp hs
       rw[←h,move_invol]
       exact Or.inl ht
   · rcases hs with hs|hs
     · exact Or.inl (ih hj s hs)
     · obtain ⟨t,ht,h⟩:=List.mem_map.mp hs
       have hm:move cols j (move cols k t)=move cols k (move cols j t):=by
         unfold move
         rw[sxor_assoc,sxor_assoc,sxor_comm (cols k) (cols j)]
       rw[←h,hm]
       exact Or.inr (List.mem_map.mpr ⟨move cols j t,ih hj t ht,rfl⟩)
noncomputable def dedup {X:Type}:List X→List X
 |[]=>[]
 |x::r=>open Classical in if x∈r then dedup r else x::dedup r
theorem dedup_mem {X:Type}(xs:List X)(x:X):x∈dedup xs↔x∈xs:=by
 classical
 induction xs with
 |nil=>rfl
 |cons y r ih=>
   unfold dedup
   by_cases h:y∈r
   · rw[if_pos h,ih,List.mem_cons]
     exact ⟨Or.inr,fun he=>by rcases he with rfl|he;exact h;exact he⟩
   · rw[if_neg h,List.mem_cons,List.mem_cons,ih]
theorem dedup_nodup {X:Type}(xs:List X):(dedup xs).Nodup:=by
 classical
 induction xs with
 |nil=>simp[dedup]
 |cons x r ih=>
   unfold dedup
   by_cases h:x∈r
   · rw[if_pos h];exact ih
   · rw[if_neg h,List.nodup_cons]
     exact ⟨fun hx=>h ((dedup_mem r x).mp hx),ih⟩
noncomputable def orbit {m r:Nat}(cols:Fin m→Fin r→Bool):List (Fin r→Bool):=dedup (rawOrbit cols (List.finRange m))
theorem orbit_nodup {m r:Nat}(cols:Fin m→Fin r→Bool):(orbit cols).Nodup:=dedup_nodup _
theorem orbit_nonempty {m r:Nat}(cols:Fin m→Fin r→Bool):orbit cols≠[]:=by
 have h:(fun _=>false)∈orbit cols:=(dedup_mem _ _).mpr (raw_contains_zero cols _)
 intro he
 rw[he] at h
 exact List.not_mem_nil h
theorem orbit_reachable {m r:Nat}(cols:Fin m→Fin r→Bool)(s:Fin r→Bool)(hs:s∈orbit cols):
 ∃w:List (Fin m),wordSyn cols w=s:=raw_reachable cols _ _ ((dedup_mem _ _).mp hs)
theorem orbit_closed {m r:Nat}(cols:Fin m→Fin r→Bool)(j:Fin m)(s:Fin r→Bool)(hs:s∈orbit cols):
 move cols j s∈orbit cols:=(dedup_mem _ _).mpr (raw_closed cols _ j (List.mem_finRange j) s ((dedup_mem _ _).mp hs))
theorem orbit_pair_rotation_perm {m r:Nat}(cols:Fin m→Fin r→Bool)(hm:0<m):
 ((pairs (orbit cols) (perms m)).map (rot (move cols))).Perm (pairs (orbit cols) (perms m)):=by
 let ps:=pairs (orbit cols) (perms m)
 have hn:ps.Nodup:=pairs_nodup _ _ (orbit_nodup cols) (perms_nodup m)
 have hmap:(ps.map (rot (move cols))).Nodup:=map_nodup_inj _ (rotation_inj _ (move_invol cols)) _ hn
 apply nodup_subset_same_length_perm _ _ hmap hn _ (List.length_map _)
 intro p hp
 obtain ⟨q,hq,hqp⟩:=List.mem_map.mp hp
 rw[←hqp]
 obtain ⟨s,w⟩:=q
 obtain ⟨hs,hw⟩:=(mem_pairs _ _ _).mp hq
 cases w with
 |nil=>have h:([ ]:List (Fin m)).length=m:=(mem_perms_iff _ _).mp hw |>.1
       simp at h
       omega
 |cons j r=>
   apply (mem_pairs _ _ _).mpr
   refine ⟨orbit_closed cols j s hs,?_⟩
   change r++[j]∈perms m
   have hP:(r++[j]).Perm (j::r):=List.perm_append_comm
   obtain ⟨hL,hN⟩:=(mem_perms_iff _ _).mp hw
   exact (mem_perms_iff _ _).mpr ⟨hP.length_eq.trans hL,hP.nodup_iff.mpr hN⟩
end ThermalSyndromeCycles
#print axioms ThermalSyndromeCycles.orbit_closed
#print axioms ThermalSyndromeCycles.orbit_reachable
#print axioms ThermalSyndromeCycles.orbit_pair_rotation_perm

