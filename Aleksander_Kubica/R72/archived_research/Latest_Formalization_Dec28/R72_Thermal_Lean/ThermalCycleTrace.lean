import ThermalSyndromeCycles
namespace ThermalCycleTrace
open ThermalTrace ThermalCoefficient ThermalCycle ThermalLagrange ThermalCubeCycles ThermalSyndromeCycles Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
theorem vertex_split {V A:Type}(mv:A→V→V)(w:List A)(s v:V)(h:v∈vertices mv w s):
 ∃l r:List A,w=l++r∧r≠[]∧v=walkF mv l s:=by
 induction w generalizing s with
 |nil=>simp[vertices] at h
 |cons j w ih=>
   rw[vertices,List.mem_cons] at h
   rcases h with he|he
   · exact ⟨[],j::w,rfl,by simp,he⟩
   · obtain ⟨l,r,hh,hn,he'⟩:=ih (mv j s) he
     refine ⟨j::l,r,?_,hn,he'⟩
     rw[hh]
     rfl
theorem vertex_nodup {m r:Nat}(cols:Fin m→Fin r→Bool)
 (hShort:∀w:List (Fin m),w.Nodup→0<w.length→w.length<m→wordSyn cols w≠(fun _=>false))
 (w:List (Fin m))(s:Fin r→Bool)(hn:w.Nodup)(hl:w.length≤m):
 (vertices (move cols) w s).Nodup:=by
 induction w generalizing s with
 |nil=>simp[vertices]
 |cons j w ih=>
   rw[vertices,List.nodup_cons]
   have hN:=List.nodup_cons.mp hn
   refine ⟨?_,ih (move cols j s) hN.2 (by simpa only[List.length_cons] using Nat.le_of_succ_le hl)⟩
   intro he
   obtain ⟨l,r,hh,hr,he'⟩:=vertex_split (move cols) w (move cols j s) s he
   have hLen:l.length+1<m:=by
     have hpos:0<r.length:=List.length_pos_iff.mpr hr
     have h:=congrArg List.length hh
     rw[List.length_append] at h
     simp only[List.length_cons] at hl
     omega
   have hPref:(j::l) <+: (j::w):=by rw[hh];exact List.prefix_append (j::l) r
   have hnd:(j::l).Nodup:=List.Nodup.sublist hPref.sublist hn
   have hclosed:walkF (move cols) (j::l) s=s:=he'.symm
   rw[walk_syn] at hclosed
   exact (hShort (j::l) hnd (by simp) (by simpa only[List.length_cons] using hLen)) (sxor_cancel s _ hclosed)
theorem vertices_range {V A:Type}(mv:A→V→V)(w:List A)(s:V):
 vertices mv w s=(List.range w.length).map (fun k=>walkF mv (w.take k) s):=by
 induction w generalizing s with
 |nil=>rfl
 |cons j w ih=>
   rw[vertices,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
   rw[ih]
   rfl
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableEq K]
def regular {r:Nat}(b:Fin r→K):Prop:=∀s t:Fin r→Bool,energy s b=energy t b→s=t
theorem energy_sign_transform {r:Nat}(s u:Fin r→Bool)(b:Fin r→K):
 energy s (ThermalTrace.flip u b)=energy (sxor u s) b-energy u b:=by
 have h:=energy_flip u s b
 grind
theorem regular_flip {r:Nat}(s:Fin r→Bool)(b:Fin r→K)(h:regular b):regular (ThermalTrace.flip s b):=by
 intro u v he
 rw[energy_sign_transform,energy_sign_transform] at he
 have he':energy (sxor s u) b=energy (sxor s v) b:=by grind
 have hh:=h _ _ he'
 have hu:=congrArg (sxor s) hh
 rw[←sxor_assoc,←sxor_assoc,sxor_self,sxor_comm (fun _=>false) u,sxor_zero,sxor_comm (fun _=>false) v,sxor_zero] at hu
 exact hu
theorem neg_energy_inj {r:Nat}(b:Fin r→K)(h:regular b):Function.Injective (fun s=> -energy s b):=by
 intro s t he
 apply h
 grind
theorem wgt_eq_prod (x:K)(xs:List K):
 wgt x xs=(xs.map (fun y=>if y=x then 1 else (x-y)⁻¹)).prod:=by
 induction xs with
 |nil=>rfl
 |cons y r ih=>simp only[wgt,List.map_cons,List.prod_cons,ih]
theorem term_denom {m r:Nat}(cols:Fin m→Fin r→Bool)(b:Fin r→K)
 (hShort:∀w:List (Fin m),w.Nodup→0<w.length→w.length<m→wordSyn cols w≠(fun _=>false))
 (hb:regular b)(w:List (Fin m))(hw:w∈perms m)(hm:0<m)(s:Fin r→Bool):
 term (move cols) (fun u=> -energy u b) (s,w)=denomProd cols (ThermalTrace.flip s b) w:=by
 obtain ⟨hL,hN⟩:=(mem_perms_iff m w).mp hw
 unfold term denomProd
 rw[vertices_range,List.map_map]
 have he:List.range w.length=0::(List.range (m-1)).map Nat.succ:=by
   have h:m=(m-1)+1:=by omega
   rw[hL,h,List.range_succ_eq_map]
   have hM:m-1+1-1=m-1:=by omega
   -- rewriting h may alter m on right
   simp only[Nat.add_sub_cancel] 
 rw[he,List.map_cons]
 change wgt (-energy s b) ((-energy s b)::((List.range (m-1)).map Nat.succ).map
   (fun k=> -energy (walkF (move cols) (w.take k) s) b))=_
 rw[wgt,if_pos rfl]
 have hh:wgt (-energy s b) (((List.range (m-1)).map Nat.succ).map (fun k=> -energy (walkF (move cols) (w.take k) s) b))=
   ((List.range (m-1)).map (fun k=>(energy (wordSyn cols (w.take (k+1))) (ThermalTrace.flip s b))⁻¹)).prod:=by
   rw[wgt_eq_prod,List.map_map,List.map_map]
   apply congrArg List.prod
   apply List.map_congr_left
   intro k hk
   change (if -energy (walkF (move cols) (w.take (k+1)) s) b= -energy s b then 1 else
      (-energy s b- -energy (walkF (move cols) (w.take (k+1)) s) b)⁻¹)=_
   have hK:k+1<m:=by have h:=List.mem_range.mp hk;omega
   have hLen:(w.take (k+1)).length=k+1:=by rw[List.length_take,hL,Nat.min_eq_left (by omega)]
   have hnd: (w.take (k+1)).Nodup:=List.Nodup.sublist (List.take_sublist _ _) hN
   have hNon:=hShort _ hnd (by omega) (by omega)
   have hNe:-energy (walkF (move cols) (w.take (k+1)) s) b≠ -energy s b:=by
     intro he
     have h:=neg_energy_inj b hb he
     rw[walk_syn] at h
     exact hNon (sxor_cancel s _ h)
   rw[if_neg hNe,walk_syn]
   have hE:=energy_flip s (wordSyn cols (w.take (k+1))) b
   have h':-energy s b- -energy (sxor s (wordSyn cols (w.take (k+1)))) b=
      energy (wordSyn cols (w.take (k+1))) (ThermalTrace.flip s b):=by grind
   rw[h']
 rw[hh]
 grind
theorem sum_append_field (xs ys:List K):(xs++ys).sum=xs.sum+ys.sum:=by
 induction xs with
 |nil=>simp;grind
 |cons a r ih=>simp only[List.cons_append,List.sum_cons,ih];grind
theorem sum_pairs {V A:Type}(xs:List V)(ws:List (List A))(f:V×List A→K):
 ((pairs xs ws).map f).sum=(xs.map (fun x=>(ws.map (fun w=>f (x,w))).sum)).sum:=by
 induction xs with
 |nil=>rfl
 |cons x r ih=>
   change ((ws.map (fun w=>(x,w))++pairs r ws).map f).sum=_
   rw[List.map_append,sum_append_field,List.map_map,ih]
   rfl
theorem trace_cancel {m r:Nat}(cols:Fin m→Fin r→Bool)(b:Fin r→K)(hm:2≤m)(hb:regular b)
 (hShort:∀w:List (Fin m),w.Nodup→0<w.length→w.length<m→wordSyn cols w≠(fun _=>false))
 (hFull:∀w:List (Fin m),w∈perms m→wordSyn cols w=(fun _=>false)):
 ((orbit cols).map (fun s=>coefficient cols (ThermalTrace.flip s b))).sum=0:=by
 let E:=fun s:Fin r→Bool=> -energy s b
 let ps:=pairs (orbit cols) (perms m)
 have H:=aggregate_cycle_cancel (move cols) E ps (orbit_pair_rotation_perm cols (by omega))
   m hm
   (fun p hp=>by rw[walk_syn,hFull p.2 ((mem_pairs _ _ _).mp hp).2,sxor_zero])
   (fun p hp=>((mem_perms_iff _ _).mp ((mem_pairs _ _ _).mp hp).2).1)
   (fun p hp=>by
     obtain ⟨hLen,hN⟩:=(mem_perms_iff _ _).mp ((mem_pairs _ _ _).mp hp).2
     exact map_nodup_inj E (neg_energy_inj b hb) _ (vertex_nodup cols hShort p.2 p.1 hN (by omega)))
 have hmap:ps.map (term (move cols) E)=ps.map (fun p=>denomProd cols (ThermalTrace.flip p.1 b) p.2):=by
   apply List.map_congr_left
   intro p hp
   cases p with
   |mk s w=>exact term_denom cols b hShort hb w ((mem_pairs _ _ _).mp hp).2 (by omega) s
 rw[hmap] at H
 unfold ps at H
 rw[sum_pairs] at H
 have hSum:=sum_scale (orbit cols) (fun s=>((perms m).map (denomProd cols (ThermalTrace.flip s b))).sum) (-2:K)
 unfold coefficient
 rw[←hSum]
 grind
theorem uniform_label_from_cycles {m r:Nat}(cols:Fin m→Fin r→Bool)(b0:Fin r→K)(hm:2≤m)
 (hb0:regular b0)(hb:∀i,0<b0 i)
 (hShort:∀w:List (Fin m),w.Nodup→0<w.length→w.length<m→wordSyn cols w≠(fun _=>false))
 (hFull:∀w:List (Fin m),w∈perms m→wordSyn cols w=(fun _=>false)):
 ∃j:Fin m,∀s:Fin r→Bool,∃b:Fin r→K,regular b∧
 coefficient cols (ThermalTrace.flip (sxor s (cols j)) b)≠coefficient cols (ThermalTrace.flip s b):=by
 classical
 let f:=coefficient (K:=K) cols
 have hf:f b0<0:=by
   apply coefficient_nonzero cols b0 hb
   intro w hw k hk hkm
   obtain ⟨hl,hn⟩:=(mem_perms_iff m w).mp hw
   have hL:(w.take k).length=k:=by rw[List.length_take,hl,Nat.min_eq_left (by omega)]
   have hd:=hShort (w.take k) (List.Nodup.sublist (List.take_sublist k w) hn) (by omega) (by omega)
   by_cases he:∃i,wordSyn cols (w.take k) i=true
   · exact he
   · exfalso
     apply hd
     funext i
     cases h:wordSyn cols (w.take k) i
     · rfl
     · exact False.elim (he ⟨i,h⟩)
 have hMismatch:∃j:Fin m,∃b:Fin r→K,regular b∧f (ThermalTrace.flip (cols j) b)≠f b:=by
   by_cases h:∃j:Fin m,∃b:Fin r→K,regular b∧f (ThermalTrace.flip (cols j) b)≠f b
   · exact h
   · exfalso
     have hi:∀j b,regular b→f (ThermalTrace.flip (cols j) b)=f b:=by
       intro j b hreg
       by_cases he:f (ThermalTrace.flip (cols j) b)=f b
       · exact he
       · exact False.elim (h ⟨j,b,hreg,he⟩)
     have hmap:(orbit cols).map (fun s=>f (ThermalTrace.flip s b0))=(orbit cols).map (fun _=>f b0):=by
       apply List.map_congr_left
       intro s hs
       obtain ⟨w,hw⟩:=orbit_reachable cols s hs
       rw[←hw]
       exact invariant_word_on_domain cols f regular (fun s b h=>regular_flip s b h) hi w b0 hb0
     have hc:=trace_cancel cols b0 hm hb0 hShort hFull
     change ((orbit cols).map (fun s=>f (ThermalTrace.flip s b0))).sum=0 at hc
     rw[hmap] at hc
     have hn:=negative_const_sum (orbit cols) (f b0) hf (orbit_nonempty cols)
     grind
 obtain ⟨j,b,hb',h⟩:=hMismatch
 refine ⟨j,?_⟩
 intro s
 refine ⟨ThermalTrace.flip s b,regular_flip s b hb',?_⟩
 rw[flip_xor,flip_commute s (cols j),flip_involution]
 exact h

end ThermalCycleTrace
#print axioms ThermalCycleTrace.vertex_nodup
#print axioms ThermalCycleTrace.regular_flip
#print axioms ThermalCycleTrace.term_denom

#print axioms ThermalCycleTrace.trace_cancel
#print axioms ThermalCycleTrace.uniform_label_from_cycles

