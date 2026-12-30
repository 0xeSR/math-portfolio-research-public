import ThermalRational
import ThermalPhysicalTrace
namespace ThermalGeneric
open ThermalLinePoly ThermalTrace ThermalCoefficient ThermalCycleTrace ThermalCubeCycles ThermalRational Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableEq K]
def delta {r:Nat}(i:Fin r):Fin r→K:=fun j=>if i=j then 1 else 0
theorem energyOn_delta {r:Nat}(s:Fin r→Bool)(i:Fin r)(xs:List (Fin r))(hn:xs.Nodup):
 energyOn s (delta (K:=K) i) xs=(if i∈xs ∧ s i=true then 1 else 0):=by
 induction xs with
 |nil=>simp[energyOn]
 |cons j xs ih=>
   have hN:=List.nodup_cons.mp hn
   have h:=ih hN.2
   change (if s j then delta i j else 0)+energyOn s (delta i) xs=_
   rw[h]
   by_cases he:i=j
   · subst j
     have hnot:¬i∈xs:=hN.1
     simp [delta,hnot]
     cases hS:s i <;> simp <;> grind
   · simp only[delta,if_neg he,List.mem_cons]
     have hn':i≠j:=he
     simp only[hn',false_or]
     cases hS:s j <;> simp <;> grind
theorem energy_delta {r:Nat}(s:Fin r→Bool)(i:Fin r):
 energy s (delta (K:=K) i)=(if s i then 1 else 0):=by
 unfold energy
 rw[energyOn_delta s i _ (List.nodup_finRange r)]
 simp only[List.mem_finRange,true_and]
theorem energy_difference_witness {r:Nat}(s u:Fin r→Bool)(hne:s≠u):
 ∃b:Fin r→K,energy s b-energy u b≠0:=by
 have h:∃i,s i≠u i:=by
   classical
   by_cases h:∃i,s i≠u i
   · exact h
   · exfalso
     apply hne
     funext i
     by_cases he:s i=u i
     · exact he
     · exact False.elim (h ⟨i,he⟩)
 obtain ⟨i,hi⟩:=h
 refine ⟨delta i,?_⟩
 rw[energy_delta,energy_delta]
 cases hs:s i <;> cases hu:u i <;> simp_all <;> grind
noncomputable def diffPairs (r:Nat):List ((Fin r→Bool)×(Fin r→Bool)):=by
 classical
 exact (cube r).flatMap (fun s=>((cube r).filter (fun u=>decide (s≠u))).map (fun u=>(s,u)))
theorem mem_diffPairs {r:Nat}(s u:Fin r→Bool):(s,u)∈diffPairs r↔s≠u:=by
 unfold diffPairs
 simp only[List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq,Prod.mk.injEq]
 constructor
 · rintro ⟨v,hv,w,⟨hw,hn⟩,he1,he2⟩
   exact he1 ▸ he2 ▸ hn
 · intro h
   exact ⟨s,cube_mem _ s,u,⟨cube_mem _ u,h⟩,rfl,rfl⟩
noncomputable def regFns (r:Nat):List ((Fin r→K)→K):=
 (diffPairs r).map (fun p b=>energy p.1 b-energy p.2 b)
theorem regFns_poly {r:Nat}(f:(Fin r→K)→K)(hf:f∈regFns r):LinePoly f:=by
 obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hf
 exact line_sub _ _ (line_energy _) (line_energy _)
theorem regFns_nonzero {r:Nat}(f:(Fin r→K)→K)(hf:f∈regFns r):∃b,f b≠0:=by
 obtain ⟨⟨s,u⟩,hp,rfl⟩:=List.mem_map.mp hf
 exact energy_difference_witness s u ((mem_diffPairs s u).mp hp)
theorem regFns_implies {r:Nat}(b:Fin r→K)(h:∀f,f∈regFns r→f b≠0):regular b:=by
 intro s u he
 classical
 by_cases hn:s=u
 · exact hn
 · exfalso
   have hm:(fun b:Fin r→K=>energy s b-energy u b)∈regFns r:=List.mem_map.mpr ⟨(s,u),(mem_diffPairs s u).mpr hn,rfl⟩
   exact h _ hm (by grind)
theorem regular_in_box {r:Nat}(c:Fin r→K)(ε:K)(hε:0<ε):
 ∃b,box c ε b∧regular b:=by
 obtain ⟨b,hb,h⟩:=avoid_in_box c ε hε (regFns r) regFns_poly regFns_nonzero
 exact ⟨b,hb,regFns_implies b h⟩
theorem positive_regular (r:Nat):∃b:Fin r→K,regular b∧∀i,0<b i:=by
 obtain ⟨b,hbox,hr⟩:=regular_in_box (fun _:Fin r=>(1:K)) (1/2) (by grind)
 exact ⟨b,hr,fun i=>by have hh:=(hbox i).1;grind⟩
theorem rat_nonzero_eval {r:Nat}{f:(Fin r→K)→K}(F:RatOn regular f)(b:Fin r→K)(hb:regular b)(hn:F.num b≠0):
 f b≠0:=by
 have he:=F.eqRat b hb
 have hd:=F.denNonzero b hb
 grind
theorem simultaneous_coefficients {m r:Nat}(cols:Fin m→Fin r→Bool)(hm:2≤m)
 (hShort:∀w:List (Fin m),w.Nodup→0<w.length→w.length<m→wordSyn cols w≠(fun _=>false))
 (hFull:∀w:List (Fin m),w∈perms m→wordSyn cols w=(fun _=>false)):
 ∃j:Fin m,∀c:Fin r→K,∀ε:K,0<ε→∃b,box c ε b∧regular b∧
 (∀s:Fin r→Bool,coefficient cols (ThermalTrace.flip s b)≠0)∧
 (∀s:Fin r→Bool,coefficient cols (ThermalTrace.flip (sxor s (cols j)) b)≠coefficient cols (ThermalTrace.flip s b)):=by
 obtain ⟨b0,hr0,hpos⟩:=positive_regular (K:=K) r
 obtain ⟨j,hj⟩:=uniform_label_from_cycles cols b0 hm hr0 hpos hShort hFull
 refine ⟨j,?_⟩
 intro c ε hε
 let F:=rat_coefficient (K:=K) cols hShort
 let A:=fun s:Fin r→Bool=>rat_flip s F
 let B:=fun s:Fin r→Bool=>rat_sub (rat_flip (sxor s (cols j)) F) (A s)
 let fs:=regFns r++(cube r).map (fun s=>(A s).num)++(cube r).map (fun s=>(B s).num)
 have hF0:coefficient cols b0≠0:=by
   have hc:coefficient cols b0<0:=by
     apply coefficient_nonzero cols b0 hpos
     intro w hw k hk hkm
     obtain ⟨hl,hn⟩:=(mem_perms_iff m w).mp hw
     have hL:(w.take k).length=k:=by rw[List.length_take,hl,Nat.min_eq_left (by omega)]
     have hd:=hShort (w.take k) (List.Nodup.sublist (List.take_sublist k w) hn) (by omega) (by omega)
     classical
     by_cases h:∃i,wordSyn cols (w.take k) i=true
     · exact h
     · exfalso
       apply hd
       funext i
       cases he:wordSyn cols (w.take k) i
       · rfl
       · exact False.elim (h ⟨i,he⟩)
   grind
 have hLP:∀f,f∈fs→LinePoly f:=by
   intro f hf
   unfold fs at hf
   rw[List.mem_append,List.mem_append] at hf
   rcases hf with (hf|hf)|hf
   · exact regFns_poly f hf
   · obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hf
     exact (A s).numPoly
   · obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hf
     exact (B s).numPoly
 have hNZ:∀f,f∈fs→∃b,f b≠0:=by
   intro f hf
   unfold fs at hf
   rw[List.mem_append,List.mem_append] at hf
   rcases hf with (hf|hf)|hf
   · exact regFns_nonzero f hf
   · obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hf
     refine ⟨ThermalTrace.flip s b0,rat_witness (A s) _ (regular_flip s b0 hr0) ?_⟩
     rw[flip_involution]
     exact hF0
   · obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hf
     obtain ⟨b,hr,hd⟩:=hj s
     refine ⟨b,rat_witness (B s) b hr ?_⟩
     grind
 obtain ⟨b,hbox,hall⟩:=avoid_in_box c ε hε fs hLP hNZ
 have hr:regular b:=regFns_implies b (fun f hf=>hall f (List.mem_append_left _ (List.mem_append_left _ hf)))
 refine ⟨b,hbox,hr,?_,?_⟩
 · intro s
   apply rat_nonzero_eval (A s) b hr
   exact hall _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s,cube_mem _ s,rfl⟩)))
 · intro s
   have h:=rat_nonzero_eval (B s) b hr (hall _ (List.mem_append_right _ (List.mem_map.mpr ⟨s,cube_mem _ s,rfl⟩)))
   grind
theorem physical_simultaneous_coefficients {m n:Nat}(checks:List (ThermalPauli.Pauli n))
 (S:ThermalPauli.Pauli n→Prop)(L:ThermalPauli.Pauli n)
 (hL:ThermalPauli.centralizes checks L)(hN:¬S L)
 (hS:∀p q,S p→S q→S (ThermalPauli.mul p q))
 (hmin:∀p,ThermalPauli.centralizes checks p→¬S p→ThermalPauli.weight L≤ThermalPauli.weight p)
 (site:Fin m→Fin n)(hi:∀a b,site a=site b→a=b)(ha:∀j,ThermalPauli.active L (site j)=true)
 (hComplete:∀i,ThermalPauli.active L i=true→∃j,site j=i)(hm:2≤m):
 ∃j:Fin m,∀c:Fin checks.length→K,∀ε:K,0<ε→∃b,box c ε b∧regular b∧
 (∀s:Fin checks.length→Bool,coefficient (ThermalPauliCoefficient.cols checks L site) (ThermalTrace.flip s b)≠0)∧
 (∀s:Fin checks.length→Bool,coefficient (ThermalPauliCoefficient.cols checks L site)
    (ThermalTrace.flip (sxor s (ThermalPauliCoefficient.cols checks L site j)) b)≠
    coefficient (ThermalPauliCoefficient.cols checks L site) (ThermalTrace.flip s b)):=by
 exact simultaneous_coefficients (ThermalPauliCoefficient.cols checks L site) hm
   (ThermalPhysicalTrace.physical_short_nonzero checks S L hL hN hS hmin site hi ha)
   (ThermalPhysicalTrace.physical_full_perm_zero checks L hL site hi hComplete)
end ThermalGeneric
#print axioms ThermalGeneric.regular_in_box
#print axioms ThermalGeneric.positive_regular
#print axioms ThermalGeneric.simultaneous_coefficients

#print axioms ThermalGeneric.physical_simultaneous_coefficients

