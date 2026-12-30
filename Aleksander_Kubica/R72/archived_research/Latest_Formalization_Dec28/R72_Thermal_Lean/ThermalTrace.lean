import Std
namespace ThermalTrace
open Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def flip {r:Nat}(s:Fin r→Bool)(b:Fin r→K):Fin r→K:=fun i=>if s i then -b i else b i
def sxor {r:Nat}(s u:Fin r→Bool):Fin r→Bool:=fun i=>s i^^u i
def wordSyn {m r:Nat}(cols:Fin m→Fin r→Bool):List (Fin m)→Fin r→Bool
 | []=>fun _=>false
 | j::w=>sxor (cols j) (wordSyn cols w)
def energyOn {r:Nat}(s:Fin r→Bool)(b:Fin r→K)(w:List (Fin r)):K:=
 (w.map (fun i=>if s i then b i else 0)).sum
def energy {r:Nat}(s:Fin r→Bool)(b:Fin r→K):K:=energyOn s b (List.finRange r)
theorem flip_zero {r:Nat}(b:Fin r→K):flip (fun _=>false) b=b:=by funext i;unfold flip;simp
theorem flip_xor {r:Nat}(s u:Fin r→Bool)(b:Fin r→K):
 flip (sxor s u) b=flip s (flip u b):=by
 funext i
 unfold flip sxor
 cases h:s i <;> cases hu:u i <;> simp_all <;> grind
theorem flip_involution {r:Nat}(s:Fin r→Bool)(b:Fin r→K):flip s (flip s b)=b:=by
 funext i;unfold flip;cases h:s i <;> simp <;> grind
theorem flip_commute {r:Nat}(s u:Fin r→Bool)(b:Fin r→K):
 flip s (flip u b)=flip u (flip s b):=by
 rw[←flip_xor,←flip_xor]
 have h:sxor s u=sxor u s:=by funext i;unfold sxor;exact Bool.xor_comm _ _
 rw[h]
theorem energyOn_flip {r:Nat}(s u:Fin r→Bool)(b:Fin r→K)(w:List (Fin r)):
 energyOn s b w-energyOn (sxor s u) b w= -energyOn u (flip s b) w:=by
 induction w with
 |nil=>simp[energyOn];grind
 |cons i w ih=>
   have hh:(if s i then b i else 0)-(if sxor s u i then b i else 0)= -(if u i then flip s b i else 0):=by
     unfold sxor flip
     cases hs:s i <;> cases hu:u i <;> simp_all <;> grind
   change ((if s i then b i else 0)+energyOn s b w)-((if sxor s u i then b i else 0)+energyOn (sxor s u) b w)= -((if u i then flip s b i else 0)+energyOn u (flip s b) w)
   grind
theorem energy_flip {r:Nat}(s u:Fin r→Bool)(b:Fin r→K):
 energy s b-energy (sxor s u) b= -energy u (flip s b):=energyOn_flip s u b _
theorem energyOn_nonneg {r:Nat}(s:Fin r→Bool)(b:Fin r→K)(w:List (Fin r))
 (hb:∀i,0≤b i):0≤energyOn s b w:=by
 induction w with
 |nil=>simp[energyOn]
 |cons i w ih=>
   simp only[energyOn,List.map_cons,List.sum_cons] at *
   cases hs:s i <;> simp <;> have hh:=hb i <;> grind
theorem energyOn_positive {r:Nat}(s:Fin r→Bool)(b:Fin r→K)(w:List (Fin r))
 (hb:∀i,0<b i)(hex:∃i,i∈w∧s i=true):0<energyOn s b w:=by
 induction w with
 |nil=>simp at hex
 |cons i w ih=>
   simp only[energyOn,List.map_cons,List.sum_cons] at *
   by_cases hs:s i=true
   · have hh:=hb i
     have hn:=energyOn_nonneg s b w (fun k=>Std.le_of_lt (hb k))
     unfold energyOn at hn
     simp[hs];grind
   · have hh:∃k,k∈w∧s k=true:=by
       obtain ⟨k,hk,hk'⟩:=hex
       rw[List.mem_cons] at hk
       rcases hk with he|he
       · subst k;contradiction
       · exact ⟨k,he,hk'⟩
     have hp:=ih hh
     simp[hs];grind
theorem positive_energy {r:Nat}(s:Fin r→Bool)(b:Fin r→K)(hb:∀i,0<b i)(h:∃i,s i=true):0<energy s b:=by
 obtain ⟨i,hi⟩:=h
 exact energyOn_positive s b _ hb ⟨i,List.mem_finRange i,hi⟩
theorem invariant_word {m r:Nat}(cols:Fin m→Fin r→Bool)(f:(Fin r→K)→K)
 (hinv:∀j b,f (flip (cols j) b)=f b)(w:List (Fin m))(b:Fin r→K):
 f (flip (wordSyn cols w) b)=f b:=by
 induction w with
 |nil=>rw[wordSyn,flip_zero]
 |cons j w ih=>rw[wordSyn,flip_xor,hinv,ih]
theorem positive_const_sum {X:Type}(xs:List X)(a:K)(ha:0<a)(hxs:xs≠[]):
 0<(xs.map (fun _=>a)).sum:=by
 induction xs with
 |nil=>contradiction
 |cons x xs ih=>
   simp only[List.map_cons,List.sum_cons]
   by_cases he:xs=[]
   · subst xs;simp;grind
   · have h:=ih he;grind
theorem negative_const_sum {X:Type}(xs:List X)(a:K)(ha:a<0)(hxs:xs≠[]):
 (xs.map (fun _=>a)).sum<0:=by
 induction xs with
 |nil=>contradiction
 |cons x xs ih=>
   simp only[List.map_cons,List.sum_cons]
   by_cases he:xs=[]
   · subst xs;simp;grind
   · have h:=ih he;grind
theorem trace_forces_fixed_label {m r:Nat}(cols:Fin m→Fin r→Bool)(f:(Fin r→K)→K)
 (orbit:List (List (Fin m)))(ho:orbit≠[])
 (htrace:∀b,(orbit.map (fun w=>f (flip (wordSyn cols w) b))).sum=0)
 (b0:Fin r→K)(hf:f b0≠0):
 ∃j:Fin m,∃b:Fin r→K,f (flip (cols j) b)≠f b:=by
 classical
 by_cases he:∃j:Fin m,∃b:Fin r→K,f (flip (cols j) b)≠f b
 · exact he
 · exfalso
   have hi:∀j b,f (flip (cols j) b)=f b:=by
     intro j b
     by_cases h:f (flip (cols j) b)=f b
     · exact h
     · exact False.elim (he ⟨j,b,h⟩)
   have hmap:orbit.map (fun w=>f (flip (wordSyn cols w) b0))=
      orbit.map (fun _=>f b0):=by apply List.map_congr_left;intro w _;exact invariant_word cols f hi w b0
   have ht:=htrace b0
   rw[hmap] at ht
   by_cases hp:0<f b0
   · have h:=positive_const_sum orbit (f b0) hp ho;grind
   · have hn:f b0<0:=by grind
     have h:=negative_const_sum orbit (f b0) hn ho;grind
theorem every_shift_nonidentity {r:Nat}(s u:Fin r→Bool)(f:(Fin r→K)→K)(b0:Fin r→K)
 (h:f (flip u b0)≠f b0):
 ∃b:Fin r→K,f (flip s (flip u b))≠f (flip s b):=by
 refine ⟨flip s b0,?_⟩
 rw[flip_commute s u,flip_involution]
 exact h
theorem trace_uniform_syndrome_mismatch {m r:Nat}(cols:Fin m→Fin r→Bool)(f:(Fin r→K)→K)
 (orbit:List (List (Fin m)))(ho:orbit≠[])
 (htrace:∀b,(orbit.map (fun w=>f (flip (wordSyn cols w) b))).sum=0)
 (b0:Fin r→K)(hf:f b0≠0):
 ∃j:Fin m,∀s:Fin r→Bool,∃b:Fin r→K,f (flip (sxor s (cols j)) b)≠f (flip s b):=by
 obtain ⟨j,b,h⟩:=trace_forces_fixed_label cols f orbit ho htrace b0 hf
 refine ⟨j,?_⟩
 intro s
 obtain ⟨b',h'⟩:=every_shift_nonidentity s (cols j) f b h
 exact ⟨b',by rw[flip_xor];exact h'⟩
theorem invariant_word_on_domain {m r:Nat}(cols:Fin m→Fin r→Bool)(f:(Fin r→K)→K)
 (Good:(Fin r→K)→Prop)(hGood:∀s b,Good b→Good (flip s b))
 (hinv:∀j b,Good b→f (flip (cols j) b)=f b)(w:List (Fin m))(b:Fin r→K)(hb:Good b):
 f (flip (wordSyn cols w) b)=f b:=by
 induction w with
 |nil=>rw[wordSyn,flip_zero]
 |cons j w ih=>rw[wordSyn,flip_xor,hinv j _ (hGood _ _ hb),ih]
theorem trace_uniform_on_domain {m r:Nat}(cols:Fin m→Fin r→Bool)(f:(Fin r→K)→K)
 (Good:(Fin r→K)→Prop)(hGood:∀s b,Good b→Good (flip s b))
 (orbit:List (List (Fin m)))(ho:orbit≠[])
 (b0:Fin r→K)(hb0:Good b0)(hf:f b0≠0)
 (htrace:(orbit.map (fun w=>f (flip (wordSyn cols w) b0))).sum=0):
 ∃j:Fin m,∀s:Fin r→Bool,∃b:Fin r→K,Good b∧f (flip (sxor s (cols j)) b)≠f (flip s b):=by
 classical
 have hMismatch:∃j:Fin m,∃b:Fin r→K,Good b∧f (flip (cols j) b)≠f b:=by
   by_cases he:∃j:Fin m,∃b:Fin r→K,Good b∧f (flip (cols j) b)≠f b
   · exact he
   · exfalso
     have hi:∀j b,Good b→f (flip (cols j) b)=f b:=by
       intro j b hb
       by_cases h:f (flip (cols j) b)=f b
       · exact h
       · exact False.elim (he ⟨j,b,hb,h⟩)
     have hm:orbit.map (fun w=>f (flip (wordSyn cols w) b0))=orbit.map (fun _=>f b0):=by
       apply List.map_congr_left;intro w _;exact invariant_word_on_domain cols f Good hGood hi w b0 hb0
     rw[hm] at htrace
     by_cases hp:0<f b0
     · have h:=positive_const_sum orbit (f b0) hp ho;grind
     · have hn:f b0<0:=by grind
       have h:=negative_const_sum orbit (f b0) hn ho;grind
 obtain ⟨j,b,hb,h⟩:=hMismatch
 refine ⟨j,?_⟩
 intro s
 refine ⟨flip s b,hGood s b hb,?_⟩
 rw[flip_xor,flip_commute s (cols j),flip_involution]
 exact h

end ThermalTrace
#print axioms ThermalTrace.energy_flip
#print axioms ThermalTrace.positive_energy
#print axioms ThermalTrace.trace_forces_fixed_label
#print axioms ThermalTrace.trace_uniform_syndrome_mismatch

#print axioms ThermalTrace.trace_uniform_on_domain
