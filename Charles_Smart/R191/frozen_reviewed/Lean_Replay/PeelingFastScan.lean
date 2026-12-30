import Std
namespace PeelingFastScan
open Lean.Grind
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
structure Strip (K:Type) [LE K] [LT K] [Zero K] where
 lo:K
 hi:K
 cost:K
 width:lo<hi
 cost_nonneg:0≤cost
noncomputable def minK (a b:K):K:=@ite K (a≤b) (Classical.propDecidable _) a b
theorem min_bounds (a b:K):minK a b≤a∧minK a b≤b:=by unfold minK;split <;> grind
omit [Field K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem min_lower (a b c:K)(ha:c≤a)(hb:c≤b):c≤minK a b:=by unfold minK;split <;> grind
def useful (bot top:K)(s:Strip K):Prop:=s.lo<top∧bot<s.hi
noncomputable def front (top:K)(s:Strip K):K:=minK top s.hi

theorem front_max (bot top:K)(xs:List (Strip K))(hex:∃s∈xs,useful bot top s):
 ∃s∈xs,useful bot top s∧∀t∈xs,useful bot top t→front top t≤front top s:=by
 classical
 induction xs with
 | nil => simp at hex
 | cons a xs ih =>
   by_cases he:∃s∈xs,useful bot top s
   · obtain ⟨s,hs,hu,hbest⟩:=ih he
     by_cases ha:useful bot top a
     · by_cases h:front top s≤front top a
       · refine ⟨a,by simp,ha,?_⟩
         intro t ht htu
         rcases List.mem_cons.mp ht with heq|hh
         · subst t;grind
         · exact Std.le_trans (hbest t hh htu) h
       · refine ⟨s,by simp [hs],hu,?_⟩
         intro t ht htu
         rcases List.mem_cons.mp ht with heq|hh
         · subst t;grind
         · exact hbest t hh htu
     · refine ⟨s,by simp [hs],hu,?_⟩
       intro t ht htu
       rcases List.mem_cons.mp ht with eq|hh
       · subst t;contradiction
       · exact hbest t hh htu
   · have ha:useful bot top a:=by
       obtain ⟨s,hs,hu⟩:=hex
       rcases List.mem_cons.mp hs with h|h
       · subst s;exact hu
       · exact False.elim (he ⟨s,h,hu⟩)
     refine ⟨a,by simp,ha,?_⟩
     intro t ht htu
     rcases List.mem_cons.mp ht with eq|hh
     · subst t;grind
     · exact False.elim (he ⟨t,hh,htu⟩)

def charge : List (Strip K)→K
 | []=>0
 | s::xs=>s.cost+charge xs
theorem charge_nonneg (xs:List (Strip K)):0≤charge xs:=by
 induction xs with
 | nil => simp [charge]
 | cons a xs ih => have ha:=a.cost_nonneg;rw[charge];grind
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem charge_append (xs ys:List (Strip K)):charge (xs++ys)=charge xs+charge ys:=by
 induction xs with
 | nil => simp [charge];grind
 | cons a xs ih => simp only [List.cons_append,charge,ih];grind

def GapLaw (cap:K→K)(bot top:K)(xs:List (Strip K)):Prop:=
 ∀a b,bot≤a→a≤b→b≤top→
 (∀s∈xs,∀z,a<z→z<b→¬(s.lo<z∧z<s.hi))→cap a=cap b

theorem finite_strip_scan (cap:K→K)(hMono:∀x y,x≤y→cap y≤cap x)
 (xs:List (Strip K))(bot top:K)(ht:bot≤top)
 (hDrop:∀s∈xs,cap s.lo-cap s.hi≤s.cost)
 (hGap:GapLaw cap bot top xs):
 cap bot-cap top≤charge xs:=by
 classical
 generalize hn:xs.length=N
 induction N using Nat.strongRecOn generalizing xs bot top with
 | ind N ih =>
   by_cases hExists:∃s∈xs,useful bot top s
   · obtain ⟨s,hs,hUseful,hBest⟩:=front_max bot top xs hExists
     let b:=front top s
     have hbTop:b≤top:=(min_bounds _ _).1
     have hbHi:b≤s.hi:=(min_bounds _ _).2
     have hbBot:bot≤b:=min_lower _ _ _ ht (by have:=hUseful.2;grind)
     have hLo:s.lo<b:=by
       have h1:=hUseful.1
       have h2:=s.width
       unfold b front minK
       split <;> grind
     have hEq:cap b=cap top:=by
       apply hGap b top hbBot hbTop (by grind)
       intro t ht' z hz1 hz2 hIn
       have hu:useful bot top t:=⟨by grind,by grind⟩
       have hh:=hBest t ht' hu
       have hf:z≤front top t:=min_lower _ _ _ (by grind) (by grind)
       change _≤b at hh
       grind
     have hd:=hDrop s hs
     have hMon:=hMono b s.hi hbHi
     have hCost:cap s.lo-cap top≤s.cost:=by grind
     obtain ⟨pre,post,hDecomp⟩:=List.mem_iff_append.mp hs
     let ys:=pre++post
     have hlen:ys.length<N:=by
       have hh:=congrArg List.length hDecomp
       simp only [List.length_append,List.length_cons] at hh
       unfold ys;simp only [List.length_append];omega
     have hCharge:charge xs=s.cost+charge ys:=by
       rw[hDecomp,charge_append,charge]
       unfold ys;rw[charge_append];grind
     by_cases hEnd:s.lo≤bot
     · have h1:=hMono s.lo bot hEnd
       have h2:=charge_nonneg ys
       grind
     · have hb:bot≤s.lo:=by grind
       have hSub:∀t∈ys,t∈xs:=by
         intro t ht'
         rw[hDecomp]
         unfold ys at ht'
         simp only [List.mem_append,List.mem_cons] at ht' ⊢
         rcases ht' with hpre|hpost
         · exact Or.inl hpre
         · exact Or.inr (Or.inr hpost)
       have hGap':GapLaw cap bot s.lo ys:=by
         intro a c ha hac hc hNone
         apply hGap a c ha hac (by grind)
         intro t ht' z hz1 hz2
         rw[hDecomp] at ht'
         simp only [List.mem_append,List.mem_cons] at ht'
         rcases ht' with hpre|eq|hpost
         · exact hNone t (List.mem_append.mpr (Or.inl hpre)) z hz1 hz2
         · subst t;intro hh;grind
         · exact hNone t (List.mem_append.mpr (Or.inr hpost)) z hz1 hz2
       have hrec:=ih ys.length hlen ys bot s.lo hb
         (fun t ht'=>hDrop t (hSub t ht')) hGap' rfl
       grind
   · have he:cap bot=cap top:=by
       apply hGap bot top (by grind) ht (by grind)
       intro s hs z hz1 hz2 hIn
       exact hExists ⟨s,hs,⟨by grind,by grind⟩⟩
     have hC:=charge_nonneg xs
     grind
end PeelingFastScan

#print axioms PeelingFastScan.finite_strip_scan

