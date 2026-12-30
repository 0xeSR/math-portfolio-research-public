import ThermalModes
namespace ThermalGain
open ThermalModes Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLT K] [DecidableEq K]
def unmatched (ωmatch:K)(a:K→K)(ω:K):K:=if ω=ωmatch then 0 else a ω
theorem sum_le {X:Type}(xs:List X)(f g:X→K)(h:∀x,x∈xs→f x≤g x):
 (xs.map f).sum≤(xs.map g).sum:=by
 induction xs with
 |nil=>simp
 |cons a xs ih=>
   have h1:=h a List.mem_cons_self
   have h2:=ih (fun x hx=>h x (List.mem_cons_of_mem a hx))
   simp only[List.map_cons,List.sum_cons]
   grind
theorem sum_add {X:Type}(xs:List X)(f g:X→K):
 (xs.map (fun x=>f x+g x)).sum=(xs.map f).sum+(xs.map g).sum:=by
 induction xs with
 |nil=>simp;grind
 |cons a xs ih=>simp only[List.map_cons,List.sum_cons,ih];grind
theorem sum_scale {X:Type}(xs:List X)(a:K)(f:X→K):
 (xs.map (fun x=>a*f x)).sum=a*(xs.map f).sum:=by
 induction xs with
 |nil=>simp;grind
 |cons x xs ih=>simp only[List.map_cons,List.sum_cons,ih];grind
theorem gain_term_bound (γ x y:K)(hγ:0≤γ):γ*x*y≤(γ*x*x+γ*y*y)/2:=by
 have hs:0≤(x-y)*(x-y):=by
   by_cases h:0≤x-y
   · exact OrderedRing.mul_nonneg h h
   · have hh:0≤-(x-y):=by grind
     have h':0≤(-(x-y))*(-(x-y)):=OrderedRing.mul_nonneg hh hh
     grind
 have h:=OrderedRing.mul_nonneg hγ hs
 grind
theorem weighted_product_bound (ws:List K)(γ a b:K→K)(hγ:∀w,0≤γ w)(B:K)
 (ha:((ws.map (fun w=>γ w*a w*a w)).sum)≤B)
 (hb:((ws.map (fun w=>γ w*b w*b w)).sum)≤B):
 ((ws.map (fun w=>γ w*a w*b w)).sum)≤B:=by
 have h:=sum_le ws (fun w=>γ w*a w*b w)
    (fun w=>(1/2)*(γ w*a w*a w+γ w*b w*b w)) (fun w hw=>by have H:=gain_term_bound (γ w) (a w) (b w) (hγ w);grind)
 rw[sum_scale,sum_add] at h
 grind
theorem gain_unmatched {S:Type}(E:S→K)(lam:S→Bool→K)(g h:K)(T:S→S)
 (hC:closeBands E lam h)(hE:separated E g)(hg:4*h<g)(hF:∀s,split lam (T s)≠split lam s)
 (s:S)(p q:Bool)(hp:p≠q)(a b:K→K)
 (ha:∀w,a w≠0→∃u,freq lam s u p=w)(hb:∀w,b w≠0→∃v,freq lam s v q=w)(w:K):
 a w*b w=unmatched (freq lam s (T s) p) a w*unmatched (freq lam s (T s) q) b w:=by
 by_cases hA:a w=0
 · simp[unmatched,hA];grind
 · by_cases hB:b w=0
   · simp[unmatched,hB];grind
   · obtain ⟨u,hu⟩:=ha w hA
     obtain ⟨v,hv⟩:=hb w hB
     have hh:=no_common_matched E lam g h T hC hE hg hF s u v p q hp (hu.trans hv.symm)
     have h1:w≠freq lam s (T s) p:=by
       intro he
       exact hh.1 (matched_unmatched_excluded E lam g h hC hE hg s u (T s) p p (hu.trans he))
     have h2:w≠freq lam s (T s) q:=by
       intro he
       exact hh.2 (matched_unmatched_excluded E lam g h hC hE hg s v (T s) q q (hv.trans he))
     simp[unmatched,h1,h2]
theorem physical_gain_bound {S:Type}(E:S→K)(lam:S→Bool→K)(g h:K)(T:S→S)
 (hC:closeBands E lam h)(hE:separated E g)(hg:4*h<g)(hF:∀s,split lam (T s)≠split lam s)
 (s:S)(p q:Bool)(hp:p≠q)(ws:List K)(γ a b:K→K)(hγ:∀w,0≤γ w)
 (ha:∀w,a w≠0→∃u,freq lam s u p=w)(hb:∀w,b w≠0→∃v,freq lam s v q=w)
 (B:K)
 (hA:((ws.map (fun w=>γ w*(unmatched (freq lam s (T s) p) a w)*(unmatched (freq lam s (T s) p) a w))).sum)≤B)
 (hB:((ws.map (fun w=>γ w*(unmatched (freq lam s (T s) q) b w)*(unmatched (freq lam s (T s) q) b w))).sum)≤B):
 ((ws.map (fun w=>γ w*a w*b w)).sum)≤B:=by
 have he:ws.map (fun w=>γ w*a w*b w)=ws.map (fun w=>γ w*(unmatched (freq lam s (T s) p) a w)*(unmatched (freq lam s (T s) q) b w)):=by
   apply List.map_congr_left
   intro w _
   have h:=gain_unmatched E lam g h T hC hE hg hF s p q hp a b ha hb w
   grind
 rw[he]
 exact weighted_product_bound ws γ _ _ hγ B hA hB
end ThermalGain
#print axioms ThermalGain.gain_unmatched
#print axioms ThermalGain.physical_gain_bound

