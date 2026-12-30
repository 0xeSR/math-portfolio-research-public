import Std
namespace ThermalLagrange
open Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableEq K]
def wgt (x:K) : List K→K
 | []=>1
 |y::r=>(if y=x then 1 else (x-y)⁻¹)*wgt x r
def sumW (xs:List K):K:=(xs.map (fun x=>wgt x xs)).sum
theorem sum_scale {X:Type}(xs:List X)(f:X→K)(a:K):
 a*(xs.map f).sum=(xs.map (fun x=>a*f x)).sum:=by
 induction xs with
 |nil=>simp;grind
 |cons x r ih=>simp only[List.map_cons,List.sum_cons];grind
theorem sum_sub {X:Type}(xs:List X)(f g:X→K):
 (xs.map f).sum-(xs.map g).sum=(xs.map (fun x=>f x-g x)).sum:=by
 induction xs with
 |nil=>simp;grind
 |cons x r ih=>simp only[List.map_cons,List.sum_cons];grind
theorem head_a (a b:K)(r:List K)(h:a≠b):
 (b-a)*wgt a (a::b::r)= -wgt a (a::r):=by
 have hb:b≠a:=Ne.symm h
 simp only[wgt,if_neg hb]
 have hn:a-b≠0:=by grind
 grind
theorem head_b (a b:K)(r:List K)(h:a≠b):
 (b-a)*wgt b (a::b::r)= wgt b (b::r):=by
 simp only[wgt,if_neg h]
 have hn:b-a≠0:=by grind
 grind
theorem interior (a b x:K)(r:List K)(ha:x≠a)(hb:x≠b):
 (b-a)*wgt x (a::b::r)=wgt x (b::r)-wgt x (a::r):=by
 simp only[wgt,if_neg (Ne.symm ha),if_neg (Ne.symm hb)]
 have h1:x-a≠0:=by grind
 have h2:x-b≠0:=by grind
 have hi1:(x-a)*(x-a)⁻¹=1:=Field.mul_inv_cancel h1
 have hi2:(x-b)*(x-b)⁻¹=1:=Field.mul_inv_cancel h2
 grind
theorem divided_difference (a b:K)(r:List K)(hn:(a::b::r).Nodup):
 (b-a)*sumW (a::b::r)=sumW (b::r)-sumW (a::r):=by
 obtain ⟨ha,hnr⟩:=List.nodup_cons.mp hn
 obtain ⟨hb,_⟩:=List.nodup_cons.mp hnr
 have hab:a≠b:=fun h=>ha (by simp[h])
 have hA:=head_a a b r hab
 have hB:=head_b a b r hab
 have htail:(b-a)*(r.map (fun x=>wgt x (a::b::r))).sum=
   (r.map (fun x=>wgt x (b::r))).sum-(r.map (fun x=>wgt x (a::r))).sum:=by
   rw[sum_scale,sum_sub]
   apply congrArg List.sum
   apply List.map_congr_left
   intro x hx
   have hxa:x≠a:=fun he=>ha (he ▸ List.mem_cons_of_mem b hx)
   have hxb:x≠b:=fun he=>hb (he ▸ hx)
   exact interior a b x r hxa hxb
 unfold sumW
 simp only[List.map_cons,List.sum_cons]
 grind
theorem pair_sum_zero (a b:K)(h:a≠b):sumW [a,b]=0:=by
 have hn:(a::b::[]).Nodup:=by simp[h]
 have hd:=divided_difference a b [] hn
 have hs:sumW [a]=1:=by unfold sumW; simp[wgt];grind
 have ht:sumW [b]=1:=by unfold sumW;simp[wgt];grind
 rw[hs,ht] at hd
 have hN:b-a≠0:=by grind
 grind
theorem lagrange_zero_aux (N:Nat):∀xs:List K,xs.length≤N→xs.Nodup→2≤xs.length→sumW xs=0:=by
 induction N with
 |zero=>intro xs hLen _ hL;omega
 |succ N ih=>
   intro xs hLen hN hL
   cases xs with
   |nil=>simp at hL
   |cons a r=>
     cases r with
     |nil=>simp at hL
     |cons b r=>
       have hn:=List.nodup_cons.mp hN
       have hb:=List.nodup_cons.mp hn.2
       have hab:a≠b:=fun he=>hn.1 (by simp[he])
       cases r with
       |nil=>exact pair_sum_zero a b hab
       |cons c r=>
         have h1:(b::c::r).Nodup:=hn.2
         have h2:(a::c::r).Nodup:=List.nodup_cons.mpr ⟨fun ha=>hn.1 (List.mem_cons_of_mem b ha),hb.2⟩
         have hL1:2≤(b::c::r).length:=by simp
         have hL2:2≤(a::c::r).length:=by simp
         have hB1:(b::c::r).length≤N:=by simp only[List.length_cons] at *;omega
         have hB2:(a::c::r).length≤N:=by simp only[List.length_cons] at *;omega
         have H1:=ih (b::c::r) hB1 h1 hL1
         have H2:=ih (a::c::r) hB2 h2 hL2
         have he:=divided_difference a b (c::r) hN
         rw[H1,H2] at he
         have hN':b-a≠0:=by grind
         grind
theorem lagrange_zero (xs:List K)(hN:xs.Nodup)(hL:2≤xs.length):sumW xs=0:=
 lagrange_zero_aux xs.length xs (Nat.le_refl _) hN hL
end ThermalLagrange
#print axioms ThermalLagrange.divided_difference
#print axioms ThermalLagrange.lagrange_zero

