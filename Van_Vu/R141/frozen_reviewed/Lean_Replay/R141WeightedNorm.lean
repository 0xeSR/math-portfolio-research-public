import R141PolarMain
namespace R141WeightedNorm
open Lean.Grind R141Polar R141Packing R141Admissible R141L2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def energy {Ω:Type}(P:Volume Ω K)(w f:Ω→K):K:=P.I (fun x=>w x*(f x*f x))
def bilinear {Ω:Type}(P:Volume Ω K)(w f g:Ω→K):K:=P.I (fun x=>w x*(f x*g x))
theorem energy_nonnegative {Ω:Type}(P:Volume Ω K)(w f:Ω→K)(hw:P.valid w)(hf:P.valid f)(hn:∀x,0≤w x):
 0≤energy P w f:=by
 have h:=P.monotone (fun _=>0) _ (P.const 0) (P.mul _ _ hw (P.mul _ _ hf hf))
    (fun x=>OrderedRing.mul_nonneg (hn x) (sq_nonneg (f x)))
 rw[I_zero P] at h;exact h
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem energy_lin {Ω:Type}(P:Volume Ω K)(w f g:Ω→K)(hw:P.valid w)(hf:P.valid f)(hg:P.valid g)(a b:K):
 energy P w (fun x=>a*f x+b*g x)=a*a*energy P w f+2*a*b*bilinear P w f g+b*b*energy P w g:=by
 unfold energy bilinear
 have he:(fun x=>w x*((a*f x+b*g x)*(a*f x+b*g x)))=
   (fun x=>(a*a)*(w x*(f x*f x))+(2*a*b)*(w x*(f x*g x))+(b*b)*(w x*(g x*g x))):=by funext x;grind
 rw[he]
 have hff:=P.mul _ _ hw (P.mul _ _ hf hf)
 have hfg:=P.mul _ _ hw (P.mul _ _ hf hg)
 have hgg:=P.mul _ _ hw (P.mul _ _ hg hg)
 have h1:=P.scale (a*a) _ hff
 have h2:=P.scale (2*a*b) _ hfg
 have h3:=P.scale (b*b) _ hgg
 rw[P.linear_add _ _ (P.add _ _ h1 h2) h3,P.linear_add _ _ h1 h2,P.linear_scale _ _ hff,P.linear_scale _ _ hfg,P.linear_scale _ _ hgg]
theorem weighted_cauchy {Ω:Type}(P:Volume Ω K)(w f g:Ω→K)(hw:P.valid w)(hf:P.valid f)(hg:P.valid g)(hn:∀x,0≤w x):
 bilinear P w f g*bilinear P w f g≤energy P w f*energy P w g:=by
 let A:=energy P w f
 let B:=energy P w g
 let C:=bilinear P w f g
 have hA:0≤A:=energy_nonnegative P w f hw hf hn
 have hB:0≤B:=energy_nonnegative P w g hw hg hn
 have hpoly:∀a b:K,0≤a*a*A+2*a*b*C+b*b*B:=by
   intro a b
   have hv:=P.add _ _ (P.scale a f hf) (P.scale b g hg)
   have hh:=energy_nonnegative P w _ hw hv hn
   rw[energy_lin P w f g hw hf hg] at hh
   exact hh
 by_cases B0:B=0
 · have hC:C=0:=by
     by_cases hz:C=0
     · exact hz
     · have hp:=hpoly 1 (-(A+1)*(2*C)⁻¹)
       have he:(2*C)*(2*C)⁻¹=1:=Field.mul_inv_cancel (by grind)
       rw[B0] at hp
       have hex:1*1*A+2*1*(-(A+1)*(2*C)⁻¹)*C+(-(A+1)*(2*C)⁻¹)*(-(A+1)*(2*C)⁻¹)*0=-1:=by grind
       rw[hex] at hp;grind
   change C*C≤A*B;rw[B0,hC];grind
 · have h:=hpoly B (-C)
   have he:B*B*A+2*B*(-C)*C+(-C)*(-C)*B=B*(A*B-C*C):=by grind
   rw[he] at h
   have hp:0<B:=by grind
   have hh:=(Field.IsOrdered.mul_le_mul_iff_of_pos_left hp (a:=0) (b:=A*B-C*C)).1 (by grind)
   change C*C≤A*B;grind
theorem weighted_cross_upper {Ω:Type}(P:Volume Ω K)(w f g:Ω→K)(hw:P.valid w)(hf:P.valid f)(hg:P.valid g)(hn:∀x,0≤w x)
 (s t:K)(hs:0≤s)(ht:0≤t)(hfs:energy P w f≤s*s)(hgt:energy P w g≤t*t):
 bilinear P w f g≤s*t:=by
 have hB:=energy_nonnegative P w g hw hg hn
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hfs hB
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hgt (sq_nonneg s)
 unfold sq at h2
 have hh:=weighted_cauchy P w f g hw hf hg hn
 have he:(s*s)*(t*t)=(s*t)*(s*t):=by grind
 rw[he] at h2
 have hst:0≤s*t:=OrderedRing.mul_nonneg hs ht
 by_cases h:bilinear P w f g≤s*t
 · exact h
 · have hp:0<bilinear P w f g:=by grind
   have ha:=OrderedRing.mul_lt_mul_of_pos_left (show s*t<bilinear P w f g by grind) hp
   have hb:=OrderedRing.mul_le_mul_of_nonneg_right (show s*t≤bilinear P w f g by grind) hst
   have he:bilinear P w f g*(s*t)=(s*t)*bilinear P w f g:=by grind
   rw[he] at ha;grind
theorem weighted_triangle {Ω:Type}(P:Volume Ω K)(w f g:Ω→K)(hw:P.valid w)(hf:P.valid f)(hg:P.valid g)(hn:∀x,0≤w x)
 (s t:K)(hs:0≤s)(ht:0≤t)(hfs:energy P w f≤s*s)(hgt:energy P w g≤t*t):
 energy P w (fun x=>f x+g x)≤(s+t)*(s+t):=by
 have h:=energy_lin P w f g hw hf hg 1 1
 have he:(fun x=>(1:K)*f x+1*g x)=(fun x=>f x+g x):=by funext x;grind
 rw[he] at h
 have hh:=weighted_cross_upper P w f g hw hf hg hn s t hs ht hfs hgt
 grind
theorem weighted_sum_energy {Ω:Type}(P:Volume Ω K)(w:Ω→K)(hw:P.valid w)(hn:∀x,0≤w x)
 {n:Nat}(f:Fin n→Ω→K)(hf:∀i,P.valid (f i))(a:V (K:=K) n)(ha:∀i,0≤a i)
 (h:∀i,energy P w (f i)≤a i*a i):
 energy P w (fun ω=>sumV (fun i=>f i ω))≤sumV a*sumV a:=by
 induction n with
 | zero=>
   simp only[sumV,energy]
   have he:(fun ω=>w ω*((0:K)*0))=(fun _=>0):=by funext ω;grind
   rw[he,I_zero P];grind
 | succ n ih=>
   simp only[sumV]
   have hp:=ih (fun i=>f i.castSucc) (fun i=>hf i.castSucc) (fun i=>a i.castSucc)
      (fun i=>ha i.castSucc) (fun i=>h i.castSucc)
   have hv:=finite_sum_valid P.toDomain (fun i:Fin n=>f i.castSucc) (fun i=>hf i.castSucc)
   have hpos:0≤sumV (fun i:Fin n=>a i.castSucc):=by
     have hh:=sum_le (fun _:Fin n=>(0:K)) (fun i=>a i.castSucc) (fun i=>ha i.castSucc)
     rwa[sum_zero] at hh
   exact weighted_triangle P w _ _ hw hv (hf _) hn _ _ hpos (ha _) hp (h _)
theorem weighted_energy_domination {Ω:Type}(P:Volume Ω K)(w f g:Ω→K)(hw:P.valid w)(hf:P.valid f)(hg:P.valid g)
 (hn:∀x,0≤w x)(h:∀x,0≤f x∧f x≤g x):
 energy P w f≤energy P w g:=by
 apply P.monotone _ _ (P.mul _ _ hw (P.mul _ _ hf hf)) (P.mul _ _ hw (P.mul _ _ hg hg))
 intro x
 have hh:=h x
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hh.2 hh.1
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right hh.2 (show 0≤g x by grind)
 have h3:f x*g x=g x*f x:=by grind
 rw[h3] at h1
 exact OrderedRing.mul_le_mul_of_nonneg_left (show f x*f x≤g x*g x by grind) (hn x)
end R141WeightedNorm
#print axioms R141WeightedNorm.energy_nonnegative
#print axioms R141WeightedNorm.energy_lin
#print axioms R141WeightedNorm.weighted_cauchy
#print axioms R141WeightedNorm.weighted_cross_upper
#print axioms R141WeightedNorm.weighted_triangle
#print axioms R141WeightedNorm.weighted_sum_energy
#print axioms R141WeightedNorm.weighted_energy_domination
