import KenyonFTAExpansion
namespace KenyonFTADescent
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability KenyonPolynomialBridge KenyonComplexCompact KenyonComplexEmbedding KenyonFTADirection KenyonFTAMinimum KenyonFTAExpansion R118RootCount
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem cconv_evalList (c:Coords K F)(rs:List F)(xs:Nat→F)(x:F)(h:CConv c xs x):
 CConv c (fun k=>evalList (xs k) rs) (evalList x rs):=by
 induction rs with
 |nil=>exact cconv_const c 0
 |cons a rs ih=>
   exact cconv_add c _ _ _ _ (cconv_const c a) (cconv_mul c _ _ _ _ h ih)
theorem cconv_embed_zero (c:Coords K F)(ts:Nat→K)(h:Conv ts 0):
 CConv c (fun k=>embed c (ts k)) 0:=by
 refine ⟨?_,?_⟩
 · rw[c.zero_re]
   change Conv (fun k=>c.re (c.ofParts (ts k) 0)) 0
   simpa only[c.re_mk] using h
 · rw[c.zero_im]
   change Conv (fun k=>c.im (c.ofParts (ts k) 0)) 0
   have he:(fun k=>c.im (c.ofParts (ts k) 0))=(fun _=>0):=funext (fun k=>c.im_mk _ _)
   rw[he]
   exact conv_const _
theorem re_embed_mul (c:Coords K F)(t:K)(z:F):c.re (embed c t*z)=t*c.re z:=by
 unfold embed
 rw[c.mul_re,c.re_mk,c.im_mk]
 grind
theorem im_embed_mul (c:Coords K F)(t:K)(z:F):c.im (embed c t*z)=t*c.im z:=by
 unfold embed
 rw[c.mul_im,c.re_mk,c.im_mk]
 grind
theorem normSq_one_plus_embed (c:Coords K F)(t:K)(z:F):
 normSq c (1+embed c t*z)=1+t*(2*c.re z+t*normSq c z):=by
 unfold normSq
 rw[c.add_re,c.add_im,c.one_re,c.one_im,re_embed_mul,im_embed_mul]
 grind
theorem mul_pow (a b:F)(n:Nat):(a*b)^n=a^n*b^n:=by
 induction n with
 |zero=>rw[Semiring.pow_zero,Semiring.pow_zero,Semiring.pow_zero];grind
 |succ n ih=>rw[Semiring.pow_succ,ih,Semiring.pow_succ,Semiring.pow_succ];grind
theorem pow_posK (t:K)(ht:0<t)(n:Nat):0<t^n:=by
 induction n with
 |zero=>rw[Semiring.pow_zero];grind
 |succ n ih=>rw[Semiring.pow_succ];exact OrderedRing.mul_pos ih ht
theorem conv_negative (f:Nat→K)(a:K)(ha:a<0)(h:Conv f a):∃N:Nat,∀k,N≤k→f k<0:=by
 obtain ⟨N,hN⟩:=h (-a/2) (by grind)
 refine ⟨N,?_⟩
 intro k hk
 have hh:=hN k hk
 unfold Bound at hh
 grind
theorem polynomial_decrease (sup:SupExists (K:=K))(c:Coords K F)(n:Nat)(hn:0<n)
 (p:V (K:=F) (n+1))(hLead:p (Fin.last n)≠0)(z:F)(hz:evalP n p z≠0):
 ∃x:F,normSq c (evalP n p x)<normSq c (evalP n p z):=by
 obtain ⟨d,hd,a,tail,ha,hTaylor⟩:=translated_first_nonzero n hn p hLead z
 let b:=evalP n p z
 have hb:b≠0:=hz
 have hbinv:b*b⁻¹=1:=Field.mul_inv_cancel hb
 have ha':a*b⁻¹≠0:=by grind
 obtain ⟨w,hW⟩:=negative_direction sup c (a*b⁻¹) ha' d hd
 obtain ⟨ts,ht,hT⟩:=positive_null_from_sup sup
 let us:Nat→F:=fun k=>embed c (ts k)
 let xs:Nat→F:=fun k=>us k*w
 let As:Nat→F:=fun k=>(a+xs k*evalList (xs k) tail)*b⁻¹*w^d
 let A:F:=a*b⁻¹*w^d
 have hC:CConv c us 0:=cconv_embed_zero c _ hT
 have hx:CConv c xs 0:=by
   have H:=cconv_mul c _ _ _ _ hC (cconv_const c w)
   have he:(0:F)*w=0:=by grind
   rw[he] at H
   exact H
 have hTail:=cconv_evalList c tail xs 0 hx
 have hS:=cconv_add c _ _ _ _ (cconv_const c a) (cconv_mul c _ _ _ _ hx hTail)
 have hS':CConv c (fun k=>a+xs k*evalList (xs k) tail) a:=by
   have he:a+0*evalList 0 tail=a:=by grind
   rw[he] at hS
   exact hS
 have hA:CConv c As A:=cconv_mul c _ _ _ _ (cconv_mul c _ _ _ _ hS' (cconv_const c b⁻¹)) (cconv_const c (w^d))
 have hAneg:c.re A<0:=hW
 have hPow:=conv_pow ts 0 hT d
 have h0:(0:K)^d=0:=pow_zero_pos d hd
 rw[h0] at hPow
 let E:Nat→K:=fun k=>2*c.re (As k)+(ts k)^d*normSq c (As k)
 have hE:Conv E (2*c.re A):=by
   have hh:=conv_add _ _ _ _ (conv_mul _ _ _ _ (conv_const (2:K)) hA.1)
      (conv_mul _ _ _ _ hPow (normSq_conv c _ _ hA))
   have he:2*c.re A+0*normSq c A=2*c.re A:=by grind
   rw[he] at hh
   exact hh
 obtain ⟨N,hN⟩:=conv_negative E (2*c.re A) (by grind) hE
 let τ:=ts N^d
 have hτ:0<τ:=pow_posK _ (ht N) _
 have hEN:E N<0:=hN N (by omega)
 have hSmall:normSq c (1+embed c τ*As N)<1:=by
   rw[normSq_one_plus_embed]
   change 1+τ*E N<1
   have h:=OrderedRing.mul_pos hτ (show 0< -(E N) by grind)
   grind
 have hXpow:(xs N)^d=embed c τ*w^d:=by
   unfold xs us τ
   rw[mul_pow,←inclusion_pow _ (embedding c)]
 have hEq:evalP n p (z+xs N)=b*(1+embed c τ*As N):=by
   rw[hTaylor (xs N),hXpow]
   unfold As
   change b+(embed c τ*w^d)*(a+xs N*evalList (xs N) tail)=
      b*(1+embed c τ*((a+xs N*evalList (xs N) tail)*b⁻¹*w^d))
   grind
 refine ⟨z+xs N,?_⟩
 rw[hEq,normSq_mul]
 have hbpos:=normSq_pos c b hb
 have H:=OrderedRing.mul_lt_mul_of_pos_left hSmall hbpos
 grind
theorem polynomial_root_exists (sup:SupExists (K:=K))(c:Coords K F)(n:Nat)(hn:0<n)
 (p:V (K:=F) (n+1))(hLead:p (Fin.last n)≠0):∃x:F,evalP n p x=0:=by
 obtain ⟨z,hMin⟩:=polynomial_minimum sup c n hn p hLead
 by_cases hz:evalP n p z=0
 · exact ⟨z,hz⟩
 · exfalso
   obtain ⟨x,hx⟩:=polynomial_decrease sup c n hn p hLead z hz
   have hh:=hMin x
   grind
end KenyonFTADescent
#print axioms KenyonFTADescent.polynomial_decrease
#print axioms KenyonFTADescent.polynomial_root_exists

