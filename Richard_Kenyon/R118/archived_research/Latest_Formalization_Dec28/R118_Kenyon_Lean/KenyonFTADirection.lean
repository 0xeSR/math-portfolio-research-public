import KenyonPositiveComplexClass
namespace KenyonFTADirection
open Lean.Grind SmartRealCompactness KenyonComplexCompact KenyonRootLinearization
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def normSq (c:Coords K F)(z:F):K:=c.re z*c.re z+c.im z*c.im z
theorem normSq_nonneg (c:Coords K F)(z:F):0≤normSq c z:=by
 have h1:=sq_nonnegative (c.re z)
 have h2:=sq_nonnegative (c.im z)
 unfold normSq
 grind
theorem normSq_pos (c:Coords K F)(z:F)(hz:z≠0):0<normSq c z:=by
 by_cases hr:c.re z=0
 · have hi:c.im z≠0:=by intro he;apply hz;exact coord_ext c z 0 (hr.trans c.zero_re.symm) (he.trans c.zero_im.symm)
   have h:=sq_pos (c.im z) hi
   unfold normSq
   rw[hr]
   grind
 · have h:=sq_pos (c.re z) hr
   have h2:=sq_nonnegative (c.im z)
   unfold normSq
   grind
theorem normSq_mul (c:Coords K F)(z w:F):normSq c (z*w)=normSq c z*normSq c w:=by
 unfold normSq
 rw[c.mul_re,c.mul_im]
 grind
theorem normSq_one (c:Coords K F):normSq c 1=1:=by unfold normSq;rw[c.one_re,c.one_im];grind
theorem normSq_zero (c:Coords K F):normSq c 0=0:=by unfold normSq;rw[c.zero_re,c.zero_im];grind
theorem re_neg (c:Coords K F)(z:F):c.re (-z)= -c.re z:=by
 have he:z+(-z)=0:=by grind
 have hh:=congrArg c.re he
 rw[c.add_re,c.zero_re] at hh
 grind
theorem im_neg (c:Coords K F)(z:F):c.im (-z)= -c.im z:=by
 have he:z+(-z)=0:=by grind
 have hh:=congrArg c.im he
 rw[c.add_im,c.zero_im] at hh
 grind
theorem norm_radius_bounds (a b r:K)(hr:0≤r)(hs:r*r=a*a+b*b): -r≤a∧a≤r:=by
 have hB:=sq_nonnegative b
 constructor
 · by_cases h: -r≤a
   · exact h
   · exfalso
     have h1:0< -a-r:=by grind
     have h2:0< -a+r:=by grind
     have h3:=OrderedRing.mul_pos h1 h2
     grind
 · by_cases h:a≤r
   · exact h
   · exfalso
     have h1:0<a-r:=by grind
     have h2:0<a+r:=by grind
     have h3:=OrderedRing.mul_pos h1 h2
     grind
theorem complex_square_root (sup:SupExists (K:=K))(c:Coords K F)(z:F):∃w:F,w*w=z:=by
 let a:=c.re z
 let b:=c.im z
 let r:=sroot sup (a*a+b*b)
 have hN:0≤a*a+b*b:=by have h1:=sq_nonnegative a;have h2:=sq_nonnegative b;grind
 obtain ⟨hr,hr2⟩:=sroot_spec sup (a*a+b*b) hN
 change 0≤r at hr
 change r*r=a*a+b*b at hr2
 have ha:=norm_radius_bounds a b r hr hr2
 by_cases hpos:0<r+a
 · let x:=sroot sup ((r+a)/2)
   let y:=b/(2*x)
   have hx:0<x:=by
     apply sroot_pos
     grind
   obtain ⟨hx0,hx2⟩:=sroot_spec sup ((r+a)/2) (by grind)
   change x*x=(r+a)/2 at hx2
   have hden:2*x≠0:=by grind
   have hy:y*(2*x)=b:=by unfold y;grind
   have hsq:4*(x*x)*(y*y)=b*b:=by
     have hh:=congrArg (fun q=>q*q) hy
     grind
   have hrel:4*(x*x)*((r-a)/2)=b*b:=by grind
   have hX:4*(x*x)≠0:=by grind
   have hy2:y*y=(r-a)/2:=by grind
   refine ⟨c.ofParts x y,?_⟩
   apply coord_ext c
   · rw[c.mul_re,c.re_mk,c.im_mk]
     change x*x-y*y=a
     grind
   · rw[c.mul_im,c.re_mk,c.im_mk]
     change x*y+y*x=b
     grind
 · have hzero:r+a=0:=by grind
   have hb:b=0:=by grind
   let y:=sroot sup (-a)
   obtain ⟨hy,hy2⟩:=sroot_spec sup (-a) (by grind)
   change y*y= -a at hy2
   refine ⟨c.ofParts 0 y,?_⟩
   apply coord_ext c
   · rw[c.mul_re,c.re_mk,c.im_mk]
     change 0*0-y*y=a
     grind
   · rw[c.mul_im,c.re_mk,c.im_mk]
     change 0*y+y*0=b
     grind
def unitI (c:Coords K F):F:=c.ofParts 0 1
theorem I_re (c:Coords K F):c.re (unitI c)=0:=c.re_mk _ _
theorem I_im (c:Coords K F):c.im (unitI c)=1:=c.im_mk _ _
theorem I_square (c:Coords K F):unitI c*unitI c= -1:=by
 apply coord_ext c
 · rw[c.mul_re,I_re,I_im,re_neg,c.one_re]
   grind
 · rw[c.mul_im,I_re,I_im,im_neg,c.one_im]
   grind
theorem pow_double (x:F)(n:Nat):x^(n+n)=(x*x)^n:=by
 induction n with
 |zero=>rw[Nat.zero_add,Semiring.pow_zero,Semiring.pow_zero]
 |succ n ih=>
   have he:n+1+(n+1)=(n+n)+2:=by omega
   have h2:x^2=x*x:=by rw[show 2=1+1 by decide,Semiring.pow_add,Semiring.pow_one]
   rw[he,Semiring.pow_add,ih,h2,Semiring.pow_succ]
theorem one_pow (n:Nat):(1:F)^n=1:=by
 induction n with
 |zero=>rw[Semiring.pow_zero]
 |succ n ih=>rw[Semiring.pow_succ,ih];grind
theorem minus_one_pow_cases (n:Nat):(-1:F)^n=1∨(-1:F)^n= -1:=by
 induction n with
 |zero=>left;rw[Semiring.pow_zero]
 |succ n ih=>
   rw[Semiring.pow_succ]
   rcases ih with he|he
   · right;rw[he];grind
   · left;rw[he];grind
theorem odd_minus_one (n:Nat):(-1:F)^(n+n+1)= -1:=by
 rw[Semiring.pow_succ,pow_double]
 have he:(-1:F)*(-1)=1:=by grind
 rw[he,one_pow]
 grind
theorem odd_I_cases (c:Coords K F)(n:Nat):
 (unitI c)^(n+n+1)=unitI c∨(unitI c)^(n+n+1)= -unitI c:=by
 rw[Semiring.pow_succ,pow_double,I_square]
 rcases minus_one_pow_cases (F:=F) n with h|h
 · left;rw[h];grind
 · right;rw[h];grind
theorem odd_negI (c:Coords K F)(n:Nat):
 (-unitI c)^(n+n+1)= -(unitI c)^(n+n+1):=by
 rw[Semiring.pow_succ,Semiring.pow_succ,pow_double,pow_double]
 have he:(-unitI c)*(-unitI c)=unitI c*unitI c:=by grind
 rw[he]
 grind
theorem odd_negative_direction (c:Coords K F)(a:F)(ha:a≠0)(n:Nat):
 ∃w:F,c.re (a*w^(n+n+1))<0:=by
 by_cases hr:c.re a<0
 · refine ⟨1,?_⟩
   rw[one_pow]
   have he:a*1=a:=by grind
   rwa[he]
 · by_cases hp:0<c.re a
   · refine ⟨-1,?_⟩
     rw[odd_minus_one]
     have he:a*(-1)= -a:=by grind
     rw[he,re_neg]
     grind
   · have hz:c.re a=0:=by grind
     have hi:c.im a≠0:=by
       intro he
       apply ha
       exact coord_ext c a 0 (hz.trans c.zero_re.symm) (he.trans c.zero_im.symm)
     let w:=unitI c
     have hR:c.re (a*w^(n+n+1))≠0:=by
       rcases odd_I_cases c n with H|H
       · unfold w
         rw[H,c.mul_re,I_re,I_im]
         grind
       · unfold w
         rw[H,c.mul_re,re_neg,im_neg,I_re,I_im]
         grind
     by_cases h:c.re (a*w^(n+n+1))<0
     · exact ⟨w,h⟩
     · refine ⟨-w,?_⟩
       unfold w at *
       rw[odd_negI]
       have he:a*(-(unitI c)^(n+n+1))= -(a*(unitI c)^(n+n+1)):=by grind
       rw[he,re_neg]
       grind
theorem negative_direction (sup:SupExists (K:=K))(c:Coords K F)(a:F)(ha:a≠0)(n:Nat)(hn:0<n):
 ∃w:F,c.re (a*w^n)<0:=by
 induction n using Nat.strongRecOn with
 |ind n ih=>
   let k:=n/2
   have h:n=k+k∨n=k+k+1:=by unfold k;omega
   rcases h with he|he
   · have hk:0<k:=by omega
     have hkn:k<n:=by omega
     obtain ⟨v,hv⟩:=ih k hkn hk
     obtain ⟨w,hw⟩:=complex_square_root sup c v
     refine ⟨w,?_⟩
     rw[he,pow_double,hw]
     exact hv
   · rw[he]
     exact odd_negative_direction c a ha k
end KenyonFTADirection
#print axioms KenyonFTADirection.complex_square_root
#print axioms KenyonFTADirection.negative_direction

