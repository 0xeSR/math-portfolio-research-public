import BandCurvature
namespace BandVariance
open Lean.Grind BandCurvature
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
structure Atom (K:Type) where
 w:K
 x:K
def mass : List (Atom K)→K
 | []=>0
 | a::l=>a.w+mass l
def moment : List (Atom K)→K
 | []=>0
 | a::l=>a.w*a.x+moment l
def second : List (Atom K)→K
 | []=>0
 | a::l=>a.w*a.x*a.x+second l
def center (m:K):List (Atom K)→K
 | []=>0
 | a::l=>a.w*(a.x-m)*(a.x-m)+center m l
def variance (l:List (Atom K)):K:=second l-moment l*moment l
theorem center_identity (m:K)(l:List (Atom K)):
 center m l=second l-2*m*moment l+m*m*mass l:=by
 induction l with
 | nil=>simp[center,second,moment,mass];grind
 | cons a l ih=>simp only[center,second,moment,mass,ih];grind
theorem mass_nonneg (l:List (Atom K))(h:∀a∈l,0≤a.w):0≤mass l:=by
 induction l with
 | nil=>simp[mass]
 | cons a l ih=>
   have ha:=h a (by simp)
   have h2:=ih (by intro b hb;exact h b (by simp[hb]))
   simp only[mass];grind
theorem center_nonneg (m:K)(l:List (Atom K))(h:∀a∈l,0≤a.w):0≤center m l:=by
 induction l with
 | nil=>simp[center]
 | cons a l ih=>
   have ha:=h a (by simp)
   have hx:=sq_nonneg (a.x-m)
   have h1:=OrderedRing.mul_nonneg ha hx
   have h2:=ih (by intro b hb;exact h b (by simp[hb]))
   simp only[center]
   grind
theorem second_nonneg (l:List (Atom K))(h:∀a∈l,0≤a.w):0≤second l:=by
 have hz:=center_nonneg 0 l h
 rw[center_identity] at hz
 grind
theorem center_upper (m:K)(l:List (Atom K))(h:∀a∈l,0≤a.w):
 center m l≤2*second l+2*m*m*mass l:=by
 induction l with
 | nil=>simp[center,second,mass];grind
 | cons a l ih=>
   have ha:=h a (by simp)
   have hh:=sq_nonneg (a.x+m)
   have h1:(a.x-m)*(a.x-m)≤2*a.x*a.x+2*m*m:=by grind
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 ha
   have h3:=ih (by intro b hb;exact h b (by simp[hb]))
   simp only[center,second,mass]
   grind
theorem mass_append (a b:List (Atom K)):mass (a++b)=mass a+mass b:=by
 induction a with
 | nil=>simp[mass];grind
 | cons x a ih=>simp only[List.cons_append,mass,ih];grind
theorem second_append (a b:List (Atom K)):second (a++b)=second a+second b:=by
 induction a with
 | nil=>simp[second];grind
 | cons x a ih=>simp only[List.cons_append,second,ih];grind
theorem center_append (m:K)(a b:List (Atom K)):center m (a++b)=center m a+center m b:=by
 induction a with
 | nil=>simp[center];grind
 | cons x a ih=>simp only[List.cons_append,center,ih];grind
theorem variance_le_center (m:K)(l:List (Atom K))(hm:mass l=1):
 variance l≤center m l:=by
 have h:=sq_nonneg (m-moment l)
 rw[center_identity,hm]
 unfold variance
 grind
theorem variance_clip (g b:List (Atom K))(m U:K)
 (hg:∀a∈g,0≤a.w)(hb:∀a∈b,0≤a.w)
 (hn:mass (g++b)=1)(hgood:2*mass b≤1)
 (hme:moment g=m*mass g)(hU:0≤U)(hbl:center m g≤U*mass g):
 variance (g++b)≤U+2*second b+4*mass b*second (g++b):=by
 have hgm:=mass_nonneg g hg
 have hbm:=mass_nonneg b hb
 have htot:=mass_append g b
 have hg1:mass g≤1:=by grind
 have hhalf:1≤2*mass g:=by grind
 have hm2:=sq_nonneg m
 have hmbar:=center_nonneg m g hg
 rw[center_identity,hme] at hmbar
 have hms:m*m*mass g≤second g:=by grind
 have hlow:=OrderedRing.mul_le_mul_of_nonneg_right hhalf hm2
 have hms2:m*m≤2*second g:=by grind
 have hsb:=second_nonneg b hb
 have hsa:=second_append g b
 have hmst:m*m≤2*second (g++b):=by grind
 have hp:=OrderedRing.mul_le_mul_of_nonneg_left hmst (show 0≤2*mass b by grind)
 have hgu:=OrderedRing.mul_le_mul_of_nonneg_left hg1 hU
 have hbu:=center_upper m b hb
 have hcv:=variance_le_center m (g++b) hn
 rw[center_append] at hcv
 grind
theorem variance_large_bad (g b:List (Atom K))(hp:1≤2*mass b)
 (h:∀a∈g++b,0≤a.w):
 variance (g++b)≤2*mass b*second (g++b):=by
 have hpos:=second_nonneg (g++b) h
 have hm:=sq_nonneg (moment (g++b))
 have ht:=OrderedRing.mul_le_mul_of_nonneg_right hp hpos
 unfold variance
 grind
#print axioms BandVariance.variance_clip
#print axioms BandVariance.variance_large_bad
end BandVariance
