import Std
namespace R141Admissible
open Lean.Grind
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
structure Domain (Ω:Type)(K:Type)[Field K] where
 valid:(Ω→K)→Prop
 const:∀a,valid (fun _=>a)
 add:∀f g,valid f→valid g→valid (fun x=>f x+g x)
 scale:∀a f,valid f→valid (fun x=>a*f x)
 mul:∀f g,valid f→valid g→valid (fun x=>f x*g x)
structure Expectation (Ω:Type)(K:Type)[Field K][LE K] extends Domain Ω K where
 E:(Ω→K)→K
 linear_add:∀f g,valid f→valid g→E (fun x=>f x+g x)=E f+E g
 linear_scale:∀a f,valid f→E (fun x=>a*f x)=a*E f
 monotone:∀f g,valid f→valid g→(∀x,f x≤g x)→E f≤E g
 norm:E (fun _=>1)=1
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem domain_sub {Ω:Type}(P:Domain Ω K)(f g:Ω→K)(hf:P.valid f)(hg:P.valid g):
 P.valid (fun x=>f x-g x):=by
 have h:=P.add f (fun x=>-1*g x) hf (P.scale (-1) g hg)
 have he:(fun x=>f x+(-1)*g x)=(fun x=>f x-g x):=by funext x;grind
 rwa[he] at h
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem E_const {Ω:Type}(P:Expectation Ω K)(a:K):P.E (fun _=>a)=a:=by
 have hh:=P.linear_scale a (fun _=>1) (P.const 1)
 have he:(fun _:Ω=>a*(1:K))=fun _=>a:=by funext x;grind
 rw[he,P.norm] at hh;grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem E_sub {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)(hf:P.valid f)(hg:P.valid g):
 P.E (fun x=>f x-g x)=P.E f-P.E g:=by
 have h:=P.linear_add f (fun x=>-1*g x) hf (P.scale (-1) g hg)
 rw[P.linear_scale (-1) g hg] at h
 have he:(fun x=>f x+(-1)*g x)=(fun x=>f x-g x):=by funext x;grind
 rw[he] at h;grind
def seqSum {Ω:Type}(X:Nat→Ω→K)(start n:Nat)(ω:Ω):K:=
 match n with
 | 0=>0
 | k+1=>seqSum X start k ω+X (start+k) ω
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_valid {Ω:Type}(P:Domain Ω K)(X:Nat→Ω→K)(start n:Nat)
 (hX:∀i,start≤i→i<start+n→P.valid (X i)):P.valid (seqSum X start n):=by
 induction n with
 | zero=>exact P.const 0
 | succ n ih=>exact P.add _ _ (ih (fun i hi hi'=>hX i hi (by omega))) (hX _ (by omega) (by omega))
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_mul {Ω:Type}(X:Nat→Ω→K)(start n:Nat)(Y:Ω→K)(ω:Ω):
 seqSum X start n ω*Y ω=seqSum (fun i ω=>X i ω*Y ω) start n ω:=by
 induction n with
 | zero=>simp[seqSum];grind
 | succ n ih=>simp only[seqSum] at *;grind
theorem expected_seq_bound {Ω:Type}(P:Expectation Ω K)(X:Nat→Ω→K)(start n:Nat)(b:K)
 (hX:∀i,start≤i→i<start+n→P.valid (X i))
 (h:∀i,start≤i→i<start+n→P.E (X i)≤b):
 P.E (seqSum X start n)≤(n:K)*b:=by
 induction n with
 | zero=>simp only[seqSum];rw[E_const P];grind
 | succ n ih=>
   have hprev:=ih (fun i hi hi'=>hX i hi (by omega)) (fun i hi hi'=>h i hi (by omega))
   have hlast:=h (start+n) (by omega) (by omega)
   have he:seqSum X start (n+1)=(fun ω=>seqSum X start n ω+X (start+n) ω):=rfl
   rw[he,P.linear_add _ _ (sum_valid P.toDomain X start n (fun i hi hi'=>hX i hi (by omega))) (hX _ (by omega) (by omega))]
   have hc:((n+1:Nat):K)=(n:K)+1:=by grind
   rw[hc];grind
theorem expected_cross_bound {Ω:Type}(P:Expectation Ω K)(X:Nat→Ω→K)(start n:Nat)(b:K)
 (hX:∀i,start≤i→i≤start+n→P.valid (X i))
 (h:∀i,start≤i→i<start+n→P.E (fun ω=>X i ω*X (start+n) ω)≤b):
 P.E (fun ω=>seqSum X start n ω*X (start+n) ω)≤(n:K)*b:=by
 have he:(fun ω=>seqSum X start n ω*X (start+n) ω)=
      seqSum (fun i ω=>X i ω*X (start+n) ω) start n:=by funext ω;rw[sum_mul]
 rw[he]
 exact expected_seq_bound P _ start n b
   (fun i hi hi'=>P.mul _ _ (hX i hi (by omega)) (hX _ (by omega) (by omega))) h
theorem expected_square_bound {Ω:Type}(P:Expectation Ω K)(X:Nat→Ω→K)(start n:Nat)(d b:K)
 (hX:∀i,start≤i→i<start+n→P.valid (X i))
 (hd:∀i,start≤i→i<start+n→P.E (fun ω=>X i ω*X i ω)≤d)
 (hb:∀i j,start≤i→i<j→j<start+n→P.E (fun ω=>X i ω*X j ω)≤b):
 P.E (fun ω=>seqSum X start n ω*seqSum X start n ω)≤(n:K)*d+(n:K)*((n:K)-1)*b:=by
 induction n with
 | zero=>
   have he:(fun ω=>seqSum X start 0 ω*seqSum X start 0 ω)=(fun _:Ω=>(0:K)):=by funext ω;simp[seqSum];grind
   rw[he,E_const P];grind
 | succ n ih=>
   have hXprev:∀i,start≤i→i<start+n→P.valid (X i):=fun i hi hi'=>hX i hi (by omega)
   have hp:=ih hXprev (fun i hi hi'=>hd i hi (by omega)) (fun i j hi hij hj=>hb i j hi hij (by omega))
   have hlast:=hd (start+n) (by omega) (by omega)
   have hc:=expected_cross_bound P X start n b (fun i hi hi'=>hX i hi (by omega))
      (fun i hi hi'=>hb i (start+n) hi (by omega) (by omega))
   have hsum:=sum_valid P.toDomain X start n hXprev
   have hxn:=hX (start+n) (by omega) (by omega)
   have hsq:=P.mul _ _ hsum hsum
   have hx2:=P.mul _ _ hxn hxn
   have hprod:=P.mul _ _ hsum hxn
   have hscale:=P.scale 2 _ hprod
   have hadd:=P.add _ _ hsq hscale
   have he:(fun ω=>seqSum X start (n+1) ω*seqSum X start (n+1) ω)=
     (fun ω=>seqSum X start n ω*seqSum X start n ω+
         2*(seqSum X start n ω*X (start+n) ω)+X (start+n) ω*X (start+n) ω):=by funext ω;simp only[seqSum];grind
   rw[he,P.linear_add _ _ hadd hx2,P.linear_add _ _ hsq hscale,P.linear_scale _ _ hprod]
   have hci:=OrderedRing.mul_le_mul_of_nonneg_left hc (show 0≤(2:K) by grind)
   have hcast:((n+1:Nat):K)=(n:K)+1:=by grind
   rw[hcast]
   have heq:((n:K)+1)*d+((n:K)+1)*((n:K)+1-1)*b=
     (n:K)*d+(n:K)*((n:K)-1)*b+2*((n:K)*b)+d:=by grind
   rw[heq];grind
def increment {Ω:Type}(F:Nat→Ω→K)(i:Nat)(ω:Ω):K:=F i ω-F (i+1) ω
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem increment_telescope {Ω:Type}(F:Nat→Ω→K)(start n:Nat)(ω:Ω):
 seqSum (increment F) start n ω=F start ω-F (start+n) ω:=by
 induction n with
 | zero=>simp[seqSum];grind
 | succ n ih=>simp only[seqSum,ih,increment];grind
theorem fixed_count_difference {Ω:Type}(P:Expectation Ω K)
 (F:Nat→Ω→K)(hvalid:∀i,P.valid (F i))(start n:Nat)(d b:K)
 (hd:∀i,start≤i→i<start+n→P.E (fun ω=>increment F i ω*increment F i ω)≤d)
 (hb:∀i j,start≤i→i<j→j<start+n→P.E (fun ω=>increment F i ω*increment F j ω)≤b):
 P.E (fun ω=>(F start ω-F (start+n) ω)*(F start ω-F (start+n) ω))≤(n:K)*d+(n:K)*((n:K)-1)*b:=by
 have he:(fun ω=>seqSum (increment F) start n ω*seqSum (increment F) start n ω)=
       (fun ω=>(F start ω-F (start+n) ω)*(F start ω-F (start+n) ω)):=by funext ω;rw[increment_telescope]
 have hh:=expected_square_bound P (increment F) start n d b
   (fun i _ _=>domain_sub P.toDomain _ _ (hvalid i) (hvalid (i+1))) hd hb
 rwa[he] at hh
end R141Admissible
#print axioms R141Admissible.domain_sub
#print axioms R141Admissible.E_const
#print axioms R141Admissible.E_sub
#print axioms R141Admissible.sum_valid
#print axioms R141Admissible.sum_mul
#print axioms R141Admissible.expected_seq_bound
#print axioms R141Admissible.expected_cross_bound
#print axioms R141Admissible.expected_square_bound
#print axioms R141Admissible.increment_telescope
#print axioms R141Admissible.fixed_count_difference
