import Std
namespace SandpileArc
open Lean.Grind
structure V where
 x:Int
 y:Int
deriving DecidableEq
def add (a b:V):V:=⟨a.x+b.x,a.y+b.y⟩
def zero : V:=⟨0,0⟩
def smul (n:Int)(a:V):V:=⟨n*a.x,n*a.y⟩
def det (a b:V):Int:=a.x*b.y-a.y*b.x
theorem add_assoc (a b c:V):add (add a b) c=add a (add b c):=by cases a;cases b;cases c;simp[add];omega
theorem add_zero (a:V):add a zero=a:=by cases a;simp[add,zero]
theorem zero_add (a:V):add zero a=a:=by cases a;simp[add,zero]
theorem det_add_left (a b c:V):det (add a b) c=det a c+det b c:=by unfold det add;grind
theorem det_add_right (a b c:V):det a (add b c)=det a b+det a c:=by unfold det add;grind
theorem det_self (a:V):det a a=0:=by unfold det;grind
theorem det_zero_right (a:V):det a zero=0:=by unfold det zero;grind
theorem det_smul (a b:V)(r s:Int):det (smul r a) (smul s b)=r*s*det a b:=by unfold det smul;grind
def q : List Nat→Nat
 | []=>0
 | e::l=>3*q l+e+1
def gap : List Nat→Nat
 | []=>0
 | e::l=>2*gap l+q l*(q (e::l)+e+1)
def primitiveCount : List Nat→Nat
 | []=>0
 | e::l=>2*primitiveCount l+e+1
def steps : List Nat→V→V→List V
 | [],_,_=>[]
 | e::l,a,b=>steps l a (add a b)++List.replicate (e+1) (add a b)++steps l (add a b) b
def vsum : List V→V
 | []=>zero
 | a::l=>add a (vsum l)
def gapSum : List V→Int
 | []=>0
 | a::l=>det a (vsum l)+gapSum l
theorem vsum_append (l m:List V):vsum (l++m)=add (vsum l) (vsum m):=by
 induction l with
 | nil=>simp[vsum,zero_add]
 | cons a l ih=>simp only[List.cons_append,vsum,ih,add_assoc]
theorem vsum_replicate (n:Nat)(a:V):vsum (List.replicate n a)=smul (n:Int) a:=by
 induction n with
 | zero=>cases a;simp[vsum,zero,smul]
 | succ n ih=>
   rw[List.replicate_succ,vsum,ih]
   cases a
   simp[add,smul]
   grind
theorem gap_append (l m:List V):gapSum (l++m)=gapSum l+gapSum m+det (vsum l) (vsum m):=by
 induction l with
 | nil=>simp[gapSum,vsum,det,zero]
 | cons a l ih=>
   simp only[List.cons_append,gapSum,vsum,vsum_append,ih,det_add_right,det_add_left]
   omega
theorem gap_replicate (n:Nat)(a:V):gapSum (List.replicate n a)=0:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   rw[List.replicate_succ,gapSum,ih,vsum_replicate]
   unfold det smul
   grind
theorem step_sum (l:List Nat)(a b:V):vsum (steps l a b)=smul (q l:Int) (add a b):=by
 induction l generalizing a b with
 | nil=>cases a;cases b;simp[steps,vsum,q,zero,smul]
 | cons e l ih=>
   simp only[steps,vsum_append,ih,vsum_replicate,q]
   cases a;cases b
   simp[add,smul]
   grind
theorem step_count (l:List Nat)(a b:V):(steps l a b).length=primitiveCount l:=by
 induction l generalizing a b with
 | nil=>rfl
 | cons e l ih=>simp[steps,primitiveCount,ih];omega
theorem step_gap (l:List Nat)(a b:V):gapSum (steps l a b)=(gap l:Int)*det a b:=by
 induction l generalizing a b with
 | nil=>simp[steps,gapSum,gap]
 | cons e l ih=>
   simp only[steps,gap_append,ih,gap_replicate,vsum_append,vsum_replicate,step_sum,gap,q]
   unfold det add smul
   grind
theorem primitive_certificate (l:List Nat)(a b:V)(h:det a b=1):∀v∈steps l a b,∃w:V,det v w=1:=by
 induction l generalizing a b with
 | nil=>simp[steps]
 | cons e l ih=>
   intro v hv
   have h1:det a (add a b)=1:=by rw[det_add_right,det_self,h];omega
   have h2:det (add a b) b=1:=by rw[det_add_left,det_self,h];omega
   simp only[steps,List.mem_append] at hv
   rcases hv with hl|hm
   · rcases hl with hl|hc
     · exact ih a (add a b) h1 v hl
     · have he:v=add a b:=(List.mem_replicate.mp hc).2
       exact ⟨b,by rw[he,h2]⟩
   · exact ih (add a b) b h2 v hm
theorem cone_coeff (l:List Nat)(a b:V):∀v∈steps l a b,∃r s:Int,1≤r∧1≤s∧v=add (smul r a) (smul s b):=by
 induction l generalizing a b with
 | nil=>simp[steps]
 | cons e l ih=>
   intro v hv
   simp only[steps,List.mem_append] at hv
   rcases hv with hl|hr
   · rcases hl with hl|hc
     · obtain ⟨r,s,hr,hs,he⟩:=ih a (add a b) v hl
       refine ⟨r+s,s,by omega,hs,?_⟩
       rw[he]
       cases a;cases b;simp[add,smul];grind
     · have he:v=add a b:=(List.mem_replicate.mp hc).2
       refine ⟨1,1,by omega,by omega,?_⟩
       rw[he];cases a;cases b;simp[add,smul]
   · obtain ⟨r,s,hr,hs,he⟩:=ih (add a b) b v hr
     refine ⟨r,r+s,hr,by omega,?_⟩
     rw[he]
     cases a;cases b;simp[add,smul];grind
theorem left_middle (a b v:V)(r s:Int)(hr:0≤r)(hd:0≤det a b)
 (h:v=add (smul r a) (smul s (add a b))):0≤det v (add a b):=by
 rw[h]
 have he:det (add (smul r a) (smul s (add a b))) (add a b)=r*det a b:=by unfold det add smul;grind
 rw[he];exact Int.mul_nonneg hr hd
theorem middle_right (a b v:V)(r s:Int)(hs:0≤s)(hd:0≤det a b)
 (h:v=add (smul r (add a b)) (smul s b)):0≤det (add a b) v:=by
 rw[h]
 have he:det (add a b) (add (smul r (add a b)) (smul s b))=s*det a b:=by unfold det add smul;grind
 rw[he];exact Int.mul_nonneg hs hd
theorem left_right (a b u v:V)(r s t w:Int)(hr:0≤r)(hs:0≤s)(ht:0≤t)(hw:0≤w)(hd:0≤det a b)
 (hu:u=add (smul r a) (smul s (add a b)))(hv:v=add (smul t (add a b)) (smul w b)):
 0≤det u v:=by
 rw[hu,hv]
 have he:det (add (smul r a) (smul s (add a b))) (add (smul t (add a b)) (smul w b))=(r*t+r*w+s*w)*det a b:=by unfold det add smul;grind
 rw[he]
 exact Int.mul_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg hr ht) (Int.mul_nonneg hr hw)) (Int.mul_nonneg hs hw)) hd
theorem chronological (l:List Nat)(a b:V)(hd:0≤det a b):List.Pairwise (fun u v=>0≤det u v) (steps l a b):=by
 induction l generalizing a b with
 | nil=>simp[steps]
 | cons e l ih=>
   have h1:det a (add a b)=det a b:=by rw[det_add_right,det_self];omega
   have h2:det (add a b) b=det a b:=by rw[det_add_left,det_self];omega
   simp only[steps,List.pairwise_append]
   refine ⟨⟨ih _ _ (by omega),List.pairwise_replicate.mpr (Or.inr (by rw[det_self];omega)),?_⟩,ih _ _ (by omega),?_⟩
   · intro u hu v hv
     have he:v=add a b:=(List.mem_replicate.mp hv).2
     obtain ⟨r,s,hr,hs,hU⟩:=cone_coeff l a (add a b) u hu
     rw[he]
     exact left_middle a b u r s (by omega) hd hU
   · intro u hu v hv
     obtain ⟨t,w,ht,hw,hV⟩:=cone_coeff l (add a b) b v hv
     rcases List.mem_append.mp hu with hL|hM
     · obtain ⟨r,s,hr,hs,hU⟩:=cone_coeff l a (add a b) u hL
       exact left_right a b u v r s t w (by omega) (by omega) (by omega) (by omega) hd hU hV
     · have he:u=add a b:=(List.mem_replicate.mp hM).2
       rw[he]
       exact middle_right a b v t w (by omega) hd hV
end SandpileArc
#print axioms SandpileArc.chronological
#print axioms SandpileArc.step_sum
#print axioms SandpileArc.step_gap
#print axioms SandpileArc.primitive_certificate

