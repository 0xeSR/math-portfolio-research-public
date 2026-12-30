import SandpileArc
namespace SandpileArea
open Lean.Grind SandpileArc
def digits (n:Nat):List Nat:=
 if h:n=0 then [] else ((n-1)%3)::digits ((n-1)/3)
termination_by n
decreasing_by omega
theorem q_digits (n:Nat):q (digits n)=n:=by
 induction n using Nat.strongRecOn with
 | ind n ih=>
   rw[digits]
   split
   · rename_i hn;subst n;rfl
   · have hn:(n-1)/3<n:=by omega
     have h:=ih ((n-1)/3) hn
     simp only[q,h];omega
theorem digits_small (n:Nat):∀e∈digits n,e≤2:=by
 induction n using Nat.strongRecOn with
 | ind n ih=>
   rw[digits]
   split
   · simp
   · intro e he
     simp only[List.mem_cons] at he
     cases he with
     | inl h=>omega
     | inr h=>exact ih ((n-1)/3) (by omega) e h
def tri (e:Nat):Nat:=(e+1)*(e+2)/2
theorem tri_twice (e:Nat)(he:e≤2):2*tri e=(e+1)*(e+2):=by
 have h:e=0∨e=1∨e=2:=by omega
 rcases h with h|h|h <;> subst e <;> decide
def f : List Nat→Nat
 | []=>0
 | e::l=>2*f l+2*q l*q l+2*(e+1)*q l+tri e
theorem lattice_count_identity (l:List Nat)(hl:∀e∈l,e≤2):
 (2*f l:Int)=(q l:Int)^2-(gap l:Int)+(primitiveCount l:Int):=by
 induction l with
 | nil=>decide
 | cons e l ih=>
   have hE:=hl e (by simp)
   have hL:=ih (by intro x hx;exact hl x (by simp[hx]))
   have hT:=tri_twice e hE
   simp only[f,q,gap,primitiveCount]
   grind
structure Cell where
 a:Int
 b:Int
 c:Int
 d:Int
def sigma (C:Cell):Int:=C.a+C.b+C.c
def child1 (C:Cell):Cell:=⟨C.a,C.b,C.d,2*(C.a+C.b+C.d)-C.c⟩
def child2 (C:Cell):Cell:=⟨C.b,C.c,C.d,2*(C.b+C.c+C.d)-C.a⟩
def child3 (C:Cell):Cell:=⟨C.c,C.a,C.d,2*(C.c+C.a+C.d)-C.b⟩
theorem child_sum (C:Cell):
 (child1 C).d+(child2 C).d+(child3 C).d=6*C.d+3*sigma C:=by unfold child1 child2 child3 sigma;grind
theorem sigma_sum (C:Cell):sigma (child1 C)+sigma (child2 C)+sigma (child3 C)=3*C.d+2*sigma C:=by unfold child1 child2 child3 sigma;grind
def patchArea (e:Nat)(l:List Nat)(C:Cell):Int:=
 (3*(f l:Int)+3*(e:Int)*(q l:Int)+(tri e:Int))*C.d+(e:Int)*(q l:Int)*sigma C
def area : List Nat→Cell→Int
 | [],_=>0
 | e::l,C=>patchArea e l C+area l (child1 C)+area l (child2 C)+area l (child3 C)
theorem child_aggregate (q f d s a1 a2 a3 d1 d2 d3 s1 s2 s3:Int)
 (h1:2*(a1+f*s1)=q*(q+1)*(d1+s1))
 (h2:2*(a2+f*s2)=q*(q+1)*(d2+s2))
 (h3:2*(a3+f*s3)=q*(q+1)*(d3+s3))
 (hD:d1+d2+d3=6*d+3*s)(hS:s1+s2+s3=3*d+2*s):
 2*(a1+a2+a3)=q*(q+1)*(9*d+5*s)-2*f*(3*d+2*s):=by
 have hLeft:2*(a1+a2+a3)+2*f*(s1+s2+s3)=2*(a1+f*s1)+2*(a2+f*s2)+2*(a3+f*s3):=by grind
 rw[hS,h1,h2,h3] at hLeft
 have hRight:q*(q+1)*(d1+s1)+q*(q+1)*(d2+s2)+q*(q+1)*(d3+s3)=q*(q+1)*((d1+d2+d3)+(s1+s2+s3)):=by grind
 rw[hRight,hD,hS] at hLeft
 grind
theorem area_algebra (q e f t d s a1 a2 a3:Int)
 (hT:2*t=(e+1)*(e+2))
 (hA:2*(a1+a2+a3)=q*(q+1)*(9*d+5*s)-2*f*(3*d+2*s)):
 2*((3*f+3*e*q+t)*d+e*q*s+a1+a2+a3+
 (2*f+2*q*q+2*(e+1)*q+t)*s)=(3*q+e+1)*(3*q+e+2)*(d+s):=by
 have he:2*((3*f+3*e*q+t)*d+e*q*s+a1+a2+a3+(2*f+2*q*q+2*(e+1)*q+t)*s)=
 2*((3*f+3*e*q+t)*d+e*q*s+(2*f+2*q*q+2*(e+1)*q+t)*s)+2*(a1+a2+a3):=by grind
 rw[he,hA]
 grind
theorem tree_area (l:List Nat)(C:Cell)(hl:∀e∈l,e≤2):
 2*(area l C+(f l:Int)*sigma C)=(q l:Int)*((q l:Int)+1)*(C.d+sigma C):=by
 induction l generalizing C with
 | nil=>simp[area,f,q]
 | cons e l ih=>
   have he:=hl e (by simp)
   have ht:∀x∈l,x≤2:=by intro x hx;exact hl x (by simp[hx])
   have h1:=ih (child1 C) ht
   have h2:=ih (child2 C) ht
   have h3:=ih (child3 C) ht
   have hT:=tri_twice e he
   have hS:=child_sum C
   have hSigma:=sigma_sum C
   have hAgg:=child_aggregate _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 hS hSigma
   have hTc:2*(tri e:Int)=((e:Int)+1)*((e:Int)+2):=by grind
   have hFinal:=area_algebra (q l:Int) (e:Int) (f l:Int) (tri e:Int) C.d (sigma C)
      (area l (child1 C)) (area l (child2 C)) (area l (child3 C)) hTc hAgg
   simp only[area,patchArea,f,q]
   grind
def root : Cell:=⟨1,0,0,1⟩
theorem odd_square_area (l:List Nat)(hl:∀e∈l,e≤2):
 4*area l root+4*(f l:Int)+1=(2*(q l:Int)+1)^2:=by
 have h:=tree_area l root hl
 have hR:sigma root=1:=rfl
 have hD:root.d=1:=rfl
 rw[hR,hD] at h
 grind
theorem even_square_area (l:List Nat)(hl:∀e∈l,e≤2):
 4*area l root+4*((f l:Int)+(q l:Int)+1)=(2*(q l:Int)+2)^2:=by
 have h:=tree_area l root hl
 have hR:sigma root=1:=rfl
 have hD:root.d=1:=rfl
 rw[hR,hD] at h
 grind
theorem all_odd_area (n:Nat):4*area (digits n) root+4*(f (digits n):Int)+1=(2*(n:Int)+1)^2:=by
 have h:=odd_square_area (digits n) (digits_small n)
 rwa[q_digits] at h
theorem all_even_area (n:Nat):4*area (digits n) root+4*((f (digits n):Int)+(n:Int)+1)=(2*(n:Int)+2)^2:=by
 have h:=even_square_area (digits n) (digits_small n)
 rwa[q_digits] at h
def countError (l:List Nat):Int:=14*(f l:Int)-(2*(q l:Int)+1)^2
theorem error_step (e:Nat)(l:List Nat)(he:e≤2):
 countError (e::l)=2*countError l+4*(e:Int)*(q l:Int)+3*(e:Int)^2+9*(e:Int)+7:=by
 have hT:=tri_twice e he
 unfold countError
 simp only[f,q]
 grind
theorem error_upper (l:List Nat)(hl:∀e∈l,e≤2):countError l≤13*(q l:Int):=by
 induction l with
 | nil=>decide
 | cons e l ih=>
   have he:=hl e (by simp)
   have hL:=ih (by intro x hx;exact hl x (by simp[hx]))
   rw[error_step _ _ he]
   have hE:e=0∨e=1∨e=2:=by omega
   have hq:0≤(q l:Int):=by omega
   rcases hE with h|h|h <;> subst e <;> simp[q] <;> grind
theorem error_lower (l:List Nat)(hl:∀e∈l,e≤2): -1≤countError l:=by
 induction l with
 | nil=>decide
 | cons e l ih=>
   have he:=hl e (by simp)
   have hL:=ih (by intro x hx;exact hl x (by simp[hx]))
   rw[error_step _ _ he]
   have hE:e=0∨e=1∨e=2:=by omega
   have hq:0≤(q l:Int):=by omega
   rcases hE with h|h|h <;> subst e <;> simp <;> grind
theorem nonempty_error (e:Nat)(l:List Nat)(hl:∀x∈e::l,x≤2):0≤countError (e::l):=by
 have he:=hl e (by simp)
 have hL:=error_lower l (by intro x hx;exact hl x (by simp[hx]))
 rw[error_step _ _ he]
 have hE:e=0∨e=1∨e=2:=by omega
 have hq:0≤(q l:Int):=by omega
 rcases hE with h|h|h <;> subst e <;> simp <;> grind
theorem power_three_error (k:Nat):countError (List.replicate k 0)=6*(2^k:Int)-7:=by
 induction k with
 | zero=>decide
 | succ k ih=>
   rw[List.replicate_succ,error_step _ _ (by decide),ih,Int.pow_succ]
   grind
theorem power_three_size (k:Nat):2*q (List.replicate k 0)+1=3^k:=by
 induction k with
 | zero=>decide
 | succ k ih=>rw[List.replicate_succ,q,Nat.pow_succ];omega
theorem power_three_count (k:Nat):14*(f (List.replicate k 0):Int)=9^k+6*(2^k:Int)-7:=by
 have h:=power_three_error k
 have hs:=power_three_size k
 have hS:2*(q (List.replicate k 0):Int)+1=3^k:=by grind
 have he:(3^k:Int)^2=9^k:=by
   rw[show (9:Int)=3*3 by decide,Int.mul_pow]
   grind
 unfold countError at h
 rw[hS,he] at h
 omega
end SandpileArea
#print axioms SandpileArea.power_three_count
#print axioms SandpileArea.error_upper
#print axioms SandpileArea.nonempty_error
#print axioms SandpileArea.power_three_error
#print axioms SandpileArea.q_digits
#print axioms SandpileArea.lattice_count_identity
#print axioms SandpileArea.tree_area
#print axioms SandpileArea.all_odd_area
#print axioms SandpileArea.all_even_area

