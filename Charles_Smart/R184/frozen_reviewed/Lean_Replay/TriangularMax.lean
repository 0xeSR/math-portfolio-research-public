import TriangularFace
namespace TriangularMax
open Lean.Grind TriangularPeaks TriangularBurn TriangularFace
theorem gap_min_exists (D:Int→Int→Int)(L:Int)(hL:∀i j,L≤D i j):
 ∃p q,∀i j,D p q≤D i j:=by
 have aux:∀n:Nat,(∃i j,D i j≤L+n)→∃p q,∀i j,D p q≤D i j:=by
   intro n
   induction n with
   | zero=>
     intro he;obtain ⟨p,q,hp⟩:=he
     exact ⟨p,q,fun i j=>by have h:=hL i j;omega⟩
   | succ n ih=>
     intro he
     by_cases hb:∃i j,D i j≤L+n
     · exact ih hb
     · obtain ⟨p,q,hp⟩:=he
       refine ⟨p,q,?_⟩
       intro i j
       have h:¬D i j≤L+n:=fun he=>hb ⟨i,j,he⟩
       omega
 exact aux (D 0 0-L).toNat ⟨0,0,by have h:=hL 0 0;omega⟩
def gap (m:Int)(F:Int→Int→Int)(i j:Int):Int:=F i j-O m i j
theorem min_rule (m:Int)(F:Int→Int→Int)(hm:3≤m)(ho:m%2=1)(hF:∀i j,lap F i j≤5)
 (C:Int)(hC:∀i j,C≤gap m F i j):Rule m (fun i j=>gap m F i j=C):=by
 intro i j hs
 have hn:∀x y,miss (fun i j=>gap m F i j=C) x y≤gap m F x y-C:=by
   intro x y
   unfold miss
   by_cases he:gap m F x y=C
   · simp[he]
   · simp[he];have ht:=hC x y;omega
 have ha:=hn (i+1) j
 have hb:=hn (i-1) j
 have hc:=hn i (j+1)
 have hd:=hn i (j-1)
 have he:=hn (i+1) (j+1)
 have hf:=hn (i-1) (j-1)
 have hO:=height_exact m i j (by omega) ho
 have hA:=hF i j
 unfold missing
 unfold gap at ha hb hc hd he hf hs ⊢
 unfold lap at hO hA
 omega
def CrossEscape (m:Int)(D:Int→Int→Int):Prop:=
 ∀p q C:Int,∃n:Nat,C<D (m*p+m*(n:Int)) (m*q)∨
 C<D (m*p-m*(n:Int)) (m*q)∨C<D (m*p) (m*q+m*(n:Int))∨
 C<D (m*p) (m*q-m*(n:Int))
theorem no_escaping_stable (m:Int)(F:Int→Int→Int)(hm:3≤m)(ho:m%2=1)
 (hF:∀i j,lap F i j≤5)(L:Int)(hL:∀i j,L≤gap m F i j)
 (he:CrossEscape m (gap m F)):False:=by
 obtain ⟨a,b,hmin⟩:=gap_min_exists (gap m F) L hL
 let C:=gap m F a b
 let S:=fun i j=>gap m F i j=C
 have hs:S a b:=rfl
 have hR:Rule m S:=min_rule m F hm ho hF C hmin
 obtain ⟨p,q,hcross⟩:=full_cross m S hR hm ho ⟨a,b,hs⟩
 obtain ⟨n,hn⟩:=he p q C
 have hh:=hcross n
 unfold S at hh
 omega
def EdgeBudget (F:Int→Int→Int)(b:Int→Int→Int→Int):Prop:=
 ∀i j,F (i+1) j-F i j≤b i j 0∧F (i-1) j-F i j≤b i j 1∧
 F i (j+1)-F i j≤b i j 2∧F i (j-1)-F i j≤b i j 3∧
 F (i+1) (j+1)-F i j≤b i j 4∧F (i-1) (j-1)-F i j≤b i j 5
theorem budget_max (F G:Int→Int→Int)(b:Int→Int→Int→Int)(hF:EdgeBudget F b)(hG:EdgeBudget G b):
 EdgeBudget (fun i j=>max (F i j) (G i j)) b:=by
 intro i j
 have hf:=hF i j
 have hg:=hG i j
 have aux:∀x y a c k:Int,x-a≤k→y-c≤k→max x y-max a c≤k:=by
   intro x y a c k h1 h2
   simp only[Int.max_def]
   split <;> split <;> omega
 exact ⟨aux _ _ _ _ _ hf.1 hg.1,aux _ _ _ _ _ hf.2.1 hg.2.1,
 aux _ _ _ _ _ hf.2.2.1 hg.2.2.1,aux _ _ _ _ _ hf.2.2.2.1 hg.2.2.2.1,
 aux _ _ _ _ _ hf.2.2.2.2.1 hg.2.2.2.2.1,aux _ _ _ _ _ hf.2.2.2.2.2 hg.2.2.2.2.2⟩
theorem budget_stable (F:Int→Int→Int)(b:Int→Int→Int→Int)(hF:EdgeBudget F b)
 (hb:∀i j,b i j 0+b i j 1+b i j 2+b i j 3+b i j 4+b i j 5≤5):
 ∀i j,lap F i j≤5:=by
 intro i j
 have h:=hF i j
 have h' := hb i j
 unfold lap
 omega
theorem no_budget_pair (m:Int)(F G:Int→Int→Int)(b:Int→Int→Int→Int)
 (hm:3≤m)(ho:m%2=1)(hF:EdgeBudget F b)(hG:EdgeBudget G b)
 (hb:∀i j,b i j 0+b i j 1+b i j 2+b i j 3+b i j 4+b i j 5≤5)
 (L:Int)(hL:∀i j,L≤gap m (fun i j=>max (F i j) (G i j)) i j)
 (he:CrossEscape m (gap m (fun i j=>max (F i j) (G i j)))):False:=
 no_escaping_stable m _ hm ho (budget_stable _ b (budget_max F G b hF hG) hb) L hL he
end TriangularMax
#print axioms TriangularMax.no_escaping_stable
#print axioms TriangularMax.no_budget_pair

