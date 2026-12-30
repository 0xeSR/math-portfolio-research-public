import Std
namespace SandpileChains
open Lean.Grind
abbrev Cell:=Int×Int
def edge (f:Int→Int→Bool)(i j:Int):Bool:=Bool.xor (f i j) (f (i+1) j)
theorem step_back (A B:Int→Int→Bool)(i j:Int)(h:edge A i j=edge B i j)(ht:A (i+1) j=B (i+1) j):A i j=B i j:=by
 unfold edge at h
 cases ha:A i j <;> cases hb:B i j <;> cases hc:A (i+1) j <;> cases hd:B (i+1) j <;> simp_all
theorem chain_unique (A B:Int→Int→Bool)(h:∀i j,edge A i j=edge B i j)
 (hfinite:∀j,∃M:Int,∀i,M≤i→A i j=false∧B i j=false):∀i j,A i j=B i j:=by
 intro i j
 obtain ⟨M,hM⟩:=hfinite j
 let N:=max M i
 have hN:A N j=B N j:=by
   have hi:M≤N:=by unfold N;omega
   have hh:=hM N hi
   rw[hh.1,hh.2]
 have aux:∀k:Nat,A (N-(k:Int)) j=B (N-(k:Int)) j:=by
   intro k;induction k with
   | zero=>simpa using hN
   | succ k ih=>
     apply step_back A B _ j (h _ j)
     have he:N-((k+1:Nat):Int)+1=N-(k:Int):=by omega
     rwa[he]
 have he:N-((N-i).toNat:Int)=i:=by unfold N;omega
 have hh:=aux (N-i).toNat
 rwa[he] at hh
def parity (l:List Cell)(i j:Int):Bool:=decide (List.count (i,j) l%2=1)
def xBound : List Cell→Int
 | []=>0
 | p::l=>max p.1 (xBound l)
theorem bound_mem (l:List Cell)(p:Cell)(h:p∈l):p.1≤xBound l:=by
 induction l with
 | nil=>simp at h
 | cons a l ih=>
   rcases List.mem_cons.mp h with he|ht
   · subst p;simp[xBound,Int.max_def];split <;> omega
   · have h1:=ih ht
     simp[xBound,Int.max_def];split <;> omega
theorem parity_finite (l m:List Cell)(j:Int):∃M:Int,∀i,M≤i→parity l i j=false∧parity m i j=false:=by
 refine ⟨max (xBound l) (xBound m)+1,?_⟩
 intro i hi
 have ha:(i,j)∉l:=by intro h;have h1:=bound_mem l (i,j) h;omega
 have hb:(i,j)∉m:=by intro h;have h1:=bound_mem m (i,j) h;omega
 unfold parity
 rw[(List.count_eq_zero).2 ha,(List.count_eq_zero).2 hb]
 decide
theorem parity_cover (l q:List Cell)(hq:q.Nodup)
 (h:∀i j,parity l i j=parity q i j):∀p∈q,p∈l:=by
 intro p hp
 rcases p with ⟨i,j⟩
 have hQ:List.count (i,j) q=1:=by rw[hq.count];simp[hp]
 have h1:=h i j
 unfold parity at h1
 rw[hQ] at h1
 apply List.count_pos_iff.mp
 by_cases he:0<List.count (i,j) l
 · exact he
 · have hz:List.count (i,j) l=0:=by omega
   rw[hz] at h1
   contradiction
theorem permutation_from_cover {α:Type} [BEq α] [LawfulBEq α] (q l:List α)
 (hq:q.Nodup)(hcover:∀x∈q,x∈l)(hsize:l.length=q.length):l.Perm q:=by
 induction q generalizing l with
 | nil=>
   have hl:l=[]:=List.length_eq_zero_iff.mp hsize
   subst l;exact List.Perm.nil
 | cons a q ih=>
   have ha:a∈l:=hcover a (by simp)
   have hq':=List.nodup_cons.mp hq
   have hSub:∀x∈q,x∈l.erase a:=by
     intro x hx
     have hx':x≠a:=by intro he;subst x;exact hq'.1 hx
     exact List.mem_erase_of_ne hx' |>.2 (hcover x (by simp[hx]))
   have hlen:(l.erase a).length=q.length:=by rw[List.length_erase,if_pos ha];simp at hsize;omega
   exact (List.perm_cons_erase ha).trans (List.Perm.cons a (ih _ hq'.2 hSub hlen))
def allCells : List (Bool×List Cell)→List Cell
 | []=>[]
 | a::l=>a.2++allCells l
def chosenCells : List (Bool×List Cell)→List Cell
 | []=>[]
 | a::l=>(if a.1 then a.2 else [])++chosenCells l
theorem chosen_subset (l:List (Bool×List Cell))(x:Cell)(h:x∈chosenCells l):x∈allCells l:=by
 induction l with
 | nil=>simp[chosenCells] at h
 | cons a l ih=>
   simp only[chosenCells,List.mem_append] at h
   simp only[allCells,List.mem_append]
   cases h with
   | inl h1=>left;cases ha:a.1 <;> simp_all
   | inr h2=>exact Or.inr (ih h2)
theorem tiling_from_boundary_area (tiles:List (Bool×List Cell))(q:List Cell)(hq:q.Nodup)
 (hboundary:∀i j,edge (parity (chosenCells tiles)) i j=edge (parity q) i j)
 (harea:(allCells tiles).length=q.length):
 (allCells tiles).Perm q:=by
 have he:=chain_unique _ _ hboundary (parity_finite _ _)
 have hc:=parity_cover _ _ hq he
 apply permutation_from_cover q _ hq _ harea
 intro x hx
 exact chosen_subset tiles x (hc x hx)
end SandpileChains
#print axioms SandpileChains.chain_unique
#print axioms SandpileChains.tiling_from_boundary_area

