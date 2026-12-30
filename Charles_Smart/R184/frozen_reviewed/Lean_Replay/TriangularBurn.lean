import TriangularPeaks
namespace TriangularBurn
open Lean.Grind TriangularPeaks
noncomputable local instance (p:Prop):Decidable p:=Classical.propDecidable p
noncomputable def miss (S:Int→Int→Prop)(i j:Int):Int:=if S i j then 0 else 1
noncomputable def missing (S:Int→Int→Prop)(i j:Int):Int:=
 miss S (i+1) j+miss S (i-1) j+miss S i (j+1)+miss S i (j-1)+miss S (i+1) (j+1)+miss S (i-1) (j-1)
def Rule (m:Int)(S:Int→Int→Prop):Prop:=∀i j,S i j→height m i j+missing S i j≤5
noncomputable def indicator (S:Int→Int→Prop)(i j:Int):Int:=if S i j then 1 else 0
def Lowerable (m:Int)(S:Int→Int→Prop):Prop:=∀i j,lap (fun x y=>O m x y-indicator S x y) i j≤5
theorem miss_nonneg (S:Int→Int→Prop)(i j:Int):0≤miss S i j:=by unfold miss;split <;> omega
theorem miss_not (S:Int→Int→Prop)(i j:Int)(h:¬S i j):miss S i j=1:=by unfold miss;rw[if_neg h]
theorem miss_yes (S:Int→Int→Prop)(i j:Int)(h:S i j):miss S i j=0:=by unfold miss;rw[if_pos h]
theorem lowerable_rule (m:Int)(S:Int→Int→Prop)(hm:2≤m)(ho:m%2=1)(h:Lowerable m S):Rule m S:=by
 intro i j hS
 have hL:=h i j
 have hEq:∀x y,indicator S x y=1-miss S x y:=by intro x y;unfold indicator miss;by_cases hx:S x y <;> simp[hx]
 have h0:miss S i j=0:=miss_yes _ _ _ hS
 have hH:=height_exact m i j hm ho
 unfold lap at hL hH
 simp only[hEq,h0] at hL
 unfold missing
 omega
theorem five_neighbors (m:Int)(S:Int→Int→Prop)(h:Rule m S)(i j:Int)(hs:S i j)(h5:height m i j=5):
 S (i+1) j∧S (i-1) j∧S i (j+1)∧S i (j-1)∧S (i+1) (j+1)∧S (i-1) (j-1):=by
 have hR:=h i j hs
 rw[h5] at hR
 unfold missing at hR
 have h1:=miss_nonneg S (i+1) j
 have h2:=miss_nonneg S (i-1) j
 have h3:=miss_nonneg S i (j+1)
 have h4:=miss_nonneg S i (j-1)
 have h5':=miss_nonneg S (i+1) (j+1)
 have h6:=miss_nonneg S (i-1) (j-1)
 have hZ:∀x y,miss S x y=0→S x y:=by intro x y he;unfold miss at he;split at he <;> grind
 exact ⟨hZ _ _ (by omega),hZ _ _ (by omega),hZ _ _ (by omega),hZ _ _ (by omega),hZ _ _ (by omega),hZ _ _ (by omega)⟩
theorem height_sym (m i j:Int)(hm:2≤m)(ho:m%2=1):height m i j=height m j i:=by
 rw[←height_exact m i j hm ho,←height_exact m j i hm ho,lap_O_sym]
theorem height_translate (m i j p q:Int)(hm:2≤m)(ho:m%2=1):
 height m (i+m*p) (j+m*q)=height m i j:=by
 rw[←height_exact m (i+m*p) (j+m*q) hm ho,←height_exact m i j hm ho,lap_periodic m i j q p (by omega) ho]
def shift (S:Int→Int→Prop)(m p q:Int)(i j:Int):Prop:=S (i+m*p) (j+m*q)
theorem rule_shift (m:Int)(S:Int→Int→Prop)(h:Rule m S)(hm:2≤m)(ho:m%2=1)(p q:Int):Rule m (shift S m p q):=by
 intro i j hs
 have hR:=h (i+m*p) (j+m*q) hs
 rw[height_translate m i j p q hm ho] at hR
 unfold missing shift miss at *
 have h1:(i+m*p+1)=(i+1)+m*p:=by omega
 have h2:(i+m*p-1)=(i-1)+m*p:=by omega
 have h3:(j+m*q+1)=(j+1)+m*q:=by omega
 have h4:(j+m*q-1)=(j-1)+m*q:=by omega
 rw[h1,h2,h3,h4] at hR
 exact hR
def swap (S:Int→Int→Prop)(i j:Int):Prop:=S j i
theorem rule_swap (m:Int)(S:Int→Int→Prop)(h:Rule m S)(hm:2≤m)(ho:m%2=1):Rule m (swap S):=by
 intro i j hs
 have hR:=h j i hs
 rw[height_sym m j i hm ho] at hR
 unfold missing swap miss at *
 grind
theorem axis_height (m j:Int)(hm:2≤m)(hj:1≤j)(hj2:j<m):height m 0 j=5:=by
 unfold height
 rw[Int.emod_eq_of_lt (by omega:0≤(0:Int)) (by omega:0<m),Int.emod_eq_of_lt (by omega:0≤j) hj2]
 dsimp
 simp[show j≠0 by omega]
theorem cross_height (m:Int):height m 0 0=4:=by unfold height; simp
theorem cross_arms (m:Int)(S:Int→Int→Prop)(h:Rule m S)(hm:3≤m)(ho:m%2=1)(hs:S 0 0):
 S 1 0∧S (-1) 0∧S 0 1∧S 0 (-1):=by
 have hN:height m 0 1=5:=axis_height m 1 (by omega) (by omega) (by omega)
 have hE:height m 1 0=5:=by rw[height_sym m 1 0 (by omega) ho,hN]
 have hS:height m 0 (-1)=5:=by
   have h0:=height_translate m 0 (m-1) 0 (-1) (by omega) ho
   have he:(m-1)+m*(-1)= -1:=by omega
   rw[he] at h0
   simp only[Int.mul_zero,Int.add_zero] at h0
   exact h0.trans (axis_height m (m-1) (by omega) (by omega) (by omega))
 have hW:height m (-1) 0=5:=by rw[height_sym m (-1) 0 (by omega) ho,hS]
 have pair1:S 1 0↔S 0 (-1):=by
   constructor
   · intro h0;have hh:=five_neighbors m S h 1 0 h0 hE;simp at hh;exact hh.2.2.2.2.2
   · intro h0;have hh:=five_neighbors m S h 0 (-1) h0 hS;simp at hh;exact hh.2.2.2.2.1
 have pair2:S (-1) 0↔S 0 1:=by
   constructor
   · intro h0;have hh:=five_neighbors m S h (-1) 0 h0 hW;simp at hh;exact hh.2.2.2.2.1
   · intro h0;have hh:=five_neighbors m S h 0 1 h0 hN;simp at hh;exact hh.2.2.2.2.2
 have h0:=h 0 0 hs
 rw[cross_height m] at h0
 unfold missing at h0
 simp only[Int.zero_add,Int.zero_sub] at h0
 have hDiag1:=miss_nonneg S 1 1
 have hDiag2:=miss_nonneg S (-1) (-1)
 have hP1:S 1 0:=by
   by_cases he:S 1 0
   · exact he
   · have he2:¬S 0 (-1):=fun hh=>he (pair1.2 hh)
     rw[miss_not _ _ _ he,miss_not _ _ _ he2] at h0
     have h3:=miss_nonneg S (-1) 0
     have h4:=miss_nonneg S 0 1
     omega
 have hP2:S (-1) 0:=by
   by_cases he:S (-1) 0
   · exact he
   · have he2:¬S 0 1:=fun hh=>he (pair2.2 hh)
     rw[miss_not _ _ _ he,miss_not _ _ _ he2] at h0
     have h3:=miss_nonneg S 1 0
     have h4:=miss_nonneg S 0 (-1)
     omega
 exact ⟨hP1,hP2,pair2.1 hP2,pair1.1 hP1⟩
theorem axis_to_zero (m:Int)(S:Int→Int→Prop)(h:Rule m S)(hm:2≤m)(n:Nat)(hn:(n:Int)<m)
 (hs:S 0 (n:Int)):S 0 0:=by
 induction n with
 | zero=>exact hs
 | succ n ih=>
   have hH:=axis_height m ((n+1:Nat):Int) hm (by omega) hn
   have hh:=five_neighbors m S h 0 ((n+1:Nat):Int) hs hH
   have he:((n+1:Nat):Int)-1=(n:Int):=by omega
   rw[he] at hh
   exact ih (by omega) hh.2.2.2.1
theorem axis_to_end (m:Int)(S:Int→Int→Prop)(h:Rule m S)(hm:2≤m)(hs:S 0 1):S 0 m:=by
 have hAll:∀n:Nat,1≤n→(n:Int)≤m→S 0 (n:Int):=by
   intro n
   induction n with
   | zero=>omega
   | succ n ih=>
     intro hn hm'
     by_cases he:n=0
     · subst n;exact hs
     · have hPrev:=ih (by omega) (by omega)
       have hH:=axis_height m (n:Int) hm (by omega) (by omega)
       have hh:=five_neighbors m S h 0 (n:Int) hPrev hH
       exact hh.2.2.1
 have hM:((m.toNat:Nat):Int)=m:=by omega
 have hh:=hAll m.toNat (by omega) (by omega)
 rwa[hM] at hh
theorem junction_step (m:Int)(S:Int→Int→Prop)(h:Rule m S)(hm:3≤m)(ho:m%2=1)(hs:S 0 0):
 S m 0∧S (-m) 0∧S 0 m∧S 0 (-m):=by
 have hA:=cross_arms m S h hm ho hs
 have hP:S 0 m:=axis_to_end m S h (by omega) hA.2.2.1
 let S':=shift S m 0 (-1)
 have hR:=rule_shift m S h (by omega) ho 0 (-1)
 have hNeg:S' 0 ((m-1).toNat:Int):=by
   unfold S' shift
   have he:(((m-1).toNat:Nat):Int)=m-1:=by omega
   rw[he]
   have he2:(m-1)+m*(-1)= -1:=by omega
   rw[he2]
   simpa using hA.2.2.2
 have h0:=axis_to_zero m S' hR (by omega) (m-1).toNat (by omega) hNeg
 have hN:S 0 (-m):=by unfold S' shift at h0;simpa using h0
 let T:=swap S
 have hRT:=rule_swap m S h (by omega) ho
 have hTP:S m 0:=axis_to_end m T hRT (by omega) hA.1
 let T':=shift T m 0 (-1)
 have hR':=rule_shift m T hRT (by omega) ho 0 (-1)
 have hTN:T' 0 ((m-1).toNat:Int):=by
   unfold T' shift T swap
   have he:(((m-1).toNat:Nat):Int)=m-1:=by omega
   rw[he]
   have he2:(m-1)+m*(-1)= -1:=by omega
   rw[he2]
   simpa using hA.2.1
 have hTN0:=axis_to_zero m T' hR' (by omega) (m-1).toNat (by omega) hTN
 have hXN:S (-m) 0:=by unfold T' shift T swap at hTN0;simpa using hTN0
 exact ⟨hTP,hXN,hP,hN⟩
end TriangularBurn
#print axioms TriangularBurn.lowerable_rule
#print axioms TriangularBurn.cross_arms
#print axioms TriangularBurn.junction_step

