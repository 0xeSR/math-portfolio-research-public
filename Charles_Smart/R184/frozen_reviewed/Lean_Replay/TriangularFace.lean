import TriangularBurn
namespace TriangularFace
open Lean.Grind TriangularPeaks TriangularBurn
noncomputable local instance (p:Prop):Decidable p:=Classical.propDecidable p
theorem face_height (m i j:Int)(hi:1≤i)(hj:j<m)(hlt:i<j):
 height m i j=(if i%2=1∧j%2=0 then 0 else 4):=by
 unfold height
 rw[Int.emod_eq_of_lt (by omega:0≤i) (by omega:i<m),Int.emod_eq_of_lt (by omega:0≤j) hj]
 simp[show i≠0 by omega,show j≠0 by omega,show i≠j by omega, Int.min_def,Int.max_def,show i≤j by omega]
theorem reject (m:Int)(S:Int→Int→Prop)(h:Rule m S)(i j:Int)
 (hh:height m i j=4)(hx:2≤missing S i j):¬S i j:=by
 intro hs;have ht:=h i j hs;omega
theorem two_left (S:Int→Int→Prop)(i j:Int)(h1:¬S (i-1) j)(h2:¬S (i-1) (j-1)):2≤missing S i j:=by
 unfold missing
 rw[miss_not _ _ _ h1,miss_not _ _ _ h2]
 have a:=miss_nonneg S (i+1) j
 have b:=miss_nonneg S i (j+1)
 have c:=miss_nonneg S i (j-1)
 have d:=miss_nonneg S (i+1) (j+1)
 omega
theorem left_up (S:Int→Int→Prop)(i j:Int)(h1:¬S (i-1) j)(h2:¬S i (j+1)):2≤missing S i j:=by
 unfold missing
 rw[miss_not _ _ _ h1,miss_not _ _ _ h2]
 have a:=miss_nonneg S (i+1) j
 have b:=miss_nonneg S (i-1) (j-1)
 have c:=miss_nonneg S i (j-1)
 have d:=miss_nonneg S (i+1) (j+1)
 omega
theorem diag_up (S:Int→Int→Prop)(i j:Int)(h1:¬S (i-1) (j-1))(h2:¬S i (j+1)):2≤missing S i j:=by
 unfold missing
 rw[miss_not _ _ _ h1,miss_not _ _ _ h2]
 have a:=miss_nonneg S (i+1) j
 have b:=miss_nonneg S (i-1) j
 have c:=miss_nonneg S i (j-1)
 have d:=miss_nonneg S (i+1) (j+1)
 omega
theorem upper_high (m:Int)(S:Int→Int→Prop)(h:Rule m S)
 (grid:∀ i j,i%m=0∨j%m=0→¬S i j) (n:Nat):
 ∀j:Int, (1:Int)≤n→(n:Int)<j→j<m→height m n j=4→¬S n j:=by
 induction n with
 | zero=>omega
 | succ n ih=>
   intro j hn hj hjm hh
   let i:Int:=((n+1:Nat):Int)
   have hi:i=(n:Int)+1:=by omega
   have hPrev:∀k:Int,i≤k→k<m→(n%2=0∨k%2=1)→¬S (i-1) k:=by
     intro k hk hkm hp
     have he:i-1=(n:Int):=by omega
     rw[he]
     by_cases hz:n=0
     · subst n;exact grid 0 k (Or.inl (by simp))
     · apply ih k (by omega) (by omega) hkm
       rw[face_height m n k (by omega) hkm (by omega)]
       split <;> omega
   by_cases hOdd:i%2=1
   · apply reject m S h i j hh
     apply two_left
     · exact hPrev j (by omega) hjm (Or.inl (by omega))
     · exact hPrev (j-1) (by omega) (by omega) (Or.inl (by omega))
   · have aux:∀d:Nat,i<m-(d:Int)→m-(d:Int)<m→¬S i (m-(d:Int)):=by
       intro d
       induction d with
       | zero=>omega
       | succ d ihd=>
         intro h1 h2
         let k:=m-((d+1:Nat):Int)
         have hk:k+1=m-(d:Int):=by omega
         have hUp:¬S i (k+1):=by
           rw[hk]
           by_cases hd:d=0
           · subst d;simp;exact grid i m (Or.inr (by simp))
           · exact ihd (by omega) (by omega)
         have h4:height m i k=4:=by rw[face_height m i k (by omega) (by omega) (by omega)];simp[hOdd]
         apply reject m S h i k h4
         by_cases ho:k%2=1
         · exact left_up S i k (hPrev k (by omega) (by omega) (Or.inr ho)) hUp
         · exact diag_up S i k (hPrev (k-1) (by omega) (by omega) (Or.inr (by omega))) hUp
     let d:Nat:=(m-j).toNat
     have hd:m-(d:Int)=j:=by dsimp[d];omega
     have hA:=aux d (by omega) (by omega)
     rwa[hd] at hA
theorem high_absent (m:Int)(S:Int→Int→Prop)(h:Rule m S)(hm:3≤m)(ho:m%2=1)
 (grid:∀ i j,i%m=0∨j%m=0→¬S i j)(i j:Int)(hi:1≤i)(hj:1≤j)(him:i<m)(hjm:j<m)
 (hh:height m i j=4):¬S i j:=by
 by_cases hlt:i<j
 · have hn:((i.toNat:Nat):Int)=i:=by omega
   have ht:=upper_high m S h grid i.toNat j
   rw[hn] at ht
   exact ht hi hlt hjm hh
 · have hne:i≠j:=by
     intro he;subst j
     unfold height at hh
     rw[Int.emod_eq_of_lt (by omega:0≤i) him] at hh
     simp[show i≠0 by omega] at hh
   have hn:((j.toNat:Nat):Int)=j:=by omega
   have hR:=rule_swap m S h (by omega) ho
   have hg:∀x y,x%m=0∨y%m=0→¬swap S x y:=by
     intro x y hg
     exact grid y x hg.symm
   have ht:=upper_high m (swap S) hR hg j.toNat i
   rw[hn] at ht
   apply ht hj (by omega) him
   rw[height_sym m j i (by omega) ho,hh]
theorem diag_height (m i:Int)(hi:1≤i)(him:i<m):height m i i=3:=by
 unfold height
 rw[Int.emod_eq_of_lt (by omega:0≤i) him]
 simp[show i≠0 by omega]
theorem reject_diag (m:Int)(S:Int→Int→Prop)(h:Rule m S)(i:Int)
 (hh:height m i i=3)(hprev:¬S (i-1) (i-1))
 (hp:(¬S (i-1) i∧¬S i (i-1))∨(¬S (i+1) i∧¬S i (i+1))):¬S i i:=by
 intro hs
 have ht:=h i i hs
 unfold missing at ht
 rw[miss_not _ _ _ hprev,hh] at ht
 cases hp with
 | inl hb=>
   rw[miss_not _ _ _ hb.1,miss_not _ _ _ hb.2] at ht
   have a:=miss_nonneg S (i+1) i
   have b:=miss_nonneg S i (i+1)
   have c:=miss_nonneg S (i+1) (i+1)
   omega
 | inr hb=>
   rw[miss_not _ _ _ hb.1,miss_not _ _ _ hb.2] at ht
   have a:=miss_nonneg S (i-1) i
   have b:=miss_nonneg S i (i-1)
   have c:=miss_nonneg S (i+1) (i+1)
   omega
theorem diagonal_absent (m:Int)(S:Int→Int→Prop)(h:Rule m S)(hm:3≤m)(ho:m%2=1)
 (grid:∀ i j,i%m=0∨j%m=0→¬S i j)(n:Nat)(hn:(n:Int)<m):¬S n n:=by
 induction n with
 | zero=>exact grid 0 0 (Or.inl (by simp))
 | succ n ih=>
   let i:Int:=((n+1:Nat):Int)
   have hip:i-1=(n:Int):=by omega
   apply reject_diag m S h i (diag_height m i (by omega) hn)
   · rw[hip];exact ih (by omega)
   · by_cases hp:i%2=1
     · left
       have hL:¬S (i-1) i:=by
         by_cases hz:i=1
         · rw[hz];simp only[Int.reduceSub];exact grid 0 1 (Or.inl (by simp))
         · apply high_absent m S h hm ho grid (i-1) i (by omega) (by omega) (by omega) hn
           rw[face_height m (i-1) i (by omega) hn (by omega)]
           simp[show (i-1)%2≠1 by omega]
       have hR:¬S i (i-1):=by
         by_cases hz:i=1
         · rw[hz];simp only[Int.reduceSub];exact grid 1 0 (Or.inr (by simp))
         · apply high_absent m S h hm ho grid i (i-1) (by omega) (by omega) hn (by omega)
           rw[height_sym m i (i-1) (by omega) ho,face_height m (i-1) i (by omega) hn (by omega)]
           simp[show (i-1)%2≠1 by omega]
       exact ⟨hL,hR⟩
     · right
       have hL:¬S i (i+1):=by
         by_cases hz:i+1=m
         · rw[hz];exact grid i m (Or.inr (by simp))
         · apply high_absent m S h hm ho grid i (i+1) (by omega) (by omega) hn (by omega)
           rw[face_height m i (i+1) (by omega) (by omega) (by omega)]
           simp[hp]
       have hR:¬S (i+1) i:=by
         by_cases hz:i+1=m
         · rw[hz];exact grid m i (Or.inl (by simp))
         · apply high_absent m S h hm ho grid (i+1) i (by omega) (by omega) (by omega) hn
           rw[height_sym m (i+1) i (by omega) ho,face_height m i (i+1) (by omega) (by omega) (by omega)]
           simp[hp]
       exact ⟨hR,hL⟩
theorem interior_only_zero (m:Int)(S:Int→Int→Prop)(h:Rule m S)(hm:3≤m)(ho:m%2=1)
 (grid:∀ i j,i%m=0∨j%m=0→¬S i j)(i j:Int)(hi:0≤i)(hj:0≤j)(him:i≤m)(hjm:j≤m)(hs:S i j):
 ((i<j∧i%2=1∧j%2=0)∨(j<i∧j%2=1∧i%2=0)):=by
 have h1:1≤i:=by
   apply Classical.byContradiction;intro hn
   have he:i=0:=by omega
   subst i
   exact grid 0 j (Or.inl (by simp)) hs
 have h2:1≤j:=by
   apply Classical.byContradiction;intro hn
   have he:j=0:=by omega
   subst j
   exact grid i 0 (Or.inr (by simp)) hs
 have h3:i<m:=by
   apply Classical.byContradiction;intro hn
   have he:i=m:=by omega
   subst i
   exact grid m j (Or.inl (by simp)) hs
 have h4:j<m:=by
   apply Classical.byContradiction;intro hn
   have he:j=m:=by omega
   subst j
   exact grid i m (Or.inr (by simp)) hs
 by_cases hlt:i<j
 · left
   refine ⟨hlt,?_⟩
   apply Classical.byContradiction;intro he
   have hh:height m i j=4:=by rw[face_height m i j h1 h4 hlt];simp[he]
   exact high_absent m S h hm ho grid i j h1 h2 h3 h4 hh hs
 · by_cases he:i=j
   · subst j
     have ht:=diagonal_absent m S h hm ho grid i.toNat (by omega)
     have hI:((i.toNat:Nat):Int)=i:=by omega
     rw[hI] at ht
     exact False.elim (ht hs)
   · right
     refine ⟨by omega,?_⟩
     apply Classical.byContradiction;intro hp
     have hh:height m i j=4:=by rw[height_sym m i j (by omega) ho,face_height m j i h2 h3 (by omega)];simp[hp]
     exact high_absent m S h hm ho grid i j h1 h2 h3 h4 hh hs
theorem interior_empty (m:Int)(S:Int→Int→Prop)(h:Rule m S)(hm:3≤m)(ho:m%2=1)
 (grid:∀ i j,i%m=0∨j%m=0→¬S i j)(i j:Int)(hi:1≤i)(hj:1≤j)(him:i<m)(hjm:j<m):¬S i j:=by
 intro hs
 have hh:=interior_only_zero m S h hm ho grid i j (by omega) (by omega) (by omega) (by omega) hs
 have nb:∀x y:Int,0≤x→x≤m→0≤y→y≤m→S x y→
 (x<y∧x%2=1∧y%2=0)∨(y<x∧y%2=1∧x%2=0):=by
   intro x y h1 h2 h3 h4 hS
   exact interior_only_zero m S h hm ho grid x y h1 h3 h2 h4 hS
 have a:¬S (i+1) j:=by intro hs';have hp:=nb (i+1) j (by omega) (by omega) (by omega) (by omega) hs';omega
 have b:¬S (i-1) j:=by intro hs';have hp:=nb (i-1) j (by omega) (by omega) (by omega) (by omega) hs';omega
 have c:¬S i (j+1):=by intro hs';have hp:=nb i (j+1) (by omega) (by omega) (by omega) (by omega) hs';omega
 have d:¬S i (j-1):=by intro hs';have hp:=nb i (j-1) (by omega) (by omega) (by omega) (by omega) hs';omega
 have e:¬S (i+1) (j+1):=by intro hs';have hp:=nb (i+1) (j+1) (by omega) (by omega) (by omega) (by omega) hs';omega
 have f:¬S (i-1) (j-1):=by intro hs';have hp:=nb (i-1) (j-1) (by omega) (by omega) (by omega) (by omega) hs';omega
 have hz:height m i j=0:=by
   rcases hh with hlt|hgt
   · rw[face_height m i j hi hjm hlt.1];simp[hlt.2]
   · rw[height_sym m i j (by omega) ho,face_height m j i hj him hgt.1];simp[hgt.2]
 have ht:=h i j hs
 unfold missing at ht
 rw[hz,miss_not _ _ _ a,miss_not _ _ _ b,miss_not _ _ _ c,miss_not _ _ _ d,miss_not _ _ _ e,miss_not _ _ _ f] at ht
 omega
theorem some_grid (m:Int)(S:Int→Int→Prop)(h:Rule m S)(hm:3≤m)(ho:m%2=1)
 (hne:∃i j,S i j):∃i j,S i j∧(i%m=0∨j%m=0):=by
 apply Classical.byContradiction;intro hnone
 have hg:∀i j,i%m=0∨j%m=0→¬S i j:=by
   intro i j he hs;exact hnone ⟨i,j,hs,he⟩
 obtain ⟨i,j,hs⟩:=hne
 let T:=shift S m (i/m) (j/m)
 have hR:=rule_shift m S h (by omega) ho (i/m) (j/m)
 have hGrid:∀x y,x%m=0∨y%m=0→¬T x y:=by
   intro x y he
   unfold T shift
   apply hg
   simpa [Int.add_emod] using he
 have hS:T (i%m) (j%m):=by
   unfold T shift
   have hx:i%m+m*(i/m)=i:=Int.emod_add_mul_ediv _ _
   have hy:j%m+m*(j/m)=j:=Int.emod_add_mul_ediv _ _
   rw[hx,hy];exact hs
 have hx:0≤i%m:=Int.emod_nonneg _ (by omega)
 have hy:0≤j%m:=Int.emod_nonneg _ (by omega)
 have hx':i%m<m:=Int.emod_lt_of_pos _ (by omega)
 have hy':j%m<m:=Int.emod_lt_of_pos _ (by omega)
 have hp:=interior_only_zero m T hR hm ho hGrid (i%m) (j%m) hx hy (by omega) (by omega) hS
 have hi:1≤i%m:=by
   by_cases hz:i%m=0
   · exact False.elim (hg i j (Or.inl hz) hs)
   · omega
 have hj:1≤j%m:=by
   by_cases hz:j%m=0
   · exact False.elim (hg i j (Or.inr hz) hs)
   · omega
 exact interior_empty m T hR hm ho hGrid (i%m) (j%m) hi hj hx' hy' hS
theorem some_junction (m:Int)(S:Int→Int→Prop)(h:Rule m S)(hm:3≤m)(ho:m%2=1)
 (hne:∃i j,S i j):∃p q:Int,S (m*p) (m*q):=by
 obtain ⟨i,j,hs,hg⟩:=some_grid m S h hm ho hne
 let T:=shift S m (i/m) (j/m)
 have hR:=rule_shift m S h (by omega) ho (i/m) (j/m)
 have hS:T (i%m) (j%m):=by
   unfold T shift
   rw[Int.emod_add_mul_ediv,Int.emod_add_mul_ediv];exact hs
 have hx:0≤i%m:=Int.emod_nonneg _ (by omega)
 have hy:0≤j%m:=Int.emod_nonneg _ (by omega)
 have hx':i%m<m:=Int.emod_lt_of_pos _ (by omega)
 have hy':j%m<m:=Int.emod_lt_of_pos _ (by omega)
 have h0:T 0 0:=by
   cases hg with
   | inl he=>
     rw[he] at hS
     have hN:(((j%m).toNat:Nat):Int)=j%m:=by omega
     apply axis_to_zero m T hR (by omega) (j%m).toNat (by omega)
     rwa[hN]
   | inr he=>
     rw[he] at hS
     have hN:(((i%m).toNat:Nat):Int)=i%m:=by omega
     apply axis_to_zero m (swap T) (rule_swap m T hR (by omega) ho) (by omega) (i%m).toNat (by omega)
     rw[hN];exact hS
 refine ⟨i/m,j/m,?_⟩
 unfold T shift at h0
 simpa using h0
theorem vertical_cross (m:Int)(S:Int→Int→Prop)(h:Rule m S)(hm:3≤m)(ho:m%2=1)(hs:S 0 0)
 (n:Nat):S 0 (m*(n:Int))∧S 0 (-(m*(n:Int))):=by
 induction n with
 | zero=>simpa using And.intro hs hs
 | succ n ih=>
   let T:=shift S m 0 (n:Int)
   let U:=shift S m 0 (-(n:Int))
   have hT:T 0 0:=by unfold T shift;simpa using ih.1
   have hU:U 0 0:=by unfold U shift;simpa [Int.mul_neg] using ih.2
   have ht:=(junction_step m T (rule_shift m S h (by omega) ho 0 n) hm ho hT).2.2.1
   have hu:=(junction_step m U (rule_shift m S h (by omega) ho 0 (-(n:Int))) hm ho hU).2.2.2
   change S (0+m*0) (m+m*(n:Int)) at ht
   change S (0+m*0) (-m+m*(-(n:Int))) at hu
   simp only[Int.mul_zero,Int.add_zero] at ht hu
   constructor
   · have he:m*((n+1:Nat):Int)=m+m*(n:Int):=by grind
     rwa[he]
   · have he:-(m*((n+1:Nat):Int))= -m+m*(-(n:Int)):=by grind
     rwa[he]
theorem full_cross (m:Int)(S:Int→Int→Prop)(h:Rule m S)(hm:3≤m)(ho:m%2=1)(hne:∃i j,S i j):
 ∃p q:Int,∀n:Nat,S (m*p+m*(n:Int)) (m*q)∧S (m*p-m*(n:Int)) (m*q)∧
 S (m*p) (m*q+m*(n:Int))∧S (m*p) (m*q-m*(n:Int)):=by
 obtain ⟨p,q,hs⟩:=some_junction m S h hm ho hne
 let T:=shift S m p q
 have hR:=rule_shift m S h (by omega) ho p q
 have hT:T 0 0:=by unfold T shift;simpa using hs
 refine ⟨p,q,?_⟩
 intro n
 have hv:=vertical_cross m T hR hm ho hT n
 have hh:=vertical_cross m (swap T) (rule_swap m T hR (by omega) ho) hm ho hT n
 unfold swap T shift at hv hh
 simp only[Int.zero_add] at hv hh
 grind
end TriangularFace
#print axioms TriangularFace.full_cross
#print axioms TriangularFace.interior_empty
#print axioms TriangularFace.diagonal_absent
#print axioms TriangularFace.upper_high

