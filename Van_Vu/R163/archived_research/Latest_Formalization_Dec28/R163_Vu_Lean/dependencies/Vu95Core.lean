import OneCopyHeralded
namespace Vu95Core
open OneCopyHeralded
abbrev Mask (m:Nat) := Fin m→Fin m→Bool
def sign (b:Bool) : Rat := if b then 1 else -1
def A {m:Nat} (a:Mask m) (i j:Fin m) := sign (a i j)
def B {m:Nat} (a b:Mask m) (i j:Fin m) := if i≤j then sign (b i j) else -sign (a i j)
def C {m:Nat} (a b:Mask m) (i j:Fin m) := if i≤j then sign (a i j) else sign (b i j)
def D {m:Nat} (b:Mask m) (i j:Fin m) := if i≤j then sign (b i j) else -sign (b i j)
def U {m:Nat} (a b:Mask m) (i j:Fin m) := A a i j+B a b i j
def L {m:Nat} (a b:Mask m) (i j:Fin m) := D b i j-B a b i j
def mv {m:Nat} (M:Fin m→Fin m→Rat) (v:Fin m→Rat) (i:Fin m) := sumFin (fun j=>M i j*v j)

theorem sign_values (b:Bool):sign b=1∨sign b=-1 := by cases b <;> simp [sign]
theorem sign_inj {a b:Bool} (h:sign a=sign b):a=b := by cases a <;> cases b <;> simp [sign] at * <;> grind
theorem upper {m:Nat} (a b:Mask m) (i j:Fin m) (h:j<i) : U a b i j=0 := by
  have hh:¬i≤j := by omega
  simp [U,A,B,hh];grind
theorem lower {m:Nat} (a b:Mask m) (i j:Fin m) (h:i≤j) : L a b i j=0 := by
  simp [L,D,B,h,sign];grind
theorem rows_equal {m:Nat} (a b:Mask m) (i j:Fin m) : C a b i j+D b i j=U a b i j := by
  by_cases h:i≤j <;> simp [C,D,U,A,B,h] <;> grind
theorem masks_injective {m:Nat} (a b a' b':Mask m)
    (hA:A a=A a') (hB:B a b=B a' b') (hC:C a b=C a' b') : a=a'∧b=b' := by
  constructor
  · funext i j
    exact sign_inj (congrFun (congrFun hA i) j)
  · funext i j
    apply sign_inj
    by_cases h:i≤j
    · simpa [B,h] using congrFun (congrFun hB i) j
    · simpa [C,h] using congrFun (congrFun hC i) j

theorem mv_add_matrix {m:Nat} (M N:Fin m→Fin m→Rat) (v:Fin m→Rat) (i:Fin m) :
    mv (fun i j=>M i j+N i j) v i=mv M v i+mv N v i := by
  unfold mv
  have h:(fun j=>(M i j+N i j)*v j)=fun j=>M i j*v j+N i j*v j := by funext j;grind
  rw [h,sumFin_add]
theorem mv_add_vector {m:Nat} (M:Fin m→Fin m→Rat) (v w:Fin m→Rat) (i:Fin m) :
    mv M (fun j=>v j+w j) i=mv M v i+mv M w i := by
  unfold mv
  have h:(fun j=>M i j*(v j+w j))=fun j=>M i j*v j+M i j*w j := by funext j;grind
  rw [h,sumFin_add]
theorem mv_sub_matrix {m:Nat} (M N:Fin m→Fin m→Rat) (v:Fin m→Rat) (i:Fin m) :
    mv (fun i j=>M i j-N i j) v i=mv M v i-mv N v i := by
  unfold mv
  have h:(fun j=>(M i j-N i j)*v j)=fun j=>M i j*v j+(-1)*(N i j*v j) := by funext j;grind
  rw [h,sumFin_add,sumFin_scale]
  grind
theorem even_intertwining {m:Nat} (a b:Mask m) (v w:Fin m→Rat) (i:Fin m) :
    mv (A a) v i+mv (B a b) (fun j=>v j+w j) i=mv (U a b) v i+mv (B a b) w i ∧
    mv (C a b) v i+mv (D b) (fun j=>v j+w j) i=
      mv (U a b) v i+mv (B a b) w i+mv (L a b) w i := by
  have hu : mv (U a b) v i=mv (A a) v i+mv (B a b) v i := mv_add_matrix _ _ _ _
  have hl : mv (L a b) w i=mv (D b) w i-mv (B a b) w i := mv_sub_matrix _ _ _ _
  have hm:(fun i j=>C a b i j+D b i j)=U a b := by funext i j;exact rows_equal _ _ _ _
  have hh:=mv_add_matrix (C a b) (D b) v i
  rw [hm] at hh
  rw [mv_add_vector,mv_add_vector]
  constructor <;> grind


theorem strict_lower_zero {m:Nat} (M:Fin m→Fin m→Rat) (v:Fin m→Rat) (lam:Rat)
    (hM:∀i j,i≤j→M i j=0) (hl:lam≠0) (he:∀i,mv M v i=lam*v i) :
    ∀i,v i=0 := by
  have h : ∀ k:Nat,∀i:Fin m,i.val=k→v i=0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i hi
      have hz:(fun j=>M i j*v j)=(fun (_:Fin m)=>0) := by
        funext j
        by_cases hj:i≤j
        · rw [hM i j hj];grind
        · have hj':j.val<k := by omega
          rw [ih j.val hj' j rfl]
          grind
      have hh:=he i
      unfold mv at hh
      rw [hz,sumFin_const] at hh
      grind
  intro i
  exact h i.val i rfl

theorem upper_zero {m:Nat} (M:Fin m→Fin m→Rat) (v:Fin m→Rat) (lam:Rat)
    (hM:∀i j,j<i→M i j=0) (hl:∀i,M i i≠lam) (he:∀i,mv M v i=lam*v i) :
    ∀i,v i=0 := by
  have h : ∀ k:Nat,∀i:Fin m,m-i.val=k→v i=0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i hi
      have hz:(fun j=>M i j*v j)=(fun j=>if i=j then M i i*v i else 0) := by
        funext j
        by_cases hj:i=j
        · subst j; simp
        · rw [if_neg hj]
          by_cases hj0:j<i
          · rw [hM i j hj0];grind
          · have hj':i.val<j.val := by
              have ht:i.val≠j.val:=fun heq=>hj (Fin.ext heq)
              omega
            have hh:m-j.val<k := by have hh:=j.isLt;omega
            rw [ih (m-j.val) hh j rfl]
            grind
      have hh:=he i
      unfold mv at hh
      rw [hz,sumFin_except] at hh
      have hn:=hl i
      grind
  intro i
  exact h (m-i.val) i rfl

def evenEigen {m:Nat} (a b:Mask m) (v w:Fin m→Rat) (lam:Rat) : Prop :=
    (∃i,v i≠0 ∨ w i≠0) ∧
    ∀i, mv (A a) v i+mv (B a b) w i=lam*v i ∧
        mv (C a b) v i+mv (D b) w i=lam*w i

theorem even_eigen_integral {m:Nat} (a b:Mask m) (v w:Fin m→Rat) (lam:Rat)
    (he:evenEigen a b v w lam) :
    lam=0 ∨ lam=2 ∨ lam=-2 := by
  let y:Fin m→Rat:=fun i=>w i-v i
  have hw:w=(fun i=>v i+y i) := by funext i;dsimp [y];grind
  have hsys : ∀i,mv (U a b) v i+mv (B a b) y i=lam*v i ∧
    mv (L a b) y i=lam*y i := by
    intro i
    have hh:=he.2 i
    rw [show mv (B a b) w i=mv (B a b) (fun j=>v j+y j) i by rw [←hw],
      show mv (D b) w i=mv (D b) (fun j=>v j+y j) i by rw [←hw]] at hh
    have h:=even_intertwining a b v y i
    have hy:w i=v i+y i := congrFun hw i
    constructor <;> grind
  by_cases h0:lam=0
  · exact Or.inl h0
  have hy0:=strict_lower_zero (L a b) y lam (lower a b) h0 (fun i=>(hsys i).2)
  have hu : ∀i,mv (U a b) v i=lam*v i := by
    intro i
    have hh:mv (B a b) y i=0 := by
      unfold mv
      have h:(fun j=>B a b i j*y j)=(fun _=>0) := by funext j;rw [hy0 j];grind
      rw [h,sumFin_const];grind
    have h:=(hsys i).1
    grind
  by_cases hd:∃i,U a b i i=lam
  · obtain ⟨i,hi⟩:=hd
    have hA:=sign_values (a i i)
    have hB:=sign_values (b i i)
    simp [U,A,B] at hi
    grind
  · have hn:∀i,U a b i i≠lam := by intro i hi; exact hd ⟨i,hi⟩
    have hv0:=upper_zero (U a b) v lam (upper a b) hn hu
    obtain ⟨i,hi⟩:=he.1
    have h:=congrFun hw i
    grind


def oddEigen {m:Nat} (a b:Mask m) (p q:Fin m→Bool) (z:Bool)
    (v w:Fin m→Rat) (t lam:Rat) : Prop :=
    (t≠0 ∨ ∃i,v i≠0∨w i≠0) ∧
    (∀i,mv (A a) v i+mv (B a b) w i+sign (p i)*t=lam*v i ∧
        mv (C a b) v i+mv (D b) w i+sign (p i)*t=lam*w i) ∧
    sumFin (fun j=>sign (q j)*(v j-w j))+sign z*t=lam*t

theorem odd_eigen_integral {m:Nat} (a b:Mask m) (p q:Fin m→Bool) (z:Bool)
    (v w:Fin m→Rat) (t lam:Rat) (he:oddEigen a b p q z v w t lam) :
    lam=0 ∨ lam=2 ∨ lam=-2 ∨ lam=1 ∨ lam=-1 := by
  let y:Fin m→Rat:=fun i=>w i-v i
  have hw:w=(fun i=>v i+y i) := by funext i;dsimp [y];grind
  have hsys : ∀i,mv (U a b) v i+mv (B a b) y i+sign (p i)*t=lam*v i ∧
    mv (L a b) y i=lam*y i := by
    intro i
    have hh:=he.2.1 i
    rw [show mv (B a b) w i=mv (B a b) (fun j=>v j+y j) i by rw [←hw],
      show mv (D b) w i=mv (D b) (fun j=>v j+y j) i by rw [←hw]] at hh
    have h:=even_intertwining a b v y i
    have hy:w i=v i+y i := congrFun hw i
    constructor <;> grind
  by_cases h0:lam=0
  · exact Or.inl h0
  have hy0:=strict_lower_zero (L a b) y lam (lower a b) h0 (fun i=>(hsys i).2)
  have hwv:∀i,w i=v i := by intro i;have hh:=congrFun hw i;rw [hy0 i] at hh;grind
  have hlast:=he.2.2
  have hz:(fun j=>sign (q j)*(v j-w j))=(fun (_:Fin m)=>0) := by
    funext j;rw [hwv j];grind
  rw [hz,sumFin_const] at hlast
  by_cases ht:t=0
  · have hu : ∀i,mv (U a b) v i=lam*v i := by
      intro i
      have hh:mv (B a b) y i=0 := by
        unfold mv
        have h:(fun j=>B a b i j*y j)=(fun _=>0) := by funext j;rw [hy0 j];grind
        rw [h,sumFin_const];grind
      have h:=(hsys i).1
      grind
    by_cases hd:∃i,U a b i i=lam
    · obtain ⟨i,hi⟩:=hd
      have hA:=sign_values (a i i)
      have hB:=sign_values (b i i)
      simp [U,A,B] at hi
      grind
    · have hn:∀i,U a b i i≠lam := by intro i hi;exact hd ⟨i,hi⟩
      have hv0:=upper_zero (U a b) v lam (upper a b) hn hu
      rcases he.1 with h|h
      · exact False.elim (h ht)
      · obtain ⟨i,hi⟩:=h
        have heq:=hwv i
        have hvi:=hv0 i
        grind
  · have hsign:=sign_values z
    grind

theorem all_order_count_exponents (m:Nat) :
    ((2*m)*(2*m)+1)/2=2*m*m ∧
    ((2*m+1)*(2*m+1)+1)/2=2*m*m+2*m+1 := by
  have h1:(2*m)*(2*m)+1=2*(2*m*m)+1:=by grind
  have h2:(2*m+1)*(2*m+1)+1=2*(2*m*m+2*m+1):=by grind
  rw [h1,h2]
  omega

#print axioms sign_values
#print axioms sign_inj
#print axioms upper
#print axioms lower
#print axioms rows_equal
#print axioms masks_injective
#print axioms mv_add_matrix
#print axioms mv_add_vector
#print axioms mv_sub_matrix
#print axioms even_intertwining
#print axioms strict_lower_zero
#print axioms upper_zero
#print axioms even_eigen_integral
#print axioms odd_eigen_integral
#print axioms all_order_count_exponents
end Vu95Core

