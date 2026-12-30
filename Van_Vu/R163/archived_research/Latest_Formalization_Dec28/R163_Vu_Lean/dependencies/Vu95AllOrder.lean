import Vu95Core
namespace Vu95Count
open Vu95Core
def pairList (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))
theorem map_nodup (f : α → β) (hf : ∀ a b, f a = f b → a=b) (xs : List α) (h : xs.Nodup) :
    (xs.map f).Nodup :=
  List.Pairwise.map f (fun a b hab he => hab (hf a b he)) h
theorem pair_length (xs : List α) (ys : List β) :
    (pairList xs ys).length=xs.length*ys.length := by
  induction xs with
  | nil => simp [pairList]
  | cons x xs ih =>
    simp [pairList,List.flatMap_cons,Nat.add_mul] at *
    omega
theorem pair_nodup (xs : List α) (ys : List β) (hx:xs.Nodup) (hy:ys.Nodup) :
    (pairList xs ys).Nodup := by
  induction xs with
  | nil => simp [pairList]
  | cons x xs ih =>
    have hx' := List.nodup_cons.mp hx
    change (ys.map (fun y => (x,y)) ++ pairList xs ys).Nodup
    rw [List.nodup_append]
    refine ⟨map_nodup _ (fun a b h => congrArg Prod.snd h) ys hy, ih hx'.2, ?_⟩
    intro a ha b hb hab
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp ha
    obtain ⟨x',hx'',h⟩ := List.mem_flatMap.mp hb
    obtain ⟨y',_,rfl⟩ := List.mem_map.mp h
    have he : x=x' := congrArg Prod.fst hab
    exact hx'.1 (he.symm ▸ hx'')
def consVec {n:Nat} (a:α) (v:Fin n→α) : Fin (n+1)→α := Fin.cases a v
theorem consVec_inj {n:Nat} (a b:α) (v w:Fin n→α)
    (h:consVec a v=consVec b w) : (a,v)=(b,w) := by
  have h0:=congrFun h 0
  have hs: v=w := by
    funext i
    have hh:=congrFun h i.succ
    simpa [consVec] using hh
  simp [consVec] at h0
  exact Prod.ext h0 hs
def enumVec (xs:List α) : (n:Nat)→List (Fin n→α)
  | 0 => [Fin.elim0]
  | n+1 => (pairList xs (enumVec xs n)).map (fun p=>consVec p.1 p.2)
theorem enumVec_length (xs:List α) (n:Nat) : (enumVec xs n).length=xs.length^n := by
  induction n with
  | zero => simp [enumVec]
  | succ n ih => simp [enumVec,pair_length,ih,Nat.pow_succ,Nat.mul_comm]
theorem enumVec_nodup (xs:List α) (n:Nat) (h:xs.Nodup) : (enumVec xs n).Nodup := by
  induction n with
  | zero => simp [enumVec]
  | succ n ih =>
    unfold enumVec
    apply map_nodup _ _ _ (pair_nodup _ _ h ih)
    intro a b hh
    exact consVec_inj _ _ _ _ hh

theorem pair_mem (xs:List α) (ys:List β) (a:α) (b:β) (ha:a∈xs) (hb:b∈ys) :
    (a,b)∈pairList xs ys := by
  apply List.mem_flatMap.mpr
  exact ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
theorem enumVec_complete (xs:List α) (h:∀a:α,a∈xs) (n:Nat) (v:Fin n→α) :
    v∈enumVec xs n := by
  induction n with
  | zero =>
    have hh:v=Fin.elim0 := by funext i;exact Fin.elim0 i
    simp [enumVec,hh]
  | succ n ih =>
    unfold enumVec
    apply List.mem_map.mpr
    refine ⟨(v 0,fun i=>v i.succ),pair_mem _ _ _ _ (h _) (ih _),?_⟩
    funext i
    induction i using Fin.cases <;> simp [consVec]
def bits : List Bool := [false,true]
def masks (m:Nat) : List (Mask m) := enumVec (enumVec bits m) m
theorem masks_length (m:Nat) : (masks m).length=2^(m*m) := by
  simp [masks,enumVec_length,bits,Nat.pow_mul]
theorem masks_nodup (m:Nat) : (masks m).Nodup := enumVec_nodup _ _ (enumVec_nodup _ _ (by decide))


end Vu95Count

namespace Vu95Generic
open Lean.Grind
variable {K:Type} [Field K]
def sumFin {n:Nat} (f:Fin n→K) : K := ((List.finRange n).map f).sum
theorem sumList_zero {α:Type} (xs:List α) : (xs.map (fun _=>(0:K))).sum=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih];grind
theorem sumFin_const (q:Nat) : sumFin (fun (_:Fin q)=>(0:K))=0 := sumList_zero _
theorem sumList_add {α:Type} (xs:List α) (f g:α→K) :
    (xs.map (fun x=>f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp;grind
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih];grind
theorem sumList_scale {α:Type} (xs:List α) (a:K) (f:α→K) :
    (xs.map (fun x=>a*f x)).sum=a*(xs.map f).sum := by
  induction xs with
  | nil=>simp;grind
  | cons x xs ih=>simp only [List.map_cons,List.sum_cons,ih];grind
theorem sumFin_add {q:Nat} (f g:Fin q→K) :
    sumFin (fun x=>f x+g x)=sumFin f+sumFin g := sumList_add _ _ _
theorem sumFin_scale {q:Nat} (a:K) (f:Fin q→K) :
    sumFin (fun x=>a*f x)=a*sumFin f := sumList_scale _ _ _
theorem sumList_except_absent {q:Nat} (xs:List (Fin q)) (x:Fin q) (a:K) (h:x∉xs) :
    (xs.map (fun z=>if x=z then a else 0)).sum=0 := by
  induction xs with
  | nil=>rfl
  | cons y ys ih=>
    have hy:x≠y:=by intro hh;apply h; simp [hh]
    have hm:x∉ys:=by intro hh;apply h;exact List.mem_cons_of_mem _ hh
    rw [List.map_cons,List.sum_cons,ih hm]
    simp only [hy,if_false]
    grind
theorem sumList_except_once {q:Nat} (xs:List (Fin q)) (x:Fin q) (a:K)
    (hn:xs.Nodup) (hm:x∈xs) :
    (xs.map (fun z=>if x=z then a else 0)).sum=a := by
  induction xs with
  | nil=>simp at hm
  | cons y ys ih=>
    have hh:=List.nodup_cons.mp hn
    by_cases hx:x=y
    · subst y
      have he:=sumList_except_absent ys x a hh.1
      rw [List.map_cons,List.sum_cons,he]
      grind
    · have ht:x∈ys:=by simpa [List.mem_cons,hx] using hm
      rw [List.map_cons,List.sum_cons,ih hh.2 ht]
      simp only [hx,if_false]
      grind
theorem sumFin_except {q:Nat} (x:Fin q) (a:K) :
    sumFin (fun z=>if x=z then a else 0)=a := by
  unfold sumFin
  exact sumList_except_once _ _ _ (List.nodup_finRange _) (List.mem_finRange _)

abbrev Mask (m:Nat) := Fin m→Fin m→Bool
def sign (b:Bool) : K := if b then 1 else -1
def A {m:Nat} (a:Mask m) (i j:Fin m) : K := sign (K:=K) (a i j)
def B {m:Nat} (a b:Mask m) (i j:Fin m) : K := if i≤j then sign (K:=K) (b i j) else -sign (K:=K) (a i j)
def C {m:Nat} (a b:Mask m) (i j:Fin m) : K := if i≤j then sign (K:=K) (a i j) else sign (K:=K) (b i j)
def D {m:Nat} (b:Mask m) (i j:Fin m) : K := if i≤j then sign (K:=K) (b i j) else -sign (K:=K) (b i j)
def U {m:Nat} (a b:Mask m) (i j:Fin m) : K := A (K:=K) a i j+B (K:=K) a b i j
def L {m:Nat} (a b:Mask m) (i j:Fin m) : K := D (K:=K) b i j-B (K:=K) a b i j
def mv {m:Nat} (M:Fin m→Fin m→K) (v:Fin m→K) (i:Fin m) := sumFin (fun j=>M i j*v j)

theorem sign_values (b:Bool):sign (K:=K) b=1∨sign (K:=K) b=-1 := by cases b <;> simp [sign]
theorem upper {m:Nat} (a b:Mask m) (i j:Fin m) (h:j<i) : U (K:=K) a b i j=0 := by
  have hh:¬i≤j := by omega
  simp [U,A,B,hh];grind
theorem lower {m:Nat} (a b:Mask m) (i j:Fin m) (h:i≤j) : L (K:=K) a b i j=0 := by
  simp [L,D,B,h,sign];grind
theorem rows_equal {m:Nat} (a b:Mask m) (i j:Fin m) : C (K:=K) a b i j+D (K:=K) b i j=U (K:=K) a b i j := by
  by_cases h:i≤j <;> simp [C,D,U,A,B,h] <;> grind
theorem mv_add_matrix {m:Nat} (M N:Fin m→Fin m→K) (v:Fin m→K) (i:Fin m) :
    mv (fun i j=>M i j+N i j) v i=mv M v i+mv N v i := by
  unfold mv
  have h:(fun j=>(M i j+N i j)*v j)=fun j=>M i j*v j+N i j*v j := by funext j;grind
  rw [h,sumFin_add]
theorem mv_add_vector {m:Nat} (M:Fin m→Fin m→K) (v w:Fin m→K) (i:Fin m) :
    mv M (fun j=>v j+w j) i=mv M v i+mv M w i := by
  unfold mv
  have h:(fun j=>M i j*(v j+w j))=fun j=>M i j*v j+M i j*w j := by funext j;grind
  rw [h,sumFin_add]
theorem mv_sub_matrix {m:Nat} (M N:Fin m→Fin m→K) (v:Fin m→K) (i:Fin m) :
    mv (fun i j=>M i j-N i j) v i=mv M v i-mv N v i := by
  unfold mv
  have h:(fun j=>(M i j-N i j)*v j)=fun j=>M i j*v j+(-1)*(N i j*v j) := by funext j;grind
  rw [h,sumFin_add,sumFin_scale]
  grind
theorem even_intertwining {m:Nat} (a b:Mask m) (v w:Fin m→K) (i:Fin m) :
    mv (A (K:=K) a) v i+mv (B (K:=K) a b) (fun j=>v j+w j) i=mv (U (K:=K) a b) v i+mv (B (K:=K) a b) w i ∧
    mv (C (K:=K) a b) v i+mv (D (K:=K) b) (fun j=>v j+w j) i=
      mv (U (K:=K) a b) v i+mv (B (K:=K) a b) w i+mv (L (K:=K) a b) w i := by
  have hu : mv (U (K:=K) a b) v i=mv (A (K:=K) a) v i+mv (B (K:=K) a b) v i := mv_add_matrix _ _ _ _
  have hl : mv (L (K:=K) a b) w i=mv (D (K:=K) b) w i-mv (B (K:=K) a b) w i := mv_sub_matrix _ _ _ _
  have hm:(fun i j=>C (K:=K) a b i j+D (K:=K) b i j)=U (K:=K) a b := by funext i j;exact rows_equal _ _ _ _
  have hh:=mv_add_matrix (C (K:=K) a b) (D (K:=K) b) v i
  rw [hm] at hh
  rw [mv_add_vector,mv_add_vector]
  constructor <;> grind


theorem strict_lower_zero {m:Nat} (M:Fin m→Fin m→K) (v:Fin m→K) (lam:K)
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

theorem upper_zero {m:Nat} (M:Fin m→Fin m→K) (v:Fin m→K) (lam:K)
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

def evenEigen {m:Nat} (a b:Mask m) (v w:Fin m→K) (lam:K) : Prop :=
    (∃i,v i≠0 ∨ w i≠0) ∧
    ∀i, mv (A (K:=K) a) v i+mv (B (K:=K) a b) w i=lam*v i ∧
        mv (C (K:=K) a b) v i+mv (D (K:=K) b) w i=lam*w i

theorem even_eigen_integral {m:Nat} (a b:Mask m) (v w:Fin m→K) (lam:K)
    (he:evenEigen a b v w lam) :
    lam=0 ∨ lam=2 ∨ lam=-2 := by
  let y:Fin m→K:=fun i=>w i-v i
  have hw:w=(fun i=>v i+y i) := by funext i;dsimp [y];grind
  have hsys : ∀i,mv (U (K:=K) a b) v i+mv (B (K:=K) a b) y i=lam*v i ∧
    mv (L (K:=K) a b) y i=lam*y i := by
    intro i
    have hh:=he.2 i
    rw [show mv (B (K:=K) a b) w i=mv (B (K:=K) a b) (fun j=>v j+y j) i by rw [←hw],
      show mv (D (K:=K) b) w i=mv (D (K:=K) b) (fun j=>v j+y j) i by rw [←hw]] at hh
    have h:=even_intertwining a b v y i
    have hy:w i=v i+y i := congrFun hw i
    constructor <;> grind
  by_cases h0:lam=0
  · exact Or.inl h0
  have hy0:=strict_lower_zero (L (K:=K) a b) y lam (lower a b) h0 (fun i=>(hsys i).2)
  have hu : ∀i,mv (U (K:=K) a b) v i=lam*v i := by
    intro i
    have hh:mv (B (K:=K) a b) y i=0 := by
      unfold mv
      have h:(fun j=>B (K:=K) a b i j*y j)=(fun _=>0) := by funext j;rw [hy0 j];grind
      rw [h,sumFin_const]
    have h:=(hsys i).1
    grind
  by_cases hd:∃i,U (K:=K) a b i i=lam
  · obtain ⟨i,hi⟩:=hd
    have hA:=sign_values (K:=K) (a i i)
    have hB:=sign_values (K:=K) (b i i)
    simp [U,A,B] at hi
    grind
  · have hn:∀i,U (K:=K) a b i i≠lam := by intro i hi; exact hd ⟨i,hi⟩
    have hv0:=upper_zero (U (K:=K) a b) v lam (upper a b) hn hu
    obtain ⟨i,hi⟩:=he.1
    have h:=congrFun hw i
    grind


def oddEigen {m:Nat} (a b:Mask m) (p q:Fin m→Bool) (z:Bool)
    (v w:Fin m→K) (t lam:K) : Prop :=
    (t≠0 ∨ ∃i,v i≠0∨w i≠0) ∧
    (∀i,mv (A (K:=K) a) v i+mv (B (K:=K) a b) w i+sign (K:=K) (p i)*t=lam*v i ∧
        mv (C (K:=K) a b) v i+mv (D (K:=K) b) w i+sign (K:=K) (p i)*t=lam*w i) ∧
    sumFin (fun j=>sign (K:=K) (q j)*(v j-w j))+sign (K:=K) z*t=lam*t

theorem odd_eigen_integral {m:Nat} (a b:Mask m) (p q:Fin m→Bool) (z:Bool)
    (v w:Fin m→K) (t lam:K) (he:oddEigen a b p q z v w t lam) :
    lam=0 ∨ lam=2 ∨ lam=-2 ∨ lam=1 ∨ lam=-1 := by
  let y:Fin m→K:=fun i=>w i-v i
  have hw:w=(fun i=>v i+y i) := by funext i;dsimp [y];grind
  have hsys : ∀i,mv (U (K:=K) a b) v i+mv (B (K:=K) a b) y i+sign (K:=K) (p i)*t=lam*v i ∧
    mv (L (K:=K) a b) y i=lam*y i := by
    intro i
    have hh:=he.2.1 i
    rw [show mv (B (K:=K) a b) w i=mv (B (K:=K) a b) (fun j=>v j+y j) i by rw [←hw],
      show mv (D (K:=K) b) w i=mv (D (K:=K) b) (fun j=>v j+y j) i by rw [←hw]] at hh
    have h:=even_intertwining a b v y i
    have hy:w i=v i+y i := congrFun hw i
    constructor <;> grind
  by_cases h0:lam=0
  · exact Or.inl h0
  have hy0:=strict_lower_zero (L (K:=K) a b) y lam (lower a b) h0 (fun i=>(hsys i).2)
  have hwv:∀i,w i=v i := by intro i;have hh:=congrFun hw i;rw [hy0 i] at hh;grind
  have hlast:=he.2.2
  have hz:(fun j=>sign (K:=K) (q j)*(v j-w j))=(fun (_:Fin m)=>0) := by
    funext j;rw [hwv j];grind
  rw [hz,sumFin_const] at hlast
  by_cases ht:t=0
  · have hu : ∀i,mv (U (K:=K) a b) v i=lam*v i := by
      intro i
      have hh:mv (B (K:=K) a b) y i=0 := by
        unfold mv
        have h:(fun j=>B (K:=K) a b i j*y j)=(fun _=>0) := by funext j;rw [hy0 j];grind
        rw [h,sumFin_const]
      have h:=(hsys i).1
      grind
    by_cases hd:∃i,U (K:=K) a b i i=lam
    · obtain ⟨i,hi⟩:=hd
      have hA:=sign_values (K:=K) (a i i)
      have hB:=sign_values (K:=K) (b i i)
      simp [U,A,B] at hi
      grind
    · have hn:∀i,U (K:=K) a b i i≠lam := by intro i hi;exact hd ⟨i,hi⟩
      have hv0:=upper_zero (U (K:=K) a b) v lam (upper a b) hn hu
      rcases he.1 with h|h
      · exact False.elim (h ht)
      · obtain ⟨i,hi⟩:=h
        have heq:=hwv i
        have hvi:=hv0 i
        grind
  · have hsign:=sign_values (K:=K) z
    grind


open Vu95Count (pairList map_nodup pair_length pair_nodup enumVec enumVec_length enumVec_nodup bits masks masks_length masks_nodup)
theorem sign_inj (hc₀:(1:K)≠-1) {a b:Bool} (h:sign (K:=K) a=sign (K:=K) b):a=b := by cases a <;> cases b <;> simp [sign] at * <;> grind
theorem masks_injective (hc₀:(1:K)≠-1) {m:Nat} (a b a' b':Mask m)
    (hA:A (K:=K) a=A (K:=K) a') (hB:B (K:=K) a b=B (K:=K) a' b') (hC:C (K:=K) a b=C (K:=K) a' b') : a=a'∧b=b' := by
  constructor
  · funext i j
    exact sign_inj hc₀ (congrFun (congrFun hA i) j)
  · funext i j
    apply sign_inj hc₀
    by_cases h:i≤j
    · simpa [B,h] using congrFun (congrFun hB i) j
    · simpa [C,h] using congrFun (congrFun hC i) j

abbrev EvenIndex (m:Nat) := Sum (Fin m) (Fin m)
abbrev OddIndex (m:Nat) := Sum (EvenIndex m) Unit
def evenMat (a b:Mask m) : EvenIndex m→EvenIndex m→K
  | .inl i,.inl j => A (K:=K) a i j
  | .inl i,.inr j => B (K:=K) a b i j
  | .inr i,.inl j => C (K:=K) a b i j
  | .inr i,.inr j => D (K:=K) b i j
def oddMat (a b:Mask m) (p q:Fin m→Bool) (z:Bool) : OddIndex m→OddIndex m→K
  | .inl i,.inl j => evenMat (K:=K) a b i j
  | .inl (.inl i),.inr _ => sign (K:=K) (p i)
  | .inl (.inr i),.inr _ => sign (K:=K) (p i)
  | .inr _,.inl (.inl j) => sign (K:=K) (q j)
  | .inr _,.inl (.inr j) => -sign (K:=K) (q j)
  | .inr _,.inr _ => sign (K:=K) z
theorem evenMat_inj (a b c d:Mask m) (hc₀:(1:K)≠-1) (h:evenMat (K:=K) a b=evenMat (K:=K) c d) : (a,b)=(c,d) := by
  obtain ⟨ha,hb⟩:=masks_injective hc₀ a b c d
    (funext fun i=>funext fun j=>congrFun (congrFun h (.inl i)) (.inl j))
    (funext fun i=>funext fun j=>congrFun (congrFun h (.inl i)) (.inr j))
    (funext fun i=>funext fun j=>congrFun (congrFun h (.inr i)) (.inl j))
  exact Prod.ext ha hb
theorem oddMat_inj (a b c d:Mask m) (p q p' q':Fin m→Bool) (z z':Bool)
    (hc₀:(1:K)≠-1) (h:oddMat (K:=K) a b p q z=oddMat (K:=K) c d p' q' z') :
    ((a,b),(p,q),z)=((c,d),(p',q'),z') := by
  have hh:=evenMat_inj a b c d hc₀ (funext fun i=>funext fun j=>congrFun (congrFun h (.inl i)) (.inl j))
  have hp:p=p' := by
    funext i
    exact sign_inj hc₀ (congrFun (congrFun h (.inl (.inl i))) (.inr ()))
  have hq:q=q' := by
    funext j
    exact sign_inj hc₀ (congrFun (congrFun h (.inr ())) (.inl (.inl j)))
  have hz:z=z' := sign_inj hc₀ (congrFun (congrFun h (.inr ())) (.inr ()))
  exact Prod.ext hh (Prod.ext (Prod.ext hp hq) hz)
theorem even_signs (a b:Mask m) (i j:EvenIndex m):
    evenMat (K:=K) a b i j=1 ∨ evenMat (K:=K) a b i j=-1 := by
  rcases i with i|i <;> rcases j with j|j
  · exact sign_values (K:=K) _
  · by_cases h:i≤j <;> rcases sign_values (K:=K) (a i j) with ha|ha <;> rcases sign_values (K:=K) (b i j) with hb|hb <;> simp [evenMat,B,h,ha,hb] <;> grind
  · by_cases h:i≤j <;> rcases sign_values (K:=K) (a i j) with ha|ha <;> rcases sign_values (K:=K) (b i j) with hb|hb <;> simp [evenMat,C,h,ha,hb]
  · by_cases h:i≤j <;> rcases sign_values (K:=K) (b i j) with hb|hb <;> simp [evenMat,D,h,hb] <;> grind
theorem odd_signs (a b:Mask m) (p q:Fin m→Bool) (z:Bool) (i j:OddIndex m):
    oddMat (K:=K) a b p q z i j=1 ∨ oddMat (K:=K) a b p q z i j=-1 := by
  rcases i with (i|i)|i <;> rcases j with (j|j)|j
  · exact even_signs (K:=K) a b (.inl i) (.inl j)
  · exact even_signs (K:=K) a b (.inl i) (.inr j)
  · exact sign_values (K:=K) _
  · exact even_signs (K:=K) a b (.inr i) (.inl j)
  · exact even_signs (K:=K) a b (.inr i) (.inr j)
  · exact sign_values (K:=K) _
  · exact sign_values (K:=K) _
  · rcases sign_values (K:=K) (q j) with h|h <;> simp [oddMat,h] <;> grind
  · exact sign_values (K:=K) _
def evenFamily (m:Nat) : List (EvenIndex m→EvenIndex m→K) := (pairList (masks m) (masks m)).map (fun p=>evenMat (K:=K) p.1 p.2)
def oddFamily (m:Nat) : List (OddIndex m→OddIndex m→K) := (pairList (pairList (masks m) (masks m)) (pairList (pairList (enumVec bits m) (enumVec bits m)) bits)).map
    (fun p=>oddMat (K:=K) p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
theorem even_family_length (m:Nat) : (evenFamily (K:=K) m).length=2^(2*m*m) := by
  simp [evenFamily,pair_length,masks_length,←Nat.pow_add]
  congr 1
  grind
theorem odd_family_length (m:Nat) : (oddFamily (K:=K) m).length=2^(2*m*m+2*m+1) := by
  simp [oddFamily,pair_length,masks_length,enumVec_length,bits,←Nat.pow_add]
  have h:2 ^ (m*m+m*m) * (2 ^ (m+m)*2)=2^(m*m+m*m+(m+m+1)) := by
    rw [←Nat.pow_succ,←Nat.pow_add]
  rw [h]
  congr 1
  grind
theorem even_family_nodup (hc₀:(1:K)≠-1) (m:Nat) : (evenFamily (K:=K) m).Nodup := by
  apply map_nodup _ _ _ (pair_nodup _ _ (masks_nodup m) (masks_nodup m))
  intro a b h
  exact evenMat_inj _ _ _ _ hc₀ h
theorem odd_family_nodup (hc₀:(1:K)≠-1) (m:Nat) : (oddFamily (K:=K) m).Nodup := by
  have h: (enumVec bits m).Nodup := enumVec_nodup _ _ (by decide)
  apply map_nodup _ _ _ (pair_nodup _ _ (pair_nodup _ _ (masks_nodup m) (masks_nodup m)) (pair_nodup _ _ (pair_nodup _ _ h h) (by decide)))
  intro a b hab
  exact oddMat_inj _ _ _ _ _ _ _ _ _ _ hc₀ hab
theorem even_family_all_signs (m:Nat) (M:EvenIndex m→EvenIndex m→K) (h:M∈evenFamily (K:=K) m):
    ∀i j,M i j=1∨M i j=-1 := by
  obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp h
  exact even_signs (K:=K) a b
theorem odd_family_all_signs (m:Nat) (M:OddIndex m→OddIndex m→K) (h:M∈oddFamily (K:=K) m):
    ∀i j,M i j=1∨M i j=-1 := by
  obtain ⟨⟨⟨a,b⟩,⟨p,q⟩,z⟩,_,rfl⟩ := List.mem_map.mp h
  exact odd_signs (K:=K) a b p q z


def sumEven {m:Nat} (f:EvenIndex m→K) : K := sumFin (fun i=>f (.inl i))+sumFin (fun i=>f (.inr i))
def sumOdd {m:Nat} (f:OddIndex m→K) : K := sumEven (fun i=>f (.inl i))+f (.inr ())
def evEven {m:Nat} (M:EvenIndex m→EvenIndex m→K) (v:EvenIndex m→K) (lam:K) : Prop :=
  (∃i,v i≠0) ∧ ∀i,sumEven (fun j=>M i j*v j)=lam*v i
def evOdd {m:Nat} (M:OddIndex m→OddIndex m→K) (v:OddIndex m→K) (lam:K) : Prop :=
  (∃i,v i≠0) ∧ ∀i,sumOdd (fun j=>M i j*v j)=lam*v i
theorem even_matrix_eigen (a b:Mask m) (v:EvenIndex m→K) (lam:K)
    (h:evEven (evenMat a b) v lam) : lam=0 ∨ lam=2 ∨ lam=-2 := by
  apply even_eigen_integral a b (fun i=>v (.inl i)) (fun i=>v (.inr i)) lam
  constructor
  · obtain ⟨i,hi⟩:=h.1
    rcases i with i|i
    · exact ⟨i,Or.inl hi⟩
    · exact ⟨i,Or.inr hi⟩
  · intro i
    exact ⟨h.2 (.inl i),h.2 (.inr i)⟩
theorem odd_matrix_eigen (a b:Mask m) (p q:Fin m→Bool) (z:Bool) (v:OddIndex m→K) (lam:K)
    (h:evOdd (oddMat a b p q z) v lam) : lam=0 ∨ lam=2 ∨ lam=-2 ∨ lam=1 ∨ lam=-1 := by
  apply odd_eigen_integral a b p q z (fun i=>v (.inl (.inl i))) (fun i=>v (.inl (.inr i))) (v (.inr ())) lam
  constructor
  · obtain ⟨i,hi⟩:=h.1
    rcases i with (i|i)|i
    · exact Or.inr ⟨i,Or.inl hi⟩
    · exact Or.inr ⟨i,Or.inr hi⟩
    · cases i; exact Or.inl hi
  · constructor
    · intro i
      exact ⟨h.2 (.inl (.inl i)),h.2 (.inl (.inr i))⟩
    · have hh:=h.2 (.inr ())
      unfold sumOdd sumEven at hh
      have he:(fun j=>sign (K:=K) (q j)*(v (.inl (.inl j))-v (.inl (.inr j)))) =
          (fun j=>sign (K:=K) (q j)*v (.inl (.inl j))+(-sign (K:=K) (q j))*v (.inl (.inr j))) := by
        funext j;grind
      rw [he,sumFin_add]
      exact hh
theorem even_family_integral (m:Nat) (M:EvenIndex m→EvenIndex m→K) (h:M∈evenFamily m):
    ∀v lam,evEven M v lam→lam=0∨lam=2∨lam=-2 := by
  obtain ⟨⟨a,b⟩,_,rfl⟩:=List.mem_map.mp h
  exact even_matrix_eigen a b
theorem odd_family_integral (m:Nat) (M:OddIndex m→OddIndex m→K) (h:M∈oddFamily m):
    ∀v lam,evOdd M v lam→lam=0∨lam=2∨lam=-2∨lam=1∨lam=-1 := by
  obtain ⟨⟨⟨a,b⟩,⟨p,q⟩,z⟩,_,rfl⟩:=List.mem_map.mp h
  exact odd_matrix_eigen a b p q z
theorem even_family_endpoint (hc₀:(1:K)≠-1) (m:Nat) :
    ∃ L:List (EvenIndex m→EvenIndex m→K),
       L.length=2^(2*m*m) ∧ L.Nodup ∧
       ∀ M∈L,(∀i j,M i j=1∨M i j=-1) ∧
          (∀v lam,evEven M v lam→lam=0∨lam=2∨lam=-2) :=
  ⟨evenFamily m,even_family_length m,even_family_nodup hc₀ m,
   fun M h=>⟨even_family_all_signs m M h,even_family_integral m M h⟩⟩
theorem odd_family_endpoint (hc₀:(1:K)≠-1) (m:Nat) :
    ∃ L:List (OddIndex m→OddIndex m→K),
       L.length=2^(2*m*m+2*m+1) ∧ L.Nodup ∧
       ∀ M∈L,(∀i j,M i j=1∨M i j=-1) ∧
          (∀v lam,evOdd M v lam→lam=0∨lam=2∨lam=-2∨lam=1∨lam=-1) :=
  ⟨oddFamily m,odd_family_length m,odd_family_nodup hc₀ m,
   fun M h=>⟨odd_family_all_signs m M h,odd_family_integral m M h⟩⟩

theorem finRange_add (m n:Nat) :
    List.finRange (m+n)= (List.finRange m).map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd m) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [List.getElem_finRange]
    by_cases hi:i<m
    · rw [List.getElem_append_left (by simpa using hi),List.getElem_map,List.getElem_finRange]
      apply Fin.ext
      rfl
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hi),List.getElem_map,List.getElem_finRange]
      apply Fin.ext
      simp [Fin.natAdd]
      omega
theorem sum_append (xs ys:List K) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp;grind
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,ih];grind
theorem sumFin_add_split {m n:Nat} (f:Fin (m+n)→K) :
    sumFin f=sumFin (fun i=>f (Fin.castAdd n i))+sumFin (fun i=>f (Fin.natAdd m i)) := by
  unfold sumFin
  rw [finRange_add,List.map_append,sum_append,List.map_map,List.map_map]
  rfl
theorem sumFin_last {n:Nat} (f:Fin (n+1)→K) :
    sumFin f=sumFin (fun i=>f i.castSucc)+f (Fin.last n) := by
  unfold sumFin
  rw [List.finRange_succ_last,List.map_append,sum_append,List.map_map]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  change (List.map (fun i=>f i.castSucc) (List.finRange n)).sum+(f (Fin.last n)+0)=_
  grind
def fromEven (m:Nat) : EvenIndex m→Fin (m+m)
  | .inl i => Fin.castAdd m i
  | .inr i => Fin.natAdd m i
def toEven (m:Nat) : Fin (m+m)→EvenIndex m := Fin.addCases Sum.inl Sum.inr
theorem to_from_even (m:Nat) (i:EvenIndex m) : toEven m (fromEven m i)=i := by
  cases i with
  | inl i => exact Fin.addCases_left i
  | inr i => exact Fin.addCases_right i
theorem from_to_even (m:Nat) (i:Fin (m+m)) : fromEven m (toEven m i)=i := by
  induction i using Fin.addCases with
  | left i => rw [show toEven m (Fin.castAdd m i)=Sum.inl i from Fin.addCases_left i];rfl
  | right i => rw [show toEven m (Fin.natAdd m i)=Sum.inr i from Fin.addCases_right i];rfl
def fromOdd (m:Nat) : OddIndex m→Fin (m+m+1)
  | .inl i => (fromEven m i).castSucc
  | .inr _ => Fin.last (m+m)
def toOdd (m:Nat) : Fin (m+m+1)→OddIndex m := Fin.lastCases (Sum.inr ()) (fun i=>Sum.inl (toEven m i))
theorem to_from_odd (m:Nat) (i:OddIndex m) : toOdd m (fromOdd m i)=i := by
  rcases i with i|i
  · simp [toOdd,fromOdd,to_from_even]
  · cases i; simp [toOdd,fromOdd]
theorem from_to_odd (m:Nat) (i:Fin (m+m+1)) : fromOdd m (toOdd m i)=i := by
  induction i using Fin.lastCases <;> simp [fromOdd,toOdd,from_to_even]
theorem sumEven_reindex (m:Nat) (f:Fin (m+m)→K) :
    sumEven (fun i=>f (fromEven m i))=sumFin f := by
  rw [sumFin_add_split]
  rfl
theorem sumOdd_reindex (m:Nat) (f:Fin (m+m+1)→K) :
    sumOdd (fun i=>f (fromOdd m i))=sumFin f := by
  unfold sumOdd
  change sumEven (fun i=> (fun j=>f j.castSucc) (fromEven m i))+f (Fin.last (m+m))=sumFin f
  rw [sumEven_reindex m (fun j=>f j.castSucc),sumFin_last]
def eigen {n:Nat} (M:Fin n→Fin n→K) (v:Fin n→K) (lam:K) : Prop :=
  (∃i,v i≠0) ∧ ∀i,sumFin (fun j=>M i j*v j)=lam*v i
def reEven (m:Nat) (M:EvenIndex m→EvenIndex m→K) : Fin (m+m)→Fin (m+m)→K :=
  fun i j=>M (toEven m i) (toEven m j)
def reOdd (m:Nat) (M:OddIndex m→OddIndex m→K) : Fin (m+m+1)→Fin (m+m+1)→K :=
  fun i j=>M (toOdd m i) (toOdd m j)
omit [Field K] in
theorem reEven_inj (m:Nat) (M N:EvenIndex m→EvenIndex m→K) (h:reEven m M=reEven m N):M=N := by
  funext i j
  have hh:=congrFun (congrFun h (fromEven m i)) (fromEven m j)
  simpa [reEven,to_from_even] using hh
omit [Field K] in
theorem reOdd_inj (m:Nat) (M N:OddIndex m→OddIndex m→K) (h:reOdd m M=reOdd m N):M=N := by
  funext i j
  have hh:=congrFun (congrFun h (fromOdd m i)) (fromOdd m j)
  simpa [reOdd,to_from_odd] using hh
theorem reEven_eigen (m:Nat) (M:EvenIndex m→EvenIndex m→K) (v:Fin (m+m)→K) (lam:K)
    (h:eigen (reEven m M) v lam) : evEven M (fun i=>v (fromEven m i)) lam := by
  constructor
  · obtain ⟨i,hi⟩:=h.1
    exact ⟨toEven m i,by simpa [from_to_even] using hi⟩
  · intro i
    have hh:=h.2 (fromEven m i)
    rw [←sumEven_reindex m] at hh
    simpa [reEven,to_from_even] using hh
theorem reOdd_eigen (m:Nat) (M:OddIndex m→OddIndex m→K) (v:Fin (m+m+1)→K) (lam:K)
    (h:eigen (reOdd m M) v lam) : evOdd M (fun i=>v (fromOdd m i)) lam := by
  constructor
  · obtain ⟨i,hi⟩:=h.1
    exact ⟨toOdd m i,by simpa [from_to_odd] using hi⟩
  · intro i
    have hh:=h.2 (fromOdd m i)
    rw [←sumOdd_reindex m] at hh
    simpa [reOdd,to_from_odd] using hh
theorem all_order_even (hc₀:(1:K)≠-1) (m:Nat) :
    ∃ L:List (Fin (m+m)→Fin (m+m)→K),
       L.length=2^(2*m*m) ∧ L.Nodup ∧
       ∀ M∈L,(∀i j,M i j=1∨M i j=-1) ∧
          (∀v lam,eigen M v lam→lam=0∨lam=2∨lam=-2) := by
  obtain ⟨L,hl,hn,hs⟩:=even_family_endpoint hc₀ m
  refine ⟨L.map (reEven m),by simpa using hl,map_nodup _ (reEven_inj m) _ hn,?_⟩
  intro M h
  obtain ⟨N,hN,rfl⟩:=List.mem_map.mp h
  exact ⟨fun i j=>(hs N hN).1 _ _,fun v lam he=>(hs N hN).2 _ _ (reEven_eigen m N v lam he)⟩
theorem all_order_odd (hc₀:(1:K)≠-1) (m:Nat) :
    ∃ L:List (Fin (m+m+1)→Fin (m+m+1)→K),
       L.length=2^(2*m*m+2*m+1) ∧ L.Nodup ∧
       ∀ M∈L,(∀i j,M i j=1∨M i j=-1) ∧
          (∀v lam,eigen M v lam→lam=0∨lam=2∨lam=-2∨lam=1∨lam=-1) := by
  obtain ⟨L,hl,hn,hs⟩:=odd_family_endpoint hc₀ m
  refine ⟨L.map (reOdd m),by simpa using hl,map_nodup _ (reOdd_inj m) _ hn,?_⟩
  intro M h
  obtain ⟨N,hN,rfl⟩:=List.mem_map.mp h
  exact ⟨fun i j=>(hs N hN).1 _ _,fun v lam he=>(hs N hN).2 _ _ (reOdd_eigen m N v lam he)⟩
theorem all_n_endpoint (hc₀:(1:K)≠-1) (n:Nat) :
    ∃ L:List (Fin n→Fin n→K), L.length=2^((n*n+1)/2) ∧ L.Nodup ∧
       ∀ M∈L,(∀i j,M i j=1∨M i j=-1) ∧
          (∀v lam,eigen M v lam→lam=0∨lam=2∨lam=-2∨lam=1∨lam=-1) := by
  let m:=n/2
  have h:n=m+m∨n=m+m+1:=by dsimp [m];omega
  rcases h with h|h
  · rw [h]
    obtain ⟨L,hl,hn,hs⟩:=all_order_even hc₀ m
    have hexp:((m+m)*(m+m)+1)/2=2*m*m := by
      have hh:=Vu95Core.all_order_count_exponents m
      simpa [Nat.two_mul] using hh.1
    refine ⟨L,by rw [hexp];exact hl,hn,?_⟩
    intro M hM
    exact ⟨(hs M hM).1,fun v lam hv=>by rcases (hs M hM).2 v lam hv with h|h|h <;> simp [h]⟩
  · rw [h]
    obtain ⟨L,hl,hn,hs⟩:=all_order_odd hc₀ m
    have hexp:((m+m+1)*(m+m+1)+1)/2=2*m*m+2*m+1 := by
      have hh:=Vu95Core.all_order_count_exponents m
      simpa [Nat.two_mul] using hh.2
    exact ⟨L,by rw [hexp];exact hl,hn,hs⟩

def allSignMatrices (n:Nat) : List (Fin n→Fin n→K) := (masks n).map (fun a=>A (K:=K) a)
theorem all_sign_length (n:Nat) : (allSignMatrices (K:=K) n).length=2^(n*n) := by
  simp [allSignMatrices,masks_length]
theorem all_sign_nodup (hc₀:(1:K)≠-1) (n:Nat) : (allSignMatrices (K:=K) n).Nodup := by
  apply map_nodup _ _ _ (masks_nodup n)
  intro a b h
  funext i j
  exact sign_inj hc₀ (congrFun (congrFun h i) j)
theorem all_sign_mem (n:Nat) (M:Fin n→Fin n→K) (h:∀i j,M i j=1∨M i j=-1) :
    M∈allSignMatrices n := by
  classical
  let a:Mask n:=fun i j=>if M i j=1 then true else false
  apply List.mem_map.mpr
  refine ⟨a,Vu95Count.enumVec_complete _ (fun w=>Vu95Count.enumVec_complete _ (fun b=>by cases b <;> decide) n w) n a,?_⟩
  funext i j
  unfold A sign a
  by_cases hh:M i j=1
  · simp [hh]
  · rcases h i j with hh'|hh'
    · exact False.elim (hh hh')
    · rw [if_neg hh]
      simpa using hh'.symm
theorem all_n_uniform_count (hc₀:(1:K)≠-1) (n:Nat) :
    ∃ L:List (Fin n→Fin n→K), L.Nodup ∧
      (∀M∈L,M∈allSignMatrices n) ∧
      (allSignMatrices (K:=K) n).length=2^(n*n/2)*L.length ∧
      ∀M∈L,(∀v lam,eigen M v lam→lam=0∨lam=2∨lam=-2∨lam=1∨lam=-1) := by
  obtain ⟨L,hl,hn,hs⟩:=all_n_endpoint hc₀ n
  refine ⟨L,hn,fun M hM=>all_sign_mem n M (hs M hM).1,?_,fun M hM=>(hs M hM).2⟩
  rw [all_sign_length,hl,←Nat.pow_add]
  congr 1
  omega
end Vu95Generic




#print axioms Vu95Count.map_nodup
#print axioms Vu95Count.pair_length
#print axioms Vu95Count.pair_nodup
#print axioms Vu95Count.consVec_inj
#print axioms Vu95Count.enumVec_length
#print axioms Vu95Count.enumVec_nodup
#print axioms Vu95Count.pair_mem
#print axioms Vu95Count.enumVec_complete
#print axioms Vu95Count.masks_length
#print axioms Vu95Count.masks_nodup
#print axioms Vu95Generic.sumList_zero
#print axioms Vu95Generic.sumFin_const
#print axioms Vu95Generic.sumList_add
#print axioms Vu95Generic.sumList_scale
#print axioms Vu95Generic.sumFin_add
#print axioms Vu95Generic.sumFin_scale
#print axioms Vu95Generic.sumList_except_absent
#print axioms Vu95Generic.sumList_except_once
#print axioms Vu95Generic.sumFin_except
#print axioms Vu95Generic.sign_values
#print axioms Vu95Generic.upper
#print axioms Vu95Generic.lower
#print axioms Vu95Generic.rows_equal
#print axioms Vu95Generic.mv_add_matrix
#print axioms Vu95Generic.mv_add_vector
#print axioms Vu95Generic.mv_sub_matrix
#print axioms Vu95Generic.even_intertwining
#print axioms Vu95Generic.strict_lower_zero
#print axioms Vu95Generic.upper_zero
#print axioms Vu95Generic.even_eigen_integral
#print axioms Vu95Generic.odd_eigen_integral
#print axioms Vu95Generic.sign_inj
#print axioms Vu95Generic.masks_injective
#print axioms Vu95Generic.evenMat_inj
#print axioms Vu95Generic.oddMat_inj
#print axioms Vu95Generic.even_signs
#print axioms Vu95Generic.odd_signs
#print axioms Vu95Generic.even_family_length
#print axioms Vu95Generic.odd_family_length
#print axioms Vu95Generic.even_family_nodup
#print axioms Vu95Generic.odd_family_nodup
#print axioms Vu95Generic.even_family_all_signs
#print axioms Vu95Generic.odd_family_all_signs
#print axioms Vu95Generic.even_matrix_eigen
#print axioms Vu95Generic.odd_matrix_eigen
#print axioms Vu95Generic.even_family_integral
#print axioms Vu95Generic.odd_family_integral
#print axioms Vu95Generic.even_family_endpoint
#print axioms Vu95Generic.odd_family_endpoint
#print axioms Vu95Generic.finRange_add
#print axioms Vu95Generic.sum_append
#print axioms Vu95Generic.sumFin_add_split
#print axioms Vu95Generic.sumFin_last
#print axioms Vu95Generic.to_from_even
#print axioms Vu95Generic.from_to_even
#print axioms Vu95Generic.to_from_odd
#print axioms Vu95Generic.from_to_odd
#print axioms Vu95Generic.sumEven_reindex
#print axioms Vu95Generic.sumOdd_reindex
#print axioms Vu95Generic.reEven_inj
#print axioms Vu95Generic.reOdd_inj
#print axioms Vu95Generic.reEven_eigen
#print axioms Vu95Generic.reOdd_eigen
#print axioms Vu95Generic.all_order_even
#print axioms Vu95Generic.all_order_odd
#print axioms Vu95Generic.all_n_endpoint
#print axioms Vu95Generic.all_sign_length
#print axioms Vu95Generic.all_sign_nodup
#print axioms Vu95Generic.all_sign_mem
#print axioms Vu95Generic.all_n_uniform_count
