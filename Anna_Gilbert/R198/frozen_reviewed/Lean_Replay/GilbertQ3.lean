import GilbertQ7Fit
namespace GilbertQ3
open Lean.Grind
open GilbertQ7Core (natCast_le nat_minimum)
structure Bin where
  lo:Nat
  hi:Nat
  ray:Bool
  deriving DecidableEq,Repr
def valid (i:Bin):Bool:=i.ray||decide (i.lo≤i.hi)
def cross (i j:Bin):Bool:=(i.ray||decide (j.lo≤i.hi))&&(j.ray||decide (i.lo≤j.hi))
def unionBin (i j:Bin):Bin:=⟨min i.lo j.lo,max i.hi j.hi,i.ray||j.ray⟩
def both (i j:Bin):Bin:=⟨max i.lo j.lo,if i.ray then j.hi else if j.ray then i.hi else min i.hi j.hi,i.ray&&j.ray⟩
def joinBin (i j:Bin):Bin:=⟨max (if j.ray then 0 else i.lo-j.hi) (if i.ray then 0 else j.lo-i.hi),i.hi+j.hi,i.ray||j.ray⟩
def put (i:Bin):List Bin→List Bin
  | []=>[i]
  | j::t=>if cross i j then put (unionBin i j) t else j::put i t
def tidy:List Bin→List Bin
  | []=>[]
  | i::t=>if valid i then put i (tidy t) else tidy t
section Ordered
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
noncomputable def maxK (a b:K):K:=by classical exact if a≤b then b else a
noncomputable def minK (a b:K):K:=by classical exact if a≤b then a else b
theorem cast_nonneg (n:Nat):0≤(n:K):=by simpa only [Semiring.natCast_zero] using (natCast_le (K:=K) (Nat.zero_le n))
theorem cast_lt {n m:Nat} (h:n<m):(n:K)<(m:K):=by
  have h1:n+1≤m:=by omega
  have h2:=natCast_le (K:=K) h1
  rw [Semiring.natCast_succ] at h2
  grind
theorem cast_le_iff {n m:Nat}:(n:K)≤(m:K)↔n≤m := by
  constructor
  · intro h
    by_cases hn:n≤m
    · exact hn
    · have hh:=cast_lt (K:=K) (show m<n by omega)
      grind
  · exact natCast_le
theorem cast_max (n m:Nat):((max n m:Nat):K)=maxK (n:K) (m:K) := by
  unfold maxK
  by_cases h:n≤m
  · have hh:=natCast_le (K:=K) h
    rw [Nat.max_eq_right h,if_pos hh]
  · have hh:¬(n:K)≤(m:K):=fun he=>h (cast_le_iff.mp he)
    rw [Nat.max_eq_left (by omega),if_neg hh]
theorem cast_min (n m:Nat):((min n m:Nat):K)=minK (n:K) (m:K) := by
  unfold minK
  by_cases h:n≤m
  · have hh:=natCast_le (K:=K) h
    rw [Nat.min_eq_left h,if_pos hh]
  · have hh:¬(n:K)≤(m:K):=fun he=>h (cast_le_iff.mp he)
    rw [Nat.min_eq_right (by omega),if_neg hh]
theorem cast_sub (n m:Nat):((n-m:Nat):K)=maxK 0 ((n:K)-(m:K)) := by
  unfold maxK
  by_cases h:m≤n
  · have hh:=natCast_le (K:=K) h
    have he:0≤(n:K)-(m:K):=by grind
    rw [if_pos he]
    have heq:n-m+m=n:=by omega
    have hc:=congrArg (fun n:Nat=>(n:K)) heq
    rw [Semiring.natCast_add] at hc
    grind
  · have hh:=cast_lt (K:=K) (show n<m by omega)
    have he:¬0≤(n:K)-(m:K):=by grind
    rw [if_neg he,show n-m=0 by omega,Semiring.natCast_zero]
def Mem (i:Bin) (x:K):Prop:=(i.lo:K)≤x∧(i.ray=true∨x≤(i.hi:K))
def Good (i:Bin):Prop:=i.ray=true∨(i.lo:K)≤(i.hi:K)
def Cross (i j:Bin):Prop:=∃x:K,Mem i x∧Mem j x
def Contains (L:List Bin) (x:K):Prop:=∃i∈L,Mem i x
def SortedOut (L:List Bin):Prop:=(∀i∈L,Good (K:=K) i)∧L.Pairwise (fun i j=>¬Cross (K:=K) i j)
theorem good_of_mem {i:Bin} {x:K} (h:Mem i x):Good (K:=K) i:=by unfold Mem Good at *;grind
theorem left_mem (i:Bin) (h:Good (K:=K) i):Mem i (i.lo:K):=by unfold Mem Good at *;grind
theorem valid_iff (i:Bin):valid i=true↔Good (K:=K) i:=by
  unfold valid Good
  simp [cast_le_iff]
theorem cross_iff (i j:Bin) (hi:Good (K:=K) i) (hj:Good (K:=K) j):
    cross i j=true↔Cross (K:=K) i j := by
  unfold cross Cross
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,←cast_le_iff (K:=K)]
  constructor
  · intro h
    refine ⟨maxK (i.lo:K) (j.lo:K),?_⟩
    unfold maxK Mem Good at *
    split <;> grind
  · rintro ⟨x,hx,hy⟩
    unfold Mem at *
    grind
theorem union_iff (i j:Bin) (h:Cross (K:=K) i j) (x:K):
    Mem (unionBin i j) x↔Mem i x∨Mem j x := by
  obtain ⟨y,hy,hz⟩:=h
  unfold Mem unionBin at *
  simp only [Bool.or_eq_true,cast_min,cast_max]
  unfold minK maxK
  split <;> split <;> grind
theorem both_iff (i j:Bin) (x:K):Mem (both i j) x↔Mem i x∧Mem j x := by
  unfold Mem both
  simp only [Bool.and_eq_true,cast_max]
  by_cases hi:i.ray=true <;> by_cases hj:j.ray=true <;>
    simp [hi,hj,cast_min] <;>
    unfold maxK <;> (try unfold minK) <;> grind
def Tri (x y t:K):Prop:=0≤x∧0≤y∧0≤t∧x≤y+t∧y≤x+t∧t≤x+y
theorem endpoints (a b c d t:K) (ha:0≤a) (hc:0≤c) (hab:a≤b) (hcd:c≤d):
    (0≤t∧a-d≤t∧c-b≤t∧t≤b+d)↔∃x y,a≤x∧x≤b∧c≤y∧y≤d∧Tri x y t := by
  constructor
  · intro h
    let x:=maxK a (maxK (c-t) (t-d))
    let y:=maxK c (maxK (x-t) (t-x))
    refine ⟨x,y,?_⟩
    dsimp [x,y]
    unfold maxK Tri
    grind
  · rintro ⟨x,y,hx,hxb,hy,hyd,ht⟩
    unfold Tri at ht
    grind
theorem join_iff (i j:Bin) (gi:Good (K:=K) i) (gj:Good (K:=K) j) (t:K):
    Mem (joinBin i j) t↔∃x y,Mem i x∧Mem j y∧Tri x y t := by
  have hi:=cast_nonneg (K:=K) i.lo
  have hj:=cast_nonneg (K:=K) j.lo
  constructor
  · intro h
    let m:=maxK (i.lo:K) (maxK (j.lo:K) t)
    let b:=if i.ray=true then m else (i.hi:K)
    let d:=if j.ray=true then m else (j.hi:K)
    have hm1:(i.lo:K)≤m:=by dsimp [m];unfold maxK;grind
    have hm2:(j.lo:K)≤m:=by dsimp [m];unfold maxK;grind
    have hm3:t≤m:=by dsimp [m];unfold maxK;grind
    have hb:(i.lo:K)≤b:=by dsimp [b];unfold Good at gi;split <;> grind
    have hd:(j.lo:K)≤d:=by dsimp [d];unfold Good at gj;split <;> grind
    have hcond:0≤t∧(i.lo:K)-d≤t∧(j.lo:K)-b≤t∧t≤b+d := by
      unfold Mem joinBin at h
      dsimp [b,d]
      by_cases hr:i.ray=true <;> by_cases hs:j.ray=true <;>
        simp [hr,hs,cast_max,cast_sub,Semiring.natCast_add,Semiring.natCast_zero] at h ⊢ <;>
        (try unfold maxK at h) <;> grind
    obtain ⟨x,y,hx,hxb,hy,hyd,htri⟩:=(endpoints _ _ _ _ _ hi hj hb hd).mp hcond
    refine ⟨x,y,⟨hx,?_⟩,⟨hy,?_⟩,htri⟩
    · by_cases h:i.ray=true
      · exact Or.inl h
      · exact Or.inr (by simpa [b,h] using hxb)
    · by_cases h:j.ray=true
      · exact Or.inl h
      · exact Or.inr (by simpa [d,h] using hyd)
  · rintro ⟨x,y,hx,hy,htri⟩
    unfold Mem joinBin Tri at *
    by_cases hr:i.ray=true <;> by_cases hs:j.ray=true <;>
      simp [hr,hs,cast_max,cast_sub,Semiring.natCast_add,Semiring.natCast_zero] at * <;>
      (try unfold maxK) <;> grind
theorem put_iff (i:Bin) (L:List Bin) (gi:Good (K:=K) i) (gL:∀j∈L,Good (K:=K) j) (x:K):
  Contains (put i L) x ↔ Mem i x ∨ Contains L x := by
  induction L generalizing i with
  | nil => simp [put,Contains]
  | cons j L ih =>
    have gj:=gL j (by simp)
    have gt:∀k∈L,Good (K:=K) k:=fun k hk=>gL k (by simp [hk])
    by_cases h:cross i j=true
    · have hc:Cross (K:=K) i j:=(cross_iff i j gi gj).mp h
      have gu:Good (K:=K) (unionBin i j):=good_of_mem ((union_iff i j hc (i.lo:K)).mpr (Or.inl (left_mem i gi)))
      rw [put,if_pos h,ih (unionBin i j) gu gt,union_iff i j hc]
      simp only [Contains,List.mem_cons]
      grind
    · rw [put,if_neg h]
      change Contains (j::put i L) x ↔ _
      have he:=ih i gi gt
      simp only [Contains,List.mem_cons] at he ⊢
      grind
theorem tidy_good (L:List Bin):∀i∈tidy L,Good (K:=K) i:=by
  induction L with
  | nil => simp [tidy]
  | cons j L ih =>
    by_cases h:valid j=true
    · have gj:Good (K:=K) j:=(valid_iff j).mp h
      rw [tidy,if_pos h]
      intro i hi
      suffices h' : ∀a (ga:Good (K:=K) a) (T:List Bin), (∀b∈T,Good (K:=K) b)→∀c∈put a T,Good (K:=K) c from h' j gj (tidy L) ih i hi
      intro a ga T
      induction T generalizing a with
      | nil => simp [put];grind
      | cons b T it =>
        intro gT c hc
        have gb:=gT b (by simp)
        have gt:∀d∈T,Good (K:=K) d:=fun d hd=>gT d (by simp [hd])
        by_cases hx:cross a b=true
        · have hu:Cross (K:=K) a b:=(cross_iff a b ga gb).mp hx
          have gc:Good (K:=K) (unionBin a b):=good_of_mem ((union_iff a b hu (a.lo:K)).mpr (Or.inl (left_mem a ga)))
          rw [put,if_pos hx] at hc
          exact it (unionBin a b) gc gt c hc
        · rw [put,if_neg hx,List.mem_cons] at hc
          rcases hc with rfl|hc
          · exact gb
          · exact it a ga gt c hc
    · rw [tidy,if_neg h]
      exact ih
theorem tidy_iff (L:List Bin) (x:K):Contains (tidy L) x↔Contains L x:=by
  induction L with
  | nil => simp [tidy]
  | cons i L ih =>
    by_cases h:valid i=true
    · rw [tidy,if_pos h,put_iff i (tidy L) ((valid_iff i).mp h) (tidy_good L),ih]
      simp only [Contains,List.mem_cons];grind
    · rw [tidy,if_neg h,ih]
      have hm:¬Mem i x:=fun he=>h ((valid_iff i).mpr (good_of_mem he))
      simp only [Contains,List.mem_cons];grind
end Ordered
inductive Plan where
 | leaf (w:Nat)
 | par (p q:Plan)
 | ser (p q:Plan)
 deriving Repr
def leafBin (iomr:Bool) (w c:Nat):Bin:=
 if w=0 then ⟨0,0,true⟩ else if c=0 then ⟨w,w,false⟩ else ⟨if iomr then w else 0,0,true⟩
def combine (ser:Bool) (L R:List Bin):List Bin :=
  L.flatMap (fun i=>R.map (fun j=>if ser then joinBin i j else both i j))
def read (L:List (List Bin)) (c:Nat):List Bin:=L[c]?.getD []
def raw (ser:Bool) (L R:List (List Bin)) (c:Nat):List Bin:=
 (List.range (c+1)).flatMap (fun i=>combine ser (read L i) (read R (c-i)))
def table (iomr:Bool) (p:Plan) (C:Nat):List (List Bin):=
 match p with
 | .leaf w => (List.range (C+1)).map (fun c=>[leafBin iomr w c])
 | .par p q => (List.range (C+1)).map (fun c=>tidy (raw false (table iomr p C) (table iomr q C) c))
 | .ser p q => (List.range (C+1)).map (fun c=>tidy (raw true (table iomr p C) (table iomr q C) c))
section DP
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
def Feasible (iomr:Bool) : Plan → Nat → K→Prop
 | .leaf w,c,x => Mem (leafBin iomr w c) x
 | .par p q,c,x => ∃i≤c,Feasible iomr p i x∧Feasible iomr q (c-i) x
 | .ser p q,c,x => ∃i≤c,∃u v,Feasible iomr p i u∧Feasible iomr q (c-i) v∧Tri u v x
theorem row_leaf (iomr:Bool)(w C c:Nat)(hc:c≤C):read (table iomr (.leaf w) C) c=[leafBin iomr w c]:=by
  simp [read,table,show c<C+1 by omega]
theorem row_par (iomr:Bool)(p q:Plan)(C c:Nat)(hc:c≤C):
  read (table iomr (.par p q) C) c=tidy (raw false (table iomr p C) (table iomr q C) c):=by
  simp [read,table,show c<C+1 by omega]
theorem row_ser (iomr:Bool)(p q:Plan)(C c:Nat)(hc:c≤C):
  read (table iomr (.ser p q) C) c=tidy (raw true (table iomr p C) (table iomr q C) c):=by
  simp [read,table,show c<C+1 by omega]
theorem row_good (iomr:Bool)(p:Plan)(C c:Nat)(hc:c≤C):
  ∀i∈read (table iomr p C) c,Good (K:=K) i:=by
  cases p with
  | leaf w =>
    rw [row_leaf _ _ _ _ hc]
    intro i hi
    simp at hi
    subst i
    unfold Good leafBin
    split <;> (try split) <;> simp
  | par p q =>rw [row_par _ _ _ _ _ hc];exact tidy_good _
  | ser p q =>rw [row_ser _ _ _ _ _ hc];exact tidy_good _
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem raw_iff (ser:Bool)(L R:List (List Bin))(c:Nat)(x:K):
  Contains (raw ser L R c) x ↔ ∃a≤c,∃i∈read L a,∃j∈read R (c-a),Mem (if ser then joinBin i j else both i j) x:=by
  unfold raw Contains combine
  simp only [List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨v,⟨a,ha,i,hi,j,hj,rfl⟩,hv⟩
    exact ⟨a,by omega,i,hi,j,hj,hv⟩
  · rintro ⟨a,ha,i,hi,j,hj,hv⟩
    exact ⟨_,⟨a,by omega,i,hi,j,hj,rfl⟩,hv⟩
theorem table_correct (iomr:Bool)(p:Plan)(C c:Nat)(hc:c≤C)(x:K):
  Contains (read (table iomr p C) c) x↔Feasible iomr p c x:=by
  induction p generalizing c x with
  | leaf w => rw [row_leaf _ _ _ _ hc];simp [Contains,Feasible]
  | par p q hp hq =>
    rw [row_par _ _ _ _ _ hc,tidy_iff,raw_iff]
    simp only [Bool.false_eq_true,if_false,both_iff,Feasible]
    constructor
    · rintro ⟨a,ha,i,hi,j,hj,hix,hjx⟩
      exact ⟨a,ha,(hp a (by omega) x).mp ⟨i,hi,hix⟩,(hq (c-a) (by omega) x).mp ⟨j,hj,hjx⟩⟩
    · rintro ⟨a,ha,hpx,hqx⟩
      obtain ⟨i,hi,hix⟩:=(hp a (by omega) x).mpr hpx
      obtain ⟨j,hj,hjx⟩:=(hq (c-a) (by omega) x).mpr hqx
      exact ⟨a,ha,i,hi,j,hj,hix,hjx⟩
  | ser p q hp hq =>
    rw [row_ser _ _ _ _ _ hc,tidy_iff,raw_iff]
    simp only [if_true,Feasible]
    constructor
    · rintro ⟨a,ha,i,hi,j,hj,hx⟩
      have gi:Good (K:=K) i:=row_good iomr p C a (by omega) i hi
      have gj:Good (K:=K) j:=row_good iomr q C (c-a) (by omega) j hj
      obtain ⟨u,v,hu,hv,ht⟩:=(join_iff i j gi gj x).mp hx
      exact ⟨a,ha,u,v,(hp a (by omega) u).mp ⟨i,hi,hu⟩,(hq (c-a) (by omega) v).mp ⟨j,hj,hv⟩,ht⟩
    · rintro ⟨a,ha,u,v,hu,hv,ht⟩
      obtain ⟨i,hi,hiu⟩:=(hp a (by omega) u).mpr hu
      obtain ⟨j,hj,hjv⟩:=(hq (c-a) (by omega) v).mpr hv
      have gi:Good (K:=K) i:=row_good iomr p C a (by omega) i hi
      have gj:Good (K:=K) j:=row_good iomr q C (c-a) (by omega) j hj
      exact ⟨a,ha,i,hi,j,hj,(join_iff i j gi gj x).mpr ⟨u,v,hiu,hjv,ht⟩⟩
end DP
section IntegerRecovery
def NatMem (i:Bin) (x:Nat):Prop:=i.lo≤x∧(i.ray=true∨x≤i.hi)
def NatTri (x y t:Nat):Prop:=x≤y+t∧y≤x+t∧t≤x+y
theorem nat_endpoints (a b c d t:Nat)(hab:a≤b)(hcd:c≤d):
  (a≤d+t∧c≤b+t∧t≤b+d)↔∃x y,a≤x∧x≤b∧c≤y∧y≤d∧NatTri x y t:=by
  constructor
  · intro h
    let x:=max a (max (c-t) (t-d))
    let y:=max c (max (x-t) (t-x))
    refine ⟨x,y,?_⟩
    dsimp [x,y]
    unfold NatTri
    omega
  · rintro ⟨x,y,hx,hxb,hy,hyd,ht⟩
    unfold NatTri at ht
    omega
theorem joinNat (i j:Bin) (gi:valid i=true)(gj:valid j=true)(t:Nat):
  NatMem (joinBin i j) t ↔ ∃x y,NatMem i x∧NatMem j y∧NatTri x y t := by
  constructor
  · intro h
    let m:= max i.lo (max j.lo t)
    let b:= if i.ray then m else i.hi
    let d:= if j.ray then m else j.hi
    have hb:i.lo≤b:=by unfold valid at gi; dsimp [b,m];split <;> simp_all <;> omega
    have hd:j.lo≤d:=by unfold valid at gj; dsimp [d,m];split <;> simp_all <;> omega
    have hcond:i.lo≤d+t∧j.lo≤b+t∧t≤b+d:=by
      unfold NatMem joinBin at h
      dsimp [b,d,m]
      by_cases hr:i.ray=true <;> by_cases hs:j.ray=true <;> simp [hr,hs] at h ⊢ <;> omega
    obtain ⟨x,y,hx,hxb,hy,hyd,ht⟩:=(nat_endpoints _ _ _ _ _ hb hd).mp hcond
    refine ⟨x,y,⟨hx,?_⟩,⟨hy,?_⟩,ht⟩
    · by_cases h:i.ray=true
      · exact Or.inl h
      · exact Or.inr (by simpa [b,h] using hxb)
    · by_cases h:j.ray=true
      · exact Or.inl h
      · exact Or.inr (by simpa [d,h] using hyd)
  · rintro ⟨x,y,hx,hy,ht⟩
    unfold NatMem joinBin NatTri at *
    by_cases hr:i.ray=true <;> by_cases hs:j.ray=true <;> simp [hr,hs] at * <;> omega
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
theorem natMem_iff (i:Bin)(x:Nat):NatMem i x↔Mem i (x:K):=by
  unfold NatMem Mem
  simp [cast_le_iff]
def NFeasible (iomr:Bool):Plan→Nat→Nat→Prop
 | .leaf w,c,x => NatMem (leafBin iomr w c) x
 | .par p q,c,x => ∃a≤c,NFeasible iomr p a x∧NFeasible iomr q (c-a) x
 | .ser p q,c,x => ∃a≤c,∃u v,NFeasible iomr p a u∧NFeasible iomr q (c-a) v∧NatTri u v x
theorem integer_recovery (iomr:Bool)(p:Plan)(c x:Nat):
  NFeasible iomr p c x ↔ Feasible iomr p c (x:K):=by
  induction p generalizing c x with
  | leaf w => exact natMem_iff _ _
  | par p q hp hq =>
    simp only [NFeasible,Feasible]
    constructor
    · rintro ⟨a,ha,hu,hv⟩
      exact ⟨a,ha,(hp a x).mp hu,(hq (c-a) x).mp hv⟩
    · rintro ⟨a,ha,hu,hv⟩
      exact ⟨a,ha,(hp a x).mpr hu,(hq (c-a) x).mpr hv⟩
  | ser p q hp hq =>
    simp only [NFeasible,Feasible]
    constructor
    · rintro ⟨a,ha,u,v,hu,hv,ht⟩
      refine ⟨a,ha,(u:K),(v:K),(hp a u).mp hu,(hq (c-a) v).mp hv,?_⟩
      unfold Tri
      obtain ⟨h1,h2,h3⟩:=ht
      refine ⟨cast_nonneg _,cast_nonneg _,cast_nonneg _,?_,?_,?_⟩ <;>
        rw [←Semiring.natCast_add] <;> exact cast_le_iff.mpr (by omega)
    · rintro ⟨a,ha,u,v,hu,hv,ht⟩
      obtain ⟨i,hi,hui⟩:=(table_correct iomr p c a ha u).mpr hu
      obtain ⟨j,hj,hvj⟩:=(table_correct iomr q c (c-a) (by omega) v).mpr hv
      have gi:=row_good (K:=K) iomr p c a ha i hi
      have gj:=row_good (K:=K) iomr q c (c-a) (by omega) j hj
      have hmem:Mem (joinBin i j) (x:K):=(join_iff i j gi gj _).mpr ⟨u,v,hui,hvj,ht⟩
      obtain ⟨u',v',hu',hv',ht'⟩:=(joinNat i j ((valid_iff i).mpr gi) ((valid_iff j).mpr gj) x).mp ((natMem_iff _ _).mpr hmem)
      refine ⟨a,ha,u',v', (hp _ _).mpr ?_, (hq _ _).mpr ?_,ht'⟩
      · exact (table_correct iomr p c a ha _).mp ⟨i,hi,(natMem_iff _ _).mp hu'⟩
      · exact (table_correct iomr q c (c-a) (by omega) _).mp ⟨j,hj,(natMem_iff _ _).mp hv'⟩
end IntegerRecovery
end GilbertQ3

#print axioms GilbertQ3.table_correct
#print axioms GilbertQ3.integer_recovery
#print axioms GilbertQ3.join_iff

