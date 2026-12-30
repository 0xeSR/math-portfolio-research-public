import GilbertQ7Graph
namespace GilbertQ7Core
open Vx
variable {N:Nat}
section Fit
open Lean.Grind
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
noncomputable def absK (a:K):K := by classical exact if 0≤a then a else -a
theorem abs_nonneg (a:K):0≤absK a := by unfold absK;grind
theorem abs_bound (a:K):a≤absK a ∧ -a≤absK a := by unfold absK;grind
theorem abs_add (a b:K):absK (a+b)≤absK a+absK b := by unfold absK;grind
theorem mul_le_right {a b c:K} (h:a≤b) (hc:0≤c):a*c≤b*c := by
  by_cases hz:c=0
  · rw [hz];grind
  · by_cases he:a=b
    · rw [he];grind
    · have hh:a<b:=by grind
      have hp:0<c:=by grind
      have := OrderedRing.mul_lt_mul_of_pos_right hh hp
      grind
theorem mul_le_left {a b c:K} (h:a≤b) (hc:0≤c):c*a≤c*b := by
  have hh:=mul_le_right h hc
  grind
theorem quad (G sa sb sc ea eb ec ta tb tc:K) (hab:sb=sa+G) (hbc:sb=sc+2) (hG:2≤G)
    (h:tb≤ta∨tb≤tc) (ha:absK (sa-ta)≤ea) (hb:absK (sb-tb)≤eb) (hc:absK (sc-tc)≤ec):
    G≤ea+G/2*(eb+ec) := by
  have h₁:=abs_bound (sa-ta)
  have h₂:=abs_bound (sb-tb)
  have h₃:=abs_bound (sc-tc)
  have ea0:0≤ea:=by have h:=abs_nonneg (sa-ta);grind
  have eb0:0≤eb:=by have h:=abs_nonneg (sb-tb);grind
  have ec0:0≤ec:=by have h:=abs_nonneg (sc-tc);grind
  have h2:(0:K)<2:=by grind
  have hcoef:(1:K)≤G/2:=by grind
  by_cases hh:tb≤ta
  · have hlarge:G≤ea+eb:=by grind
    have hmul:eb≤G/2*(eb+ec):=by
      have hsum:0≤eb+ec:=by grind
      have hmul:=mul_le_right hcoef hsum
      grind
    grind
  · have ht:tb≤tc:=by grind
    have hlarge:2≤eb+ec:=by grind
    have hmul:G≤G/2*(eb+ec):=by
      have hp:0≤G/2:=by grind
      have hh:=mul_le_left hlarge hp
      grind
    grind
def sumFin {n:Nat} (f:Fin n→K):K:=((List.finRange n).map f).sum
theorem sumList_mono {α:Type} (xs:List α) (f g:α→K) (h:∀x∈xs,f x≤g x):
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have hx:=h x (by simp)
    have hh:=ih (by intro y hy;exact h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons];grind
theorem sumFin_mono {n:Nat} (f g:Fin n→K) (h:∀i,f i≤g i):sumFin f≤sumFin g := sumList_mono _ _ _ (fun i _=>h i)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumList_const {α:Type} (xs:List α) (a:K):
    (xs.map (fun _=>a)).sum=(xs.length:K)*a := by
  induction xs with
  | nil=>rw [List.length_nil,Semiring.natCast_zero];simp;grind
  | cons x xs ih=>simp only [List.map_cons,List.sum_cons,List.length_cons,Semiring.natCast_succ,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumFin_const (n:Nat) (a:K):sumFin (fun (_:Fin n)=>a)=(n:K)*a := by unfold sumFin;rw [sumList_const,List.length_finRange]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumList_add {α:Type} (xs:List α) (f g:α→K):
    (xs.map (fun i=>f i+g i)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil=>simp;grind
  | cons x xs ih=>simp only [List.map_cons,List.sum_cons,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumFin_add {n:Nat} (f g:Fin n→K):sumFin (fun i=>f i+g i)=sumFin f+sumFin g := sumList_add _ _ _
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumList_scale {α:Type} (xs:List α) (a:K) (f:α→K):
    (xs.map (fun i=>a*f i)).sum=a*(xs.map f).sum := by
  induction xs with
  | nil=>simp;grind
  | cons x xs ih=>simp only [List.map_cons,List.sum_cons,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumFin_scale {n:Nat} (a:K) (f:Fin n→K):sumFin (fun i=>a*f i)=a*sumFin f:=sumList_scale _ _ _
theorem sumFin_nonneg {n:Nat} (f:Fin n→K) (h:∀i,0≤f i):0≤sumFin f := by
  have hh:=sumFin_mono (fun _=>0) f h
  rw [sumFin_const] at hh
  grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumList_comm {α β:Type} (xs:List α) (ys:List β) (f:α→β→K):
    (xs.map (fun i=>(ys.map (f i)).sum)).sum=(ys.map (fun j=>(xs.map (fun i=>f i j)).sum)).sum := by
  induction xs with
  | nil=>simp only [List.map_nil,List.sum_nil];rw [sumList_const];grind
  | cons x xs ih=>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [sumList_add]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumFin_comm {m n:Nat} (f:Fin m→Fin n→K):sumFin (fun i=>sumFin (f i))=sumFin (fun j=>sumFin (fun i=>f i j)) := sumList_comm _ _ _
def sumIdx {N:Nat} (f:Idx N→K):K:=
  sumFin (fun i=>f (.inl (.inl i)))+sumFin (fun i=>f (.inl (.inr i)))+f (.inr false)+f (.inr true)
noncomputable def error (d t:Idx N→Idx N→K) (i j:Idx N):K:=absK (d i j-t i j)
def d (i j:Idx N):K:=(dm i j:K)
def a (i:Fin N):Idx N:=.inl (.inl i)
def b (i:Fin N):Idx N:=.inl (.inr i)
def y (N:Nat):Idx N:=.inr false
def z (N:Nat):Idx N:=.inr true
def FourPoint (t:Idx N→Idx N→K):Prop :=
  ∀ i j k l, t i k+t j l≤t i j+t k l ∨ t i k+t j l≤t i l+t j k
theorem total_err_pair (N:Nat) (hn:1≤N) (t:Idx N→Idx N→K) (ht:FourPoint t) :
    ∀u v:Fin N,(2*(N:K)+1)≤error d t (a u) (b v)+error d t (y N) (z N)+
    (2*(N:K)+1)/2*((error d t (a u) (y N)+error d t (b v) (z N))+
      (error d t (a u) (z N)+error d t (b v) (y N))) := by
  intro u v
  have hN: (1:K)≤(N:K) := by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn
    have hp:∀n:Nat,0≤(n:K):=by intro n;induction n with | zero=>rw [Semiring.natCast_zero];grind | succ n ih=>rw [Semiring.natCast_succ];grind
    rw [Semiring.natCast_add,←Semiring.ofNat_eq_natCast];have hh:=hp k;grind
  have H:=ht (a u) (b v) (y N) (z N)
  have add2:∀ i j k l:Idx N,absK (d i j+d k l-(t i j+t k l))≤error d t i j+error d t k l:=by
    intro i j k l
    have hh:d i j+d k l-(t i j+t k l)=(d i j-t i j)+(d k l-t k l):=by grind
    rw [hh]
    exact abs_add _ _
  apply quad (2*(N:K)+1) (d (a u) (b v)+d (y N) (z N)) (d (a u) (y N)+d (b v) (z N)) (d (a u) (z N)+d (b v) (y N)) _ _ _ _ _ _
  · simp [d,dm,phi,pt,a,b,y,z,ad,Semiring.natCast_succ]
    grind
  · simp [d,dm,phi,pt,a,b,y,z,Semiring.natCast_succ]
    grind
  · grind
  · exact H
  · exact add2 _ _ _ _
  · exact add2 _ _ _ _
  · exact add2 _ _ _ _

theorem total_err_reverse_pair (N:Nat) (hn:1≤N) (t:Idx N→Idx N→K) (ht:FourPoint t) :
    ∀u v:Fin N,(2*(N:K)+1)≤error d t (z N) (y N)+error d t (b v) (a u)+
    (2*(N:K)+1)/2*((error d t (z N) (b v)+error d t (y N) (a u))+
      (error d t (z N) (a u)+error d t (y N) (b v))) := by
  intro u v
  have hN: (1:K)≤(N:K) := by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn
    have hp:∀n:Nat,0≤(n:K):=by intro n;induction n with | zero=>rw [Semiring.natCast_zero];grind | succ n ih=>rw [Semiring.natCast_succ];grind
    rw [Semiring.natCast_add,←Semiring.ofNat_eq_natCast];have hh:=hp k;grind
  have H:=ht (z N) (y N) (b v) (a u)
  have add2:∀ i j k l:Idx N,absK (d i j+d k l-(t i j+t k l))≤error d t i j+error d t k l:=by
    intro i j k l
    have hh:d i j+d k l-(t i j+t k l)=(d i j-t i j)+(d k l-t k l):=by grind
    rw [hh]
    exact abs_add _ _
  apply quad (2*(N:K)+1) (d (z N) (y N)+d (b v) (a u)) (d (z N) (b v)+d (y N) (a u)) (d (z N) (a u)+d (y N) (b v)) _ _ _ _ _ _
  · simp [d,dm,phi,pt,a,b,y,z,ad,Semiring.natCast_succ]
    grind
  · simp [d,dm,phi,pt,a,b,y,z,Semiring.natCast_succ]
    grind
  · grind
  · exact H
  · exact add2 _ _ _ _
  · exact add2 _ _ _ _
  · exact add2 _ _ _ _
theorem total_err (N:Nat) (hn:1≤N) (t:Idx N→Idx N→K) (ht:FourPoint t):
    4*(N:K)≤sumIdx (fun i=>sumIdx (fun j=>error d t i j)) := by
  let e:Idx N→Idx N→K:=error d t
  have e0:∀i j,0≤e i j:=fun i j=>abs_nonneg _
  let B:K:=(N:K)
  let G:K:=2*B+1
  have hB:1≤B := by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn
    have hp:∀n:Nat,0≤(n:K):=by intro n;induction n with | zero=>rw [Semiring.natCast_zero];grind | succ n ih=>rw [Semiring.natCast_succ];grind
    change (1:K)≤((1+k:Nat):K)
    rw [Semiring.natCast_add,←Semiring.ofNat_eq_natCast];have hh:=hp k;grind
  have h1:=sumFin_mono (fun u:Fin N=>sumFin (fun _v:Fin N=>G))
    (fun u=>sumFin (fun v=>e (a u) (b v)+e (y N) (z N)+G/2*((e (a u) (y N)+e (b v) (z N))+(e (a u) (z N)+e (b v) (y N)))))
    (fun u=>sumFin_mono _ _ (total_err_pair N hn t ht u))
  have h2:=sumFin_mono (fun u:Fin N=>sumFin (fun _v:Fin N=>G))
    (fun u=>sumFin (fun v=>e (z N) (y N)+e (b v) (a u)+G/2*((e (z N) (b v)+e (y N) (a u))+(e (z N) (a u)+e (y N) (b v)))))
    (fun u=>sumFin_mono _ _ (total_err_reverse_pair N hn t ht u))
  simp only [sumFin_const,sumFin_add,sumFin_scale] at h1 h2
  rw [sumFin_comm (fun u v=>e (b v) (a u))] at h2
  let R:K:=B*G/2
  have hG:G/2≥B:=by dsimp [G];grind
  have hB0:0≤B:=by grind
  have hR:B*B≤R:=by have hh:=mul_le_left hG hB0;dsimp [R];grind
  have hR1:1≤R:=by have hh:=mul_le_left hB hB0;grind
  have hpos:0<R:=by grind
  have hmono:∀X:K,0≤X→X≤R*X:=by intro X hX;have hh:=mul_le_right hR1 hX;grind
  have hmono2:∀X:K,0≤X→B*(B*X)≤R*X:=by intro X hX;have hh:=mul_le_right hR hX;grind
  have hnAA:=sumFin_nonneg (fun i:Fin N=>sumFin (fun j:Fin N=>e (a i) (a j))) (fun i=>sumFin_nonneg _ (fun j=>e0 _ _))
  have hnAB:=sumFin_nonneg (fun i:Fin N=>sumFin (fun j:Fin N=>e (a i) (b j))) (fun i=>sumFin_nonneg _ (fun j=>e0 _ _))
  have hnBA:=sumFin_nonneg (fun i:Fin N=>sumFin (fun j:Fin N=>e (b i) (a j))) (fun i=>sumFin_nonneg _ (fun j=>e0 _ _))
  have hnBB:=sumFin_nonneg (fun i:Fin N=>sumFin (fun j:Fin N=>e (b i) (b j))) (fun i=>sumFin_nonneg _ (fun j=>e0 _ _))
  have hAA:=hmono _ hnAA
  have hAB:=hmono _ hnAB
  have hBA:=hmono _ hnBA
  have hBB:=hmono _ hnBB
  have hYZ:=hmono2 _ (e0 (y N) (z N))
  have hZY:=hmono2 _ (e0 (z N) (y N))
  have hYY:=hmono _ (e0 (y N) (y N))
  have hZZ:=hmono _ (e0 (z N) (z N))
  show 4*B≤sumIdx (fun i=>sumIdx (fun j=>e i j))
  unfold sumIdx
  simp only [sumFin_add]
  change 4*B≤((((sumFin (fun i:Fin N=>sumFin (fun j:Fin N=>e (a i) (a j))) + sumFin (fun i:Fin N=>sumFin (fun j:Fin N=>e (a i) (b j))))+sumFin (fun i:Fin N=>e (a i) (y N)))+sumFin (fun i:Fin N=>e (a i) (z N)))+
    (((sumFin (fun i:Fin N=>sumFin (fun j:Fin N=>e (b i) (a j))) + sumFin (fun i:Fin N=>sumFin (fun j:Fin N=>e (b i) (b j))))+sumFin (fun i:Fin N=>e (b i) (y N)))+sumFin (fun i:Fin N=>e (b i) (z N)))+
    (((sumFin (fun i:Fin N=>e (y N) (a i))+sumFin (fun i:Fin N=>e (y N) (b i)))+e (y N) (y N))+e (y N) (z N))+
    (((sumFin (fun i:Fin N=>e (z N) (a i))+sumFin (fun i:Fin N=>e (z N) (b i)))+e (z N) (y N))+e (z N) (z N)))
  clear hmono hmono2 ht hn
  have hYY0:=e0 (y N) (y N)
  have hZZ0:=e0 (z N) (z N)
  clear e0
  generalize sumFin (fun i:Fin N=>sumFin (fun j:Fin N=>e (a i) (a j)))=AA at *
  generalize sumFin (fun i:Fin N=>sumFin (fun j:Fin N=>e (a i) (b j)))=AB at *
  generalize sumFin (fun i:Fin N=>sumFin (fun j:Fin N=>e (b i) (a j)))=BA at *
  generalize sumFin (fun i:Fin N=>sumFin (fun j:Fin N=>e (b i) (b j)))=BB at *
  generalize sumFin (fun i:Fin N=>e (a i) (y N))=AY at *
  generalize sumFin (fun i:Fin N=>e (a i) (z N))=AZ at *
  generalize sumFin (fun i:Fin N=>e (b i) (y N))=BY at *
  generalize sumFin (fun i:Fin N=>e (b i) (z N))=BZ at *
  generalize sumFin (fun i:Fin N=>e (y N) (a i))=YA at *
  generalize sumFin (fun i:Fin N=>e (y N) (b i))=YB at *
  generalize sumFin (fun i:Fin N=>e (z N) (a i))=ZA at *
  generalize sumFin (fun i:Fin N=>e (z N) (b i))=ZB at *
  generalize e (y N) (y N)=YY at *
  generalize e (y N) (z N)=YZ at *
  generalize e (z N) (y N)=ZY at *
  generalize e (z N) (z N)=ZZ at *
  have hzero:0≤R*(AA+BB+YY+ZZ) := by
    have hh:0≤AA+BB+YY+ZZ:=by grind
    have hm:=mul_le_left hh (c:=R) (by grind)
    grind
  have hscaled : 4*B*R≤R*((((AA+AB)+AY)+AZ)+(((BA+BB)+BY)+BZ)+(((YA+YB)+YY)+YZ)+(((ZA+ZB)+ZY)+ZZ)) := by
    clear hAA hBB hYY hZZ
    dsimp [R,G,B] at *
    grind
  by_cases hfinal:4*B≤((((AA+AB)+AY)+AZ)+(((BA+BB)+BY)+BZ)+(((YA+YB)+YY)+YZ)+(((ZA+ZB)+ZY)+ZZ))
  · exact hfinal
  · have hlt : ((((AA+AB)+AY)+AZ)+(((BA+BB)+BY)+BZ)+(((YA+YB)+YY)+YZ)+(((ZA+ZB)+ZY)+ZZ)) < 4*B := by grind
    have hh:=OrderedRing.mul_lt_mul_of_pos_left hlt hpos
    grind

theorem sumIdx_mono {N:Nat} (f g:Idx N→K) (h:∀i,f i≤g i):sumIdx f≤sumIdx g := by
  unfold sumIdx
  have h1:=sumFin_mono _ _ (fun i:Fin N=>h (.inl (.inl i)))
  have h2:=sumFin_mono _ _ (fun i:Fin N=>h (.inl (.inr i)))
  have h3:=h (.inr false)
  have h4:=h (.inr true)
  grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumIdx_scale {N:Nat} (c:K) (f:Idx N→K):
    sumIdx (fun i=>c*f i)=c*sumIdx f := by
  unfold sumIdx
  rw [sumFin_scale,sumFin_scale];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumIdx_const {N:Nat} (c:K):
    sumIdx (fun _:Idx N=>c)=(2*(N:K)+2)*c := by
  unfold sumIdx;simp only [sumFin_const];grind
omit [Std.LawfulOrderLT K] in
theorem sq_pos (x:K) (h:0<x):0<x^2 := by
  rw [show (x^2:K)=x*x by grind]
  have hh:=OrderedRing.mul_lt_mul_of_pos_left h h
  grind
theorem inv_nonneg (x:K) (h:0<x):0≤x⁻¹ := by
  by_cases hn:0≤x⁻¹
  · exact hn
  · have hh:x⁻¹<0:=by grind
    have hm:=OrderedRing.mul_lt_mul_of_pos_left hh h
    have hcan:x*x⁻¹=1:=Field.mul_inv_cancel (by grind)
    rw [hcan] at hm
    grind
theorem meanErr_lower (N:Nat) (hn:1≤N) (t:Idx N→Idx N→K) (ht:FourPoint t) :
    let m:K:=2*(N:K)+2
    4*(N:K)/m^2≤sumIdx (fun i=>sumIdx (fun j=>error d t i j))/m^2 := by
  dsimp only
  have h:=total_err N hn t ht
  have hN:(0:K)≤(N:K):=by induction N with | zero=>rw [Semiring.natCast_zero];grind | succ n ih=>rw [Semiring.natCast_succ];grind
  have hpos:(0:K)<(2*(N:K)+2)^2:=sq_pos _ (by grind)
  have hdiv:(0:K)≤((2*(N:K)+2)^2)⁻¹:=inv_nonneg _ hpos
  rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
  exact mul_le_right h hdiv
theorem abs_scale (c x:K) (hc:0≤c):absK (c*x)=c*absK x := by
  unfold absK
  by_cases h:0≤x
  · have hh:0≤c*x:=by have hmul:=mul_le_left h hc;grind
    rw [if_pos h,if_pos hh]
  · by_cases hz:c=0
    · rw [hz];grind
    · have hlt:x<0:=by grind
      have hcp:0<c:=by grind
      have hm:=OrderedRing.mul_lt_mul_of_pos_left hlt hcp
      have hh:¬0≤c*x:=by grind
      rw [if_neg h,if_neg hh]
      grind
theorem scale_tree {N:Nat} (c:K) (hc:0≤c) (t:Idx N→Idx N→K) (ht:FourPoint t):FourPoint (fun i j=>c*t i j) := by
  intro i j k l
  rcases ht i j k l with h|h
  · apply Or.inl
    have hh:=mul_le_left h hc
    grind
  · apply Or.inr
    have hh:=mul_le_left h hc
    grind
theorem scaled_total_error (N:Nat) (hn:1≤N) (t:Idx N→Idx N→K) (ht:FourPoint t) :
    let m:K:=2*(N:K)+2
    m≤sumIdx (fun i=>sumIdx (fun j=>absK (m^2*d i j-t i j)))/m^2 := by
  dsimp only
  let m:K:=2*(N:K)+2
  have hN:(1:K)≤(N:K) := by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn
    have hp:∀n:Nat,0≤(n:K):=by intro n;induction n with | zero=>rw [Semiring.natCast_zero];grind | succ n ih=>rw [Semiring.natCast_succ];grind
    rw [Semiring.natCast_add,←Semiring.ofNat_eq_natCast];have hh:=hp k;grind
  have hm:0<m^2:=sq_pos _ (by dsimp [m];grind)
  have hi:0≤(m^2)⁻¹:=inv_nonneg _ hm
  have hne:m^2≠0:=by intro hz;rw [hz] at hm;grind
  have hcan:m^2*(m^2)⁻¹=1:=Field.mul_inv_cancel hne
  have h:=total_err N hn (fun i j=>(m^2)⁻¹*t i j) (scale_tree _ hi t ht)
  have hscale:(fun i j:Idx N=>absK (m^2*d i j-t i j))=(fun i j=>m^2*error d (fun i j=>(m^2)⁻¹*t i j) i j) := by
    funext i j
    unfold error
    rw [←abs_scale _ _ (by grind : (0:K)≤m^2)]
    congr 1
    grind
  have hmap:(fun i:Idx N=>sumIdx (fun j=>absK (m^2*d i j-t i j)))=(fun i:Idx N=>sumIdx (fun j=>m^2*error d (fun i j=>(m^2)⁻¹*t i j) i j)) := by
    funext i
    rw [show (fun j:Idx N=>absK (m^2*d i j-t i j))=(fun j=>m^2*error d (fun i j=>(m^2)⁻¹*t i j) i j) from congrFun hscale i]
  change m≤sumIdx (fun i=>sumIdx (fun j=>absK (m^2*d i j-t i j)))/m^2
  rw [hmap]
  have hsum:sumIdx (fun i:Idx N=>sumIdx (fun j:Idx N=>m^2*error d (fun i j=>(m^2)⁻¹*t i j) i j))=
    m^2*sumIdx (fun i:Idx N=>sumIdx (fun j:Idx N=>error d (fun i j=>(m^2)⁻¹*t i j) i j)) := by
    have hh:(fun i:Idx N=>sumIdx (fun j:Idx N=>m^2*error d (fun i j=>(m^2)⁻¹*t i j) i j))=
      (fun i=>m^2*sumIdx (fun j:Idx N=>error d (fun i j=>(m^2)⁻¹*t i j) i j)) := by
      funext i;exact sumIdx_scale _ _
    rw [hh,sumIdx_scale]
  rw [hsum]
  change m≤m^2*sumIdx (fun i:Idx N=>sumIdx (fun j:Idx N=>error d (fun i j=>(m^2)⁻¹*t i j) i j))/m^2
  have H:(m^2*sumIdx (fun i:Idx N=>sumIdx (fun j:Idx N=>error d (fun i j=>(m^2)⁻¹*t i j) i j)))/m^2=
      sumIdx (fun i:Idx N=>sumIdx (fun j:Idx N=>error d (fun i j=>(m^2)⁻¹*t i j) i j)):=by grind
  rw [H]
  have hml:m≤4*(N:K):=by dsimp [m];grind
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_sb (N:Nat):sumIdx (fun i:Idx N=>sumIdx (fun j=>sumIdx (fun k=>(sb i j k:K))))=24*(N:K) := by
  unfold sumIdx
  simp only [sb,sumFin_add,sumFin_const,Bool.false_eq_true,Bool.true_eq_false,if_false,
    Semiring.natCast_zero]
  grind
theorem total_slim_bound (N:Nat) (S:Idx N→Idx N→Idx N→K) (h:∀i j k,S i j k≤(sb i j k:K)):
    sumIdx (fun i=>sumIdx (fun j=>sumIdx (S i j)))≤24*(N:K) := by
  have hmon:=sumIdx_mono _ _ (fun i:Idx N=>sumIdx_mono _ _ (fun j:Idx N=>sumIdx_mono _ _ (fun k:Idx N=>h i j k)))
  rw [sum_sb] at hmon
  exact hmon
theorem scaled_slim_bound (N:Nat) (S:Idx N→Idx N→Idx N→K) (h:∀i j k,S i j k≤(sb i j k:K)):
    let m:K:=2*(N:K)+2
    sumIdx (fun i=>sumIdx (fun j=>sumIdx (fun k=>m^2*S i j k)))/m^3≤12 := by
  dsimp only
  let m:K:=2*(N:K)+2
  have hn:(0:K)≤(N:K):=by induction N with | zero=>rw [Semiring.natCast_zero];grind | succ n ih=>rw [Semiring.natCast_succ];grind
  have hm:0<m:=by dsimp [m];grind
  have hm2:0<m^2:=sq_pos _ hm
  have hm3:0<m^3:=by
    rw [show (m^3:K)=m^2*m by grind]
    have hh:=OrderedRing.mul_lt_mul_of_pos_left hm hm2
    grind
  have hsum:=total_slim_bound N S h
  have hmap:(fun i:Idx N=>sumIdx (fun j=>sumIdx (fun k=>m^2*S i j k)))=(fun i=>m^2*sumIdx (fun j=>sumIdx (S i j))) := by
    funext i
    have hh:(fun j:Idx N=>sumIdx (fun k=>m^2*S i j k))=(fun j=>m^2*sumIdx (S i j)):=by funext j;exact sumIdx_scale _ _
    rw [hh,sumIdx_scale]
  change sumIdx (fun i=>sumIdx (fun j=>sumIdx (fun k=>m^2*S i j k)))/m^3≤12
  rw [hmap,sumIdx_scale]
  have hbound:sumIdx (fun i=>sumIdx (fun j=>sumIdx (S i j)))≤12*m:=by dsimp [m];grind
  have hscaled:=mul_le_left hbound (c:=m^2) (by grind : 0≤m^2)
  have hh:m^2*(12*m)=12*m^3:=by grind
  rw [hh] at hscaled
  have hfin:=mul_le_right hscaled (inv_nonneg _ hm3)
  have hn3:m^3≠0:=by intro hz;rw [hz] at hm3;grind
  have hcan:=Field.mul_inv_cancel hn3
  rw [Field.div_eq_mul_inv]
  grind

theorem natCast_le {n m:Nat} (h:n≤m):(n:K)≤(m:K) := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
  rw [Semiring.natCast_add]
  have hp:∀n:Nat,0≤(n:K):=by intro n;induction n with | zero=>rw [Semiring.natCast_zero];grind | succ n ih=>rw [Semiring.natCast_succ];grind
  have hh:=hp d
  grind
theorem finite_slim_total (N:Nat) (T:∀i j k:Idx N,Triangle i j k):
    sumIdx (fun i=>sumIdx (fun j=>sumIdx (fun k=>(slim (T i j k):K))))≤24*(N:K) :=
  total_slim_bound N _ (fun i j k=>natCast_le (slim_bound (T i j k)))
theorem finite_obstruction (N:Nat) (hn:1≤N) (T:∀i j k:Idx N,Triangle i j k) (t:Idx N→Idx N→K) (ht:FourPoint t):
    let m:K:=2*(N:K)+2
    let S:=sumIdx (fun i=>sumIdx (fun j=>sumIdx (fun k=>(slim (T i j k):K))))
    let E:=sumIdx (fun i=>sumIdx (fun j=>error d t i j))
    S/m^3≤24*(N:K)/m^3∧4*(N:K)/m^2≤E/m^2∧m/6*(S/m^3)≤E/m^2 := by
  dsimp only
  let m:K:=2*(N:K)+2
  let S:=sumIdx (fun i=>sumIdx (fun j=>sumIdx (fun k=>(slim (T i j k):K))))
  let E:=sumIdx (fun i=>sumIdx (fun j=>error d t i j))
  have hn0:(0:K)≤(N:K):=by simpa only [Semiring.natCast_zero] using (natCast_le (K:=K) (Nat.zero_le N))
  have hm:0<m:=by dsimp [m];grind
  have hm2:0<m^2:=sq_pos _ hm
  have hm3:0<m^3:=by
    rw [show (m^3:K)=m^2*m by grind]
    have hh:=OrderedRing.mul_lt_mul_of_pos_left hm hm2
    grind
  have hS:S≤24*(N:K):=finite_slim_total N T
  have hE:4*(N:K)≤E:=total_err N hn t ht
  change S/m^3≤24*(N:K)/m^3∧4*(N:K)/m^2≤E/m^2∧m/6*(S/m^3)≤E/m^2
  constructor
  · rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
    exact mul_le_right hS (inv_nonneg _ hm3)
  constructor
  · rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
    exact mul_le_right hE (inv_nonneg _ hm2)
  · have hSE:S/6≤E:=by grind
    have hscaled:=mul_le_right hSE (inv_nonneg _ hm2)
    have hn2:m^2≠0:=by intro hz;rw [hz] at hm2;grind
    have hn3:m^3≠0:=by intro hz;rw [hz] at hm3;grind
    have hcan2:=Field.mul_inv_cancel hn2
    have hcan3:=Field.mul_inv_cancel hn3
    have heq:m/6*(S/m^3)=(S/6)*(m^2)⁻¹:=by
      have hpow:m^3=m^2*m:=by grind
      have hmul:(m^3)⁻¹*m=(m^2)⁻¹:=by
        have hh:m^2*((m^3)⁻¹*m)=1:=by rw [←hcan3];rw [hpow] at hcan3 ⊢;grind
        grind
      grind
    rw [heq]
    simp only [Field.div_eq_mul_inv] at hscaled ⊢
    exact hscaled
theorem bounded_slim_linear_error (N:Nat) (hn:1≤N) (T:∀i j k:Idx N,Triangle i j k) (t:Idx N→Idx N→K) (ht:FourPoint t):
    let m:K:=2*(N:K)+2
    sumIdx (fun i=>sumIdx (fun j=>sumIdx (fun k=>m^2*(slim (T i j k):K))))/m^3≤12 ∧
      m≤sumIdx (fun i=>sumIdx (fun j=>absK (m^2*d i j-t i j)))/m^2 :=
  ⟨scaled_slim_bound N _ (fun i j k=>natCast_le (slim_bound (T i j k))),scaled_total_error N hn t ht⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_append_generic (xs ys:List K):(xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil=>simp;grind
  | cons x xs ih=>simp only [List.cons_append,List.sum_cons,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumIdx_list {N:Nat} (f:Idx N→K):sumIdx f=((markedList N).map f).sum := by
  unfold sumIdx markedList sumFin
  rw [List.map_append,List.map_append,List.map_map,List.map_map,sum_append_generic,sum_append_generic]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [Function.comp_def]
  grind

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem adj_loopless (u:Vx N):¬Adj u u := by cases u <;> simp [Adj] <;> omega
theorem finite_obstruction_full (N:Nat) (hn:1≤N):
    (∀v:Vx N,v∈vertices N↔keep v) ∧
    (∀u v:{x:Vx N//keep x},Nonempty (FiniteWalk u v)) ∧
    (∀u v:Vx N,Adj u v→Adj v u) ∧ (∀u:Vx N,¬Adj u u) ∧
    (markedList N).Nodup ∧ (markedList N).length=2*N+2 ∧
    (∀i:Idx N,i∈markedList N) ∧ (∀i j:Idx N,mark i=mark j→i=j) ∧
    (∀i j:Idx N,(∃p:FiniteWalk (mark i) (mark j),p.val.len=dm i j)∧∀p:FiniteWalk (mark i) (mark j),dm i j≤p.val.len) ∧
    (∀i j k:Idx N,Nonempty (Triangle i j k)) ∧
    ∀ (T:∀i j k:Idx N,Triangle i j k) (t:Idx N→Idx N→K),FourPoint t→
      let m:K:=2*(N:K)+2
      let S:=sumIdx (fun i=>sumIdx (fun j=>sumIdx (fun k=>(slim (T i j k):K))))
      let E:=sumIdx (fun i=>sumIdx (fun j=>error d t i j))
      S/m^3≤24*(N:K)/m^3∧4*(N:K)/m^2≤E/m^2∧m/6*(S/m^3)≤E/m^2 ∧
      sumIdx (fun i=>sumIdx (fun j=>sumIdx (fun k=>m^2*(slim (T i j k):K))))/m^3≤12 ∧
      m≤sumIdx (fun i=>sumIdx (fun j=>absK (m^2*d i j-t i j)))/m^2 := by
  refine ⟨vertices_complete,finite_connected,fun _ _=>adj_symm,adj_loopless,marked_nodup N,marked_card N,marked_complete,mark_inj,finite_marked_exact,triangle_exists,?_⟩
  intro T t ht
  have h:=finite_obstruction N hn T t ht
  have h' := bounded_slim_linear_error N hn T t ht
  exact ⟨h.1,h.2.1,h.2.2,h'.1,h'.2⟩
end Fit

end GilbertQ7Core





#print axioms GilbertQ7Core.abs_nonneg
#print axioms GilbertQ7Core.abs_bound
#print axioms GilbertQ7Core.abs_add
#print axioms GilbertQ7Core.mul_le_right
#print axioms GilbertQ7Core.mul_le_left
#print axioms GilbertQ7Core.quad
#print axioms GilbertQ7Core.sumList_mono
#print axioms GilbertQ7Core.sumFin_mono
#print axioms GilbertQ7Core.sumList_const
#print axioms GilbertQ7Core.sumFin_const
#print axioms GilbertQ7Core.sumList_add
#print axioms GilbertQ7Core.sumFin_add
#print axioms GilbertQ7Core.sumList_scale
#print axioms GilbertQ7Core.sumFin_scale
#print axioms GilbertQ7Core.sumFin_nonneg
#print axioms GilbertQ7Core.sumList_comm
#print axioms GilbertQ7Core.sumFin_comm
#print axioms GilbertQ7Core.total_err_pair
#print axioms GilbertQ7Core.total_err_reverse_pair
#print axioms GilbertQ7Core.total_err
#print axioms GilbertQ7Core.sumIdx_mono
#print axioms GilbertQ7Core.sumIdx_scale
#print axioms GilbertQ7Core.sumIdx_const
#print axioms GilbertQ7Core.sq_pos
#print axioms GilbertQ7Core.inv_nonneg
#print axioms GilbertQ7Core.meanErr_lower
#print axioms GilbertQ7Core.abs_scale
#print axioms GilbertQ7Core.scale_tree
#print axioms GilbertQ7Core.scaled_total_error
#print axioms GilbertQ7Core.sum_sb
#print axioms GilbertQ7Core.total_slim_bound
#print axioms GilbertQ7Core.scaled_slim_bound
#print axioms GilbertQ7Core.natCast_le
#print axioms GilbertQ7Core.finite_slim_total
#print axioms GilbertQ7Core.finite_obstruction
#print axioms GilbertQ7Core.bounded_slim_linear_error
#print axioms GilbertQ7Core.sum_append_generic
#print axioms GilbertQ7Core.sumIdx_list
#print axioms GilbertQ7Core.adj_loopless
#print axioms GilbertQ7Core.finite_obstruction_full

