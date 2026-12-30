import GilbertQ7Fit
namespace GilbertQ7Clone
open Lean.Grind GilbertQ7Core
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
theorem total_err_from_pairs (N:Nat) (hn:1≤N) (e:Idx N→Idx N→K)
    (e0:∀i j,0≤e i j)
    (hp:∀u v:Fin N,(2*(N:K)+1)≤e (a u) (b v)+e (y N) (z N)+
      (2*(N:K)+1)/2*((e (a u) (y N)+e (b v) (z N))+(e (a u) (z N)+e (b v) (y N))))
    (hr:∀u v:Fin N,(2*(N:K)+1)≤e (z N) (y N)+e (b v) (a u)+
      (2*(N:K)+1)/2*((e (z N) (b v)+e (y N) (a u))+(e (z N) (a u)+e (y N) (b v)))):
    4*(N:K)≤sumIdx (fun i=>sumIdx (fun j=>e i j)) := by
  let B:K:=(N:K)
  let G:K:=2*B+1
  have hB:1≤B := by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn
    have hp:∀n:Nat,0≤(n:K):=by intro n;induction n with | zero=>rw [Semiring.natCast_zero];grind | succ n ih=>rw [Semiring.natCast_succ];grind
    change (1:K)≤((1+k:Nat):K)
    rw [Semiring.natCast_add,←Semiring.ofNat_eq_natCast];have hh:=hp k;grind
  have h1:=sumFin_mono (fun u:Fin N=>sumFin (fun _v:Fin N=>G))
    (fun u=>sumFin (fun v=>e (a u) (b v)+e (y N) (z N)+G/2*((e (a u) (y N)+e (b v) (z N))+(e (a u) (z N)+e (b v) (y N)))))
    (fun u=>sumFin_mono _ _ (hp u))
  have h2:=sumFin_mono (fun u:Fin N=>sumFin (fun _v:Fin N=>G))
    (fun u=>sumFin (fun v=>e (z N) (y N)+e (b v) (a u)+G/2*((e (z N) (b v)+e (y N) (a u))+(e (z N) (a u)+e (y N) (b v)))))
    (fun u=>sumFin_mono _ _ (hr u))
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
  clear hmono hmono2 hp hr hn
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



theorem natPos {J:Nat} (hJ:0<J):(0:K)<(J:K) := by
  cases J with
  | zero=>omega
  | succ j=>
    rw [Semiring.natCast_succ]
    have h:0≤(j:K):=by simpa only [Semiring.natCast_zero] using (natCast_le (K:=K) (Nat.zero_le j))
    grind

def avg2 {J:Nat} (f:Fin J→Fin J→K):K :=
  (sumFin (fun i=>sumFin (f i)))/(J:K)^2
def avg4 {J:Nat} (f:Fin J→Fin J→Fin J→Fin J→K):K :=
  (sumFin (fun i=>sumFin (fun j=>sumFin (fun k=>sumFin (f i j k)))))/(J:K)^4

theorem avg2_nonneg {J:Nat} (hJ:0<J) (f:Fin J→Fin J→K) (hf:∀i j,0≤f i j):
    0≤avg2 f := by
  unfold avg2
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg (sumFin_nonneg _ (fun i=>sumFin_nonneg _ (hf i))) (inv_nonneg _ (sq_pos _ (natPos hJ)))

theorem avg2_mono {J:Nat} (hJ:0<J) (f g:Fin J→Fin J→K) (h:∀i j,f i j≤g i j):
    avg2 f≤avg2 g := by
  unfold avg2
  rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
  exact mul_le_right (sumFin_mono _ _ (fun i=>sumFin_mono _ _ (h i))) (inv_nonneg _ (sq_pos _ (natPos hJ)))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem avg2_add {J:Nat} (f g:Fin J→Fin J→K):
    avg2 (fun i j=>f i j+g i j)=avg2 f+avg2 g := by
  unfold avg2
  simp only [sumFin_add,Field.div_eq_mul_inv]
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem avg2_scale {J:Nat} (a:K) (f:Fin J→Fin J→K):
    avg2 (fun i j=>a*f i j)=a*avg2 f := by
  unfold avg2
  simp only [sumFin_scale,Field.div_eq_mul_inv]
  grind

theorem avg2_const {J:Nat} (hJ:0<J) (a:K):avg2 (fun (_ _:Fin J)=>a)=a := by
  unfold avg2
  simp only [sumFin_const,Field.div_eq_mul_inv]
  have hpos:=sq_pos _ (natPos (K:=K) hJ)
  have hcan:=Field.mul_inv_cancel (show (J:K)^2≠0 by grind)
  calc
    _=a*((J:K)^2*((J:K)^2)⁻¹):=by grind
    _=a:=by rw [hcan];grind

theorem avg4_mono {J:Nat} (hJ:0<J) (f g:Fin J→Fin J→Fin J→Fin J→K) (h:∀i j k l,f i j k l≤g i j k l):
    avg4 f≤avg4 g := by
  unfold avg4
  rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
  have hp:0<(J:K)^4:=by
    have ht:=sq_pos _ (sq_pos _ (natPos (K:=K) hJ))
    have hEq:(((J:K)^2)^2)=(J:K)^4:=by grind
    rwa [hEq] at ht
  exact mul_le_right (sumFin_mono _ _ (fun i=>sumFin_mono _ _ (fun j=>sumFin_mono _ _ (fun k=>sumFin_mono _ _ (h i j k))))) (inv_nonneg _ hp)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem avg4_add {J:Nat} (f g:Fin J→Fin J→Fin J→Fin J→K):
    avg4 (fun i j k l=>f i j k l+g i j k l)=avg4 f+avg4 g := by
  unfold avg4
  simp only [sumFin_add,Field.div_eq_mul_inv]
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem avg4_scale {J:Nat} (a:K) (f:Fin J→Fin J→Fin J→Fin J→K):
    avg4 (fun i j k l=>a*f i j k l)=a*avg4 f := by
  unfold avg4
  simp only [sumFin_scale,Field.div_eq_mul_inv]
  grind

theorem avg4_const {J:Nat} (hJ:0<J) (a:K):avg4 (fun (_ _ _ _:Fin J)=>a)=a := by
  unfold avg4
  simp only [sumFin_const,Field.div_eq_mul_inv]
  have hpos:=sq_pos _ (sq_pos _ (natPos (K:=K) hJ))
  have hEq:(((J:K)^2)^2)=(J:K)^4:=by grind
  rw [hEq] at hpos
  have hcan:=Field.mul_inv_cancel (show (J:K)^4≠0 by grind)
  calc
    _=a*((J:K)^4*((J:K)^4)⁻¹):=by grind
    _=a:=by rw [hcan];grind

theorem avg4_cancel2 {J:Nat} (hJ:0<J) (a:K) :
    ((J:K)^2*a)/(J:K)^4=a/(J:K)^2 := by
  have hp:=sq_pos _ (natPos (K:=K) hJ)
  have hp4:=sq_pos _ hp
  have he:(((J:K)^2)^2)=(J:K)^4:=by grind
  rw [he] at hp4
  have hc:=Field.mul_inv_cancel (show (J:K)^2≠0 by grind)
  have hc4:=Field.mul_inv_cancel (show (J:K)^4≠0 by grind)
  simp only [Field.div_eq_mul_inv]
  calc
    _=(((J:K)^2*a)*((J:K)^4)⁻¹)*((J:K)^2*((J:K)^2)⁻¹):=by rw [hc];grind
    _=a*((J:K)^4*((J:K)^4)⁻¹)*((J:K)^2)⁻¹:=by grind
    _=_:=by rw [hc4];grind

theorem avg4_12 {J:Nat} (hJ:0<J) (f:Fin J→Fin J→K):
    avg4 (fun i j _ _=>f i j)=avg2 f := by
  unfold avg4 avg2
  simp only [sumFin_const,sumFin_scale]
  rw [←avg4_cancel2 hJ]
  congr 1
  grind
theorem avg4_13 {J:Nat} (hJ:0<J) (f:Fin J→Fin J→K):
    avg4 (fun i _ k _=>f i k)=avg2 f := by
  unfold avg4 avg2
  simp only [sumFin_const,sumFin_scale]
  rw [←avg4_cancel2 hJ]
  congr 1
  grind
theorem avg4_14 {J:Nat} (hJ:0<J) (f:Fin J→Fin J→K):
    avg4 (fun i _ _ l=>f i l)=avg2 f := by
  unfold avg4 avg2
  simp only [sumFin_const,sumFin_scale]
  rw [←avg4_cancel2 hJ]
  congr 1
  grind
theorem avg4_23 {J:Nat} (hJ:0<J) (f:Fin J→Fin J→K):
    avg4 (fun _ j k _=>f j k)=avg2 f := by
  unfold avg4 avg2
  simp only [sumFin_const,sumFin_scale]
  rw [←avg4_cancel2 hJ]
  congr 1
  grind
theorem avg4_24 {J:Nat} (hJ:0<J) (f:Fin J→Fin J→K):
    avg4 (fun _ j _ l=>f j l)=avg2 f := by
  unfold avg4 avg2
  simp only [sumFin_const,sumFin_scale]
  rw [←avg4_cancel2 hJ]
  congr 1
  grind
theorem avg4_34 {J:Nat} (hJ:0<J) (f:Fin J→Fin J→K):
    avg4 (fun _ _ k l=>f k l)=avg2 f := by
  unfold avg4 avg2
  simp only [sumFin_const]
  rw [←avg4_cancel2 hJ]
  congr 1
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem avg2_swap {J:Nat} (f:Fin J→Fin J→K):
    avg2 (fun i j=>f j i)=avg2 f := by
  unfold avg2
  rw [sumFin_comm f]


abbrev Clone (N J:Nat):=Idx N × Fin J
def CloneFourPoint (t:Clone N J→Clone N J→K):Prop :=
  ∀i j k l,t i k+t j l≤t i j+t k l ∨ t i k+t j l≤t i l+t j k
def selectSlot (i:Idx N) (p q r s:Fin J):Fin J :=
  match i with
  | .inl (.inl _) => p
  | .inl (.inr _) => q
  | .inr false => r
  | .inr true => s
noncomputable def rawErr (t:Clone N J→Clone N J→K) (i j:Idx N) (p q:Fin J):K :=
  absK (d i j-t (i,p) (j,q))
noncomputable def avgErr (t:Clone N J→Clone N J→K) (i j:Idx N):K :=
  avg2 (rawErr t i j)
theorem cloned_pair (N J:Nat) (hn:1≤N) (hJ:0<J) (t:Clone N J→Clone N J→K) (ht:CloneFourPoint t)
    (u v:Fin N):
    (2*(N:K)+1)≤avgErr t (a u) (b v)+avgErr t (y N) (z N)+
      (2*(N:K)+1)/2*((avgErr t (a u) (y N)+avgErr t (b v) (z N))+
      (avgErr t (a u) (z N)+avgErr t (b v) (y N))) := by
  let G:K:=2*(N:K)+1
  have hh:∀p q r s:Fin J,G≤rawErr t (a u) (b v) p q+rawErr t (y N) (z N) r s+
      G/2*((rawErr t (a u) (y N) p r+rawErr t (b v) (z N) q s)+
      (rawErr t (a u) (z N) p s+rawErr t (b v) (y N) q r)) := by
    intro p q r s
    let fit:Idx N→Idx N→K:=fun i j=>t (i,selectSlot i p q r s) (j,selectSlot j p q r s)
    have hf:FourPoint fit:=by intro i j k l; exact ht _ _ _ _
    have hp:=total_err_pair N hn fit hf u v
    simpa [fit,error,rawErr,selectSlot,a,b,y,z,G] using hp
  have ha:=avg4_mono hJ _ _ hh
  rw [avg4_const hJ] at ha
  simp only [avg4_add,avg4_scale,avg4_12 hJ,avg4_34 hJ,avg4_13 hJ,avg4_24 hJ,avg4_14 hJ,avg4_23 hJ] at ha
  exact ha

theorem cloned_reverse_pair (N J:Nat) (hn:1≤N) (hJ:0<J) (t:Clone N J→Clone N J→K) (ht:CloneFourPoint t)
    (u v:Fin N):
    (2*(N:K)+1)≤avgErr t (z N) (y N)+avgErr t (b v) (a u)+
      (2*(N:K)+1)/2*((avgErr t (z N) (b v)+avgErr t (y N) (a u))+
      (avgErr t (z N) (a u)+avgErr t (y N) (b v))) := by
  let G:K:=2*(N:K)+1
  have hh:∀p q r s:Fin J,G≤rawErr t (z N) (y N) p q+rawErr t (b v) (a u) r s+
      G/2*((rawErr t (z N) (b v) p r+rawErr t (y N) (a u) q s)+
      (rawErr t (z N) (a u) p s+rawErr t (y N) (b v) q r)) := by
    intro p q r s
    let fit:Idx N→Idx N→K:=fun i j=>t (i,selectSlot i s r q p) (j,selectSlot j s r q p)
    have hf:FourPoint fit:=by intro i j k l; exact ht _ _ _ _
    have hp:=total_err_reverse_pair N hn fit hf u v
    simpa [fit,error,rawErr,selectSlot,a,b,y,z,G] using hp
  have ha:=avg4_mono hJ _ _ hh
  rw [avg4_const hJ] at ha
  simp only [avg4_add,avg4_scale,avg4_12 hJ,avg4_34 hJ,avg4_13 hJ,avg4_24 hJ,avg4_14 hJ,avg4_23 hJ] at ha
  exact ha

theorem cloned_unscaled_error (N J:Nat) (hn:1≤N) (hJ:0<J) (t:Clone N J→Clone N J→K) (ht:CloneFourPoint t):
    4*(N:K)≤sumIdx (fun i=>sumIdx (fun j=>avgErr t i j)) :=
  total_err_from_pairs N hn _ (fun _i _j=>avg2_nonneg hJ _ (fun _p _q=>abs_nonneg _))
    (cloned_pair N J hn hJ t ht) (cloned_reverse_pair N J hn hJ t ht)

theorem clone_scale {N J:Nat} (c:K) (hc:0≤c) (t:Clone N J→Clone N J→K) (ht:CloneFourPoint t):
    CloneFourPoint (fun i j=>c*t i j) := by
  intro i j k l
  rcases ht i j k l with h|h
  · exact Or.inl (by have hh:=mul_le_left h hc;grind)
  · exact Or.inr (by have hh:=mul_le_left h hc;grind)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem d_self (i:Idx N):d (K:=K) i i=0 := by
  rcases i with x|x
  · rcases x with x|x <;> simp [d,dm,phi,pt,Semiring.natCast_zero]
  · cases x <;> simp [d,dm,phi,pt,ad,Semiring.natCast_zero]

def cloneDist (L:K) (p q:Clone N J):K :=
  if p=q then 0 else L*d p.1 q.1+2
theorem clone_shift_bound (L:K) (p q:Clone N J):
    absK (L*d p.1 q.1-cloneDist L p q)≤2 := by
  by_cases h:p=q
  · subst q
    simp [cloneDist,d_self]
    unfold absK
    grind
  · rw [cloneDist,if_neg h]
    unfold absK
    grind

noncomputable def cloneErr (L:K) (t:Clone N J→Clone N J→K) (i j:Idx N):K :=
  avg2 (fun p q=>absK (cloneDist L (i,p) (j,q)-t (i,p) (j,q)))

theorem clone_error_comparison (N J:Nat) (hJ:0<J) (L:K) (hL:0<L)
    (t:Clone N J→Clone N J→K) (i j:Idx N):
    L*avgErr (fun x y=>L⁻¹*t x y) i j≤cloneErr L t i j+2 := by
  have hc:=Field.mul_inv_cancel (show L≠0 by grind)
  have hmap:∀p q:Fin J,L*rawErr (fun x y=>L⁻¹*t x y) i j p q≤
      absK (cloneDist L (i,p) (j,q)-t (i,p) (j,q))+2 := by
    intro p q
    unfold rawErr
    rw [←abs_scale _ _ (show 0≤L by grind)]
    have hEq:L*(d i j-L⁻¹*t (i,p) (j,q)) =
       (cloneDist L (i,p) (j,q)-t (i,p) (j,q))+
       (L*d i j-cloneDist L (i,p) (j,q)) := by
      calc
        _ = L*d i j-(L*L⁻¹)*t (i,p) (j,q) := by grind
        _ = _ := by rw [hc];grind
    rw [hEq]
    have ha:=abs_add (cloneDist L (i,p) (j,q)-t (i,p) (j,q)) (L*d i j-cloneDist L (i,p) (j,q))
    have hb:=clone_shift_bound L (i,p) (j,q)
    exact Std.le_trans ha (by grind)
  have ha:=avg2_mono hJ _ _ hmap
  rw [avg2_scale,avg2_add,avg2_const hJ] at ha
  exact ha


omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumIdx_add' {N:Nat} (f g:Idx N→K):
    sumIdx (fun i=>f i+g i)=sumIdx f+sumIdx g := by
  unfold sumIdx
  simp only [sumFin_add]
  grind

theorem cloned_scaled_error (N J:Nat) (hn:1≤N) (hJ:0<J)
    (t:Clone N J→Clone N J→K) (ht:CloneFourPoint t):
    let m:K:=2*(N:K)+2
    m-2≤sumIdx (fun i=>sumIdx (fun j=>cloneErr (m^2) t i j))/m^2 := by
  dsimp only
  let m:K:=2*(N:K)+2
  have hN:0<(N:K):=natPos (by omega)
  have hm:0<m:=by dsimp [m];grind
  let L:K:=m^2
  have hL:0<L:=sq_pos _ hm
  let fit:Clone N J→Clone N J→K:=fun i j=>L⁻¹*t i j
  have hf:CloneFourPoint fit:=clone_scale _ (inv_nonneg _ hL) _ ht
  have hb:=cloned_unscaled_error N J hn hJ fit hf
  have hc:∀i j:Idx N,L*avgErr fit i j≤cloneErr L t i j+2 :=
    clone_error_comparison N J hJ L hL t
  have hs:=sumIdx_mono _ _ (fun i=>sumIdx_mono _ _ (hc i))
  have hl:(fun i:Idx N=>sumIdx (fun j=>L*avgErr fit i j))=
      (fun i:Idx N=>L*sumIdx (fun j=>avgErr fit i j)):=by
    funext i;exact sumIdx_scale _ _
  have hr:(fun i:Idx N=>sumIdx (fun j=>cloneErr L t i j+2))=
      (fun i:Idx N=>sumIdx (fun j=>cloneErr L t i j)+m*2):=by
    funext i
    rw [sumIdx_add',sumIdx_const]
  rw [hl,sumIdx_scale,hr,sumIdx_add',sumIdx_const] at hs
  have hscale:=mul_le_left hb (show 0≤L by grind)
  have hsum:L*(4*(N:K)-2)≤sumIdx (fun i=>sumIdx (fun j=>cloneErr L t i j)):=by
    have hEq:m*(m*2)=L*2:=by dsimp [L];grind
    change L*sumIdx (fun i=>sumIdx (fun j=>avgErr fit i j))≤
      sumIdx (fun i=>sumIdx (fun j=>cloneErr L t i j))+m*(m*2) at hs
    rw [hEq] at hs
    grind
  have hfin:=mul_le_right hsum (inv_nonneg _ hL)
  have hne:L≠0:=by intro hz;rw [hz] at hL;grind
  have hcancel:=Field.mul_inv_cancel hne
  have hlast:4*(N:K)-2≤sumIdx (fun i=>sumIdx (fun j=>cloneErr L t i j))/L := by
    rw [Field.div_eq_mul_inv]
    calc
      _ = (4*(N:K)-2)*(L*L⁻¹) :=by rw [hcancel];grind
      _ = (L*(4*(N:K)-2))*L⁻¹ :=by grind
      _ ≤ _ := hfin
  change m-2≤sumIdx (fun i=>sumIdx (fun j=>cloneErr L t i j))/L
  have hlm:m-2≤4*(N:K)-2:=by
    have hN1:(1:K)≤(N:K):=by
      have hp:=natCast_le (K:=K) hn
      simpa only [←Semiring.ofNat_eq_natCast] using hp
    dsimp [m];grind
  exact Std.le_trans hlm hlast


def sumClone {N J:Nat} (f:Clone N J→K):K :=
  sumIdx (fun i=>sumFin (fun p=>f (i,p)))
abbrev Ambient (N J B:Nat):=Clone N J ⊕ Fin B
def sumAmbient {N J B:Nat} (f:Ambient N J B→K):K :=
  sumClone (fun p=>f (.inl p))+sumFin (fun u=>f (.inr u))

theorem sumClone_mono {N J:Nat} (f g:Clone N J→K) (h:∀p,f p≤g p):
    sumClone f≤sumClone g :=
  sumIdx_mono _ _ (fun i=>sumFin_mono _ _ (fun p=>h (i,p)))
theorem sumClone_nonneg {N J:Nat} (f:Clone N J→K) (h:∀p,0≤f p):
    0≤sumClone f := by
  unfold sumClone sumIdx
  have ha:=sumFin_nonneg (fun i:Fin N=>sumFin (fun p:Fin J=>f (a i,p))) (fun i=>sumFin_nonneg _ (fun p=>h (_,p)))
  have hb:=sumFin_nonneg (fun i:Fin N=>sumFin (fun p:Fin J=>f (b i,p))) (fun i=>sumFin_nonneg _ (fun p=>h (_,p)))
  have hy:=sumFin_nonneg (fun p:Fin J=>f (y N,p)) (fun p=>h (_,p))
  have hz:=sumFin_nonneg (fun p:Fin J=>f (z N,p)) (fun p=>h (_,p))
  change 0≤((sumFin (fun i:Fin N=>sumFin (fun p:Fin J=>f (a i,p)))+
    sumFin (fun i:Fin N=>sumFin (fun p:Fin J=>f (b i,p))))+
    sumFin (fun p:Fin J=>f (y N,p)))+sumFin (fun p:Fin J=>f (z N,p))
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumIdx_commFin {N J:Nat} (f:Idx N→Fin J→K):
    sumIdx (fun i=>sumFin (f i))=sumFin (fun p=>sumIdx (fun i=>f i p)) := by
  unfold sumIdx
  simp only [sumFin_add]
  rw [sumFin_comm (fun i:Fin N=>f (.inl (.inl i))),
      sumFin_comm (fun i:Fin N=>f (.inl (.inr i)))]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumClone_const {N J:Nat} (c:K):
    sumClone (N:=N) (J:=J) (fun _=>c)=(2*(N:K)+2)*(J:K)*c := by
  unfold sumClone
  simp only [sumFin_const,sumIdx_const]
  grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumAmbient_const {N J B:Nat} (c:K):
    sumAmbient (N:=N) (J:=J) (B:=B) (fun _=>c)=((2*(N:K)+2)*(J:K)+(B:K))*c := by
  unfold sumAmbient
  simp only [sumClone_const,sumFin_const]
  grind

theorem sumAmbient_mono {N J B:Nat} (f g:Ambient N J B→K) (h:∀v,f v≤g v):
    sumAmbient f≤sumAmbient g := by
  unfold sumAmbient
  have h1:=sumClone_mono _ _ (fun p=>h (.inl p))
  have h2:=sumFin_mono _ _ (fun u=>h (.inr u))
  grind

theorem sumAmbient_nonneg {N J B:Nat} (f:Ambient N J B→K) (h:∀v,0≤f v):
    0≤sumAmbient f := by
  unfold sumAmbient
  have h1:=sumClone_nonneg _ (fun p=>h (.inl p))
  have h2:=sumFin_nonneg _ (fun u=>h (.inr u))
  grind

theorem sumAmbient_clone_le {N J B:Nat} (f:Ambient N J B→K) (h:∀v,0≤f v):
    sumClone (fun p=>f (.inl p))≤sumAmbient f := by
  unfold sumAmbient
  have h2:=sumFin_nonneg _ (fun u=>h (.inr u))
  grind

theorem sumClone_pair_eq {N J:Nat} (hJ:0<J) (f:Clone N J→Clone N J→K):
    sumClone (fun p=>sumClone (fun q=>f p q))=
      (J:K)^2*sumIdx (fun i=>sumIdx (fun j=>avg2 (fun p q=>f (i,p) (j,q)))) := by
  unfold sumClone
  have hh:(fun i:Idx N=>sumFin (fun p:Fin J=>sumIdx (fun j:Idx N=>sumFin (fun q:Fin J=>f (i,p) (j,q)))))=
      (fun i:Idx N=>sumIdx (fun j:Idx N=>sumFin (fun p:Fin J=>sumFin (fun q:Fin J=>f (i,p) (j,q))))) := by
    funext i
    exact (sumIdx_commFin (fun j p=>sumFin (fun q=>f (i,p) (j,q)))).symm
  rw [hh]
  have hJ2:=sq_pos _ (natPos (K:=K) hJ)
  have hne:(J:K)^2≠0:=by intro hz;rw [hz] at hJ2;grind
  have hc:=Field.mul_inv_cancel hne
  have hmap:(fun i:Idx N=>sumIdx (fun j:Idx N=>sumFin (fun p:Fin J=>sumFin (fun q:Fin J=>f (i,p) (j,q)))))=
      (fun i:Idx N=>(J:K)^2*sumIdx (fun j:Idx N=>avg2 (fun p q=>f (i,p) (j,q)))) := by
    funext i
    rw [←sumIdx_scale]
    apply congrArg sumIdx
    funext j
    unfold avg2
    rw [Field.div_eq_mul_inv]
    calc
      _ = ((J:K)^2*((J:K)^2)⁻¹)*sumFin (fun p:Fin J=>sumFin (fun q:Fin J=>f (i,p) (j,q))) :=by rw [hc];grind
      _ = _ :=by grind
  rw [hmap,sumIdx_scale]

theorem ambient_pair_lower (N J B:Nat) (hn:1≤N) (hJ:0<J)
    (D T:Ambient N J B→Ambient N J B→K)
    (hmetric:∀p q:Clone N J,D (.inl p) (.inl q)=cloneDist ((2*(N:K)+2)^2) p q)
    (ht:∀i j k l,T i k+T j l≤T i j+T k l ∨ T i k+T j l≤T i l+T j k):
    let m:K:=2*(N:K)+2
    (m-2)*(m*(J:K))^2≤sumAmbient (fun x=>sumAmbient (fun y=>absK (D x y-T x y))) := by
  dsimp only
  let m:K:=2*(N:K)+2
  let fit:Clone N J→Clone N J→K:=fun p q=>T (.inl p) (.inl q)
  have hfit:CloneFourPoint fit:=fun i j k l=>ht _ _ _ _
  have hl:=cloned_scaled_error N J hn hJ fit hfit
  have hm:0<m:=by have hp:=natPos (K:=K) (show 0<N by omega);dsimp [m];grind
  have hm2:=sq_pos _ hm
  have hne:m^2≠0:=by intro hz;rw [hz] at hm2;grind
  have hmcan:=Field.mul_inv_cancel hne
  have hmul:=mul_le_left hl (show 0≤m^2 by grind)
  have heq:m^2*(sumIdx (fun i=>sumIdx (fun j=>cloneErr (m^2) fit i j))/m^2)=
      sumIdx (fun i=>sumIdx (fun j=>cloneErr (m^2) fit i j)) :=by
    rw [Field.div_eq_mul_inv]
    calc
      _=(m^2*(m^2)⁻¹)*sumIdx (fun i=>sumIdx (fun j=>cloneErr (m^2) fit i j)):=by grind
      _=_:=by rw [hmcan];grind
  change m^2*(m-2)≤m^2*(sumIdx (fun i=>sumIdx (fun j=>cloneErr (m^2) fit i j))/m^2) at hmul
  rw [heq] at hmul
  have hJ2:=sq_pos _ (natPos (K:=K) hJ)
  have hs:=mul_le_left hmul (show 0≤(J:K)^2 by grind)
  have hpair:=sumClone_pair_eq hJ (fun p q:Clone N J=>absK (cloneDist (m^2) p q-fit p q))
  change sumClone (fun p:Clone N J=>sumClone (fun q:Clone N J=>absK (cloneDist (m^2) p q-fit p q)))=
      (J:K)^2*sumIdx (fun i=>sumIdx (fun j=>cloneErr (m^2) fit i j)) at hpair
  rw [←hpair] at hs
  have hfun:(fun p:Clone N J=>sumClone (fun q:Clone N J=>absK (cloneDist (m^2) p q-fit p q)))=
      (fun p:Clone N J=>sumClone (fun q:Clone N J=>absK (D (.inl p) (.inl q)-T (.inl p) (.inl q)))):=by
    funext p;apply congrArg sumClone;funext q
    rw [hmetric p q]
  rw [hfun] at hs
  have ha:=sumClone_mono (fun p:Clone N J=>sumClone (fun q:Clone N J=>absK (D (.inl p) (.inl q)-T (.inl p) (.inl q))))
     (fun p:Clone N J=>sumAmbient (fun y=>absK (D (.inl p) y-T (.inl p) y)))
     (fun p=>sumAmbient_clone_le _ (fun y=>abs_nonneg (D (.inl p) y-T (.inl p) y)))
  have hb:=sumAmbient_clone_le (fun x=>sumAmbient (fun y=>absK (D x y-T x y))) (fun x=>sumAmbient_nonneg _ (fun y=>abs_nonneg (D x y-T x y)))
  have hfin:=Std.le_trans hs (Std.le_trans ha hb)
  change (m-2)*(m*(J:K))^2≤_
  calc
    _=(J:K)^2*(m^2*(m-2)):=by grind
    _≤_:=hfin


omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumClone_add {N J:Nat} (f g:Clone N J→K):
    sumClone (fun p=>f p+g p)=sumClone f+sumClone g := by
  unfold sumClone
  simp only [sumFin_add,sumIdx_add']
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumClone_scale {N J:Nat} (a:K) (f:Clone N J→K):
    sumClone (fun p=>a*f p)=a*sumClone f := by
  unfold sumClone
  simp only [sumFin_scale,sumIdx_scale]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumClone_proj {N J:Nat} (f:Idx N→K):
    sumClone (J:=J) (fun p=>f p.1)=(J:K)*sumIdx f := by
  unfold sumClone
  simp only [sumFin_const,sumIdx_scale]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumAmbient_add {N J B:Nat} (f g:Ambient N J B→K):
    sumAmbient (fun p=>f p+g p)=sumAmbient f+sumAmbient g := by
  unfold sumAmbient
  simp only [sumClone_add,sumFin_add]
  grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumAmbient_scale {N J B:Nat} (a:K) (f:Ambient N J B→K):
    sumAmbient (fun p=>a*f p)=a*sumAmbient f := by
  unfold sumAmbient
  simp only [sumClone_scale,sumFin_scale]
  grind

def cloneBit (v:Ambient N J B):K := match v with
  | .inl _=>1
  | .inr _=>0
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumCloneBit (N J B:Nat):
    sumAmbient (fun v:Ambient N J B=>cloneBit (K:=K) v)=(2*(N:K)+2)*(J:K) := by
  unfold sumAmbient cloneBit
  rw [sumClone_const,sumFin_const]
  grind

def extendClone3 (f:Clone N J→Clone N J→Clone N J→K) (x y z:Ambient N J B):K :=
  match x,y,z with
  | .inl p,.inl q,.inl r=>f p q r
  | _,_,_=>0
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumAmbient_extendClone3 {N J B:Nat} (f:Clone N J→Clone N J→Clone N J→K):
    sumAmbient (fun x:Ambient N J B=>sumAmbient (fun y=>sumAmbient (fun z=>extendClone3 f x y z)))=
      sumClone (fun p=>sumClone (fun q=>sumClone (f p q))) := by
  unfold sumAmbient
  simp only [extendClone3]
  simp only [sumFin_const,sumClone_const]
  have h1:(fun p:Clone N J=>sumClone (fun q:Clone N J=>sumClone (f p q)+(B:K)*0)+
      (B:K)*((2*(N:K)+2)*(J:K)*0+(B:K)*0))=
      (fun p=>sumClone (fun q=>sumClone (f p q))) := by
    funext p
    rw [show (fun q:Clone N J=>sumClone (f p q)+(B:K)*0)=(fun q=>sumClone (f p q)) by funext q;grind]
    grind
  rw [h1]
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumAmbient_bad3 (N J B:Nat):
    let C:K:=(2*(N:K)+2)*(J:K)
    let T:K:=C+(B:K)
    sumAmbient (fun x:Ambient N J B=>sumAmbient (fun y:Ambient N J B=>sumAmbient (fun z:Ambient N J B=>
      1-cloneBit x*cloneBit y*cloneBit z)))=T^3-C^3 := by
  dsimp only
  have hmap:∀ x y z:Ambient N J B,1-cloneBit (K:=K) x*cloneBit y*cloneBit z=
      1+(-1:K)*(cloneBit x*cloneBit y*cloneBit z):=by intro x y z;grind
  simp only [hmap]
  have hinner:∀x y:Ambient N J B,sumAmbient (fun z:Ambient N J B=>1+(-1:K)*(cloneBit x*cloneBit y*cloneBit z))=
      ((2*(N:K)+2)*(J:K)+(B:K))+(-1:K)*(cloneBit x*cloneBit y)*((2*(N:K)+2)*(J:K)) := by
    intro x y
    rw [sumAmbient_add,sumAmbient_const]
    have h:(fun z:Ambient N J B=>(-1:K)*(cloneBit x*cloneBit y*cloneBit z))=
        (fun z=>((-1:K)*(cloneBit x*cloneBit y))*cloneBit z):=by funext z;grind
    rw [h,sumAmbient_scale,sumCloneBit]
    grind
  simp only [hinner]
  let C:K:=(2*(N:K)+2)*(J:K)
  let T:K:=C+(B:K)
  change sumAmbient (fun x:Ambient N J B=>sumAmbient (fun y:Ambient N J B=>T+(-1:K)*(cloneBit x*cloneBit y)*C))=T^3-C^3
  have hh:(fun x:Ambient N J B=>sumAmbient (fun y:Ambient N J B=>T+(-1:K)*(cloneBit x*cloneBit y)*C))=
      (fun x=>T*T+(-1:K)*(cloneBit x*C)*C):=by
    funext x
    rw [sumAmbient_add,sumAmbient_const]
    have h:(fun y:Ambient N J B=>(-1:K)*(cloneBit x*cloneBit y)*C)=(fun y=>((-1:K)*cloneBit x*C)*cloneBit y):=by
      funext y;grind
    rw [h,sumAmbient_scale,sumCloneBit]
    dsimp [C,T]
    grind
  rw [hh,sumAmbient_add,sumAmbient_const]
  have h3:(fun x:Ambient N J B=>(-1:K)*(cloneBit x*C)*C)=(fun x=>((-1:K)*C*C)*cloneBit x):=by funext x;grind
  rw [h3,sumAmbient_scale,sumCloneBit]
  dsimp [C,T]
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumClone_sb (N J:Nat) (L:K):
    sumClone (fun p:Clone N J=>sumClone (fun q:Clone N J=>sumClone (fun r:Clone N J=>5*L*(sb p.1 q.1 r.1:K))))=
      (J:K)^3*5*L*24*(N:K) := by
  have h1:∀p q:Clone N J,sumClone (fun r:Clone N J=>5*L*(sb p.1 q.1 r.1:K))=
      (J:K)*(5*L*sumIdx (fun k:Idx N=>(sb p.1 q.1 k:K))):=by
    intro p q
    unfold sumClone
    simp only [sumFin_const,sumIdx_scale]
  simp only [h1]
  have h2:(fun p:Clone N J=>sumClone (fun q:Clone N J=>(J:K)*(5*L*sumIdx (fun k:Idx N=>(sb p.1 q.1 k:K)))))=
      (fun p=>(J:K)*((J:K)*(5*L*sumIdx (fun j:Idx N=>sumIdx (fun k:Idx N=>(sb p.1 j k:K)))))):=by
    funext p
    unfold sumClone
    simp only [sumFin_const,sumIdx_scale]
  rw [h2]
  unfold sumClone
  simp only [sumFin_const,sumIdx_scale,sum_sb]
  grind

theorem ambient_slim_total (N J B:Nat) (L:K)
    (S:Ambient N J B→Ambient N J B→Ambient N J B→K)
    (hAll:∀x y z,S x y z≤10*L)
    (hClone:∀p q r:Clone N J,S (.inl p) (.inl q) (.inl r)≤5*L*(sb p.1 q.1 r.1:K)):
    let C:K:=(2*(N:K)+2)*(J:K)
    let T:K:=C+(B:K)
    sumAmbient (fun x=>sumAmbient (fun y=>sumAmbient (S x y)))≤
      (J:K)^3*5*L*24*(N:K)+10*L*(T^3-C^3) := by
  dsimp only
  let F:Clone N J→Clone N J→Clone N J→K:=fun p q r=>5*L*(sb p.1 q.1 r.1:K)
  have h:∀x y z:Ambient N J B,S x y z≤extendClone3 F x y z+10*L*(1-cloneBit x*cloneBit y*cloneBit z) := by
    intro x y z
    rcases x with p|p <;> rcases y with q|q <;> rcases z with r|r
    · simp only [extendClone3,cloneBit,F]
      have hh:=hClone p q r
      grind
    · simp only [extendClone3,cloneBit]
      have hh:=hAll (.inl p) (.inl q) (.inr r)
      grind
    · simp only [extendClone3,cloneBit]
      have hh:=hAll (.inl p) (.inr q) (.inl r)
      grind
    · simp only [extendClone3,cloneBit]
      have hh:=hAll (.inl p) (.inr q) (.inr r)
      grind
    · simp only [extendClone3,cloneBit]
      have hh:=hAll (.inr p) (.inl q) (.inl r)
      grind
    · simp only [extendClone3,cloneBit]
      have hh:=hAll (.inr p) (.inl q) (.inr r)
      grind
    · simp only [extendClone3,cloneBit]
      have hh:=hAll (.inr p) (.inr q) (.inl r)
      grind
    · simp only [extendClone3,cloneBit]
      have hh:=hAll (.inr p) (.inr q) (.inr r)
      grind
  have hs:=sumAmbient_mono _ _ (fun x=>sumAmbient_mono _ _ (fun y=>sumAmbient_mono _ _ (h x y)))
  simp only [sumAmbient_add,sumAmbient_scale] at hs
  rw [sumAmbient_extendClone3] at hs
  dsimp [F] at hs
  rw [sumClone_sb,sumAmbient_bad3] at hs
  exact hs


def ladderEdges (N:Nat):List (Vx N × Vx N) :=
  (List.range (N+1)).map (fun i=>(Vx.l i,Vx.l (i+1))) ++
  (List.range (N+1)).map (fun i=>(Vx.r i,Vx.r (i+1))) ++
  [(Vx.l 0,Vx.r 0)] ++
  (List.range (N+1)).map (fun i=>(Vx.l (i+1),Vx.c i)) ++
  (List.range (N+1)).map (fun i=>(Vx.c i,Vx.r (i+1))) ++
  (List.finRange N).map (fun i=>(Vx.A i,Vx.r 0)) ++
  (List.finRange N).map (fun i=>(Vx.B i,Vx.l 0))
theorem ladderEdges_card (N:Nat):(ladderEdges N).length=6*N+5 := by
  simp [ladderEdges]
  omega

theorem ladderEdges_sound (p:Vx N×Vx N) (hp:p∈ladderEdges N):
    Adj p.1 p.2 ∧ keep p.1 ∧ keep p.2 := by
  simp only [ladderEdges,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with ((((((h|h)|h)|h)|h)|h)|h)
  · obtain ⟨i,hi,rfl⟩:=h
    simp [Adj,keep,List.mem_range] at hi ⊢
    omega
  · obtain ⟨i,hi,rfl⟩:=h
    simp [Adj,keep,List.mem_range] at hi ⊢
    omega
  · subst p; simp [Adj,keep]
  · obtain ⟨i,hi,rfl⟩:=h
    simp [Adj,keep,List.mem_range] at hi ⊢
    omega
  · obtain ⟨i,hi,rfl⟩:=h
    simp [Adj,keep,List.mem_range] at hi ⊢
    omega
  · obtain ⟨i,hi,rfl⟩:=h
    simp [Adj,keep]
  · obtain ⟨i,hi,rfl⟩:=h
    simp [Adj,keep]

def baseCount (N:Nat):Nat:=(vertices N).length+(((2*N+2)^2)-1)*(ladderEdges N).length
def cloneCount (N:Nat):Nat:=(markedList N).length*N^4
theorem baseCount_exact (N:Nat):baseCount N=24*N^3+68*N^2+63*N+20 := by
  unfold baseCount
  rw [vertices_card,ladderEdges_card]
  have he:(2*N+2)^2=4*N^2+8*N+4:=by grind
  rw [he]
  have hsub:4*N^2+8*N+4-1=4*N^2+8*N+3:=by omega
  rw [hsub]
  grind
theorem cloneCount_exact (N:Nat):cloneCount N=2*N^5+2*N^4 := by
  unfold cloneCount
  rw [marked_card]
  grind

theorem count_field_bounds (N:Nat) (hn:1≤N):
    let x:K:=(N:K)
    let B:K:=24*x^3+68*x^2+63*x+20
    let C:K:=2*x^5+2*x^4
    let L:K:=(2*x+2)^2
    0≤B ∧ 2*x^5≤B+C ∧ B+C≤179*x^5 ∧ L*B≤1400*C := by
  dsimp only
  let x:K:=(N:K)
  have hx:1≤x:=by
    have hp:=natCast_le (K:=K) hn
    change (1:K)≤(N:K)
    simpa only [←Semiring.ofNat_eq_natCast] using hp
  have h0:0≤x:=by grind
  have h1:0<x:=by grind
  have hx2:x≤x^2:=by have hh:=mul_le_left hx h0;grind
  have h2:0≤x^2:=by have hh:=OrderedRing.mul_nonneg h0 h0;grind
  have hx3:x^2≤x^3:=by have hh:=mul_le_left hx h2;grind
  have h3:0≤x^3:=by have hh:=mul_le_left h0 h2;grind
  have hx4:x^3≤x^4:=by have hh:=mul_le_left hx h3;grind
  have h4:0≤x^4:=by have hh:=mul_le_left h0 h3;grind
  have hx5:x^4≤x^5:=by have hh:=mul_le_left hx h4;grind
  have h5:0≤x^5:=by have hh:=mul_le_left h0 h4;grind
  let B:K:=24*x^3+68*x^2+63*x+20
  let C:K:=2*x^5+2*x^4
  let L:K:=(2*x+2)^2
  have hB0:0≤B:=by dsimp [B];grind
  have hB:B≤175*x^3:=by dsimp [B];grind
  have hC:2*x^5≤C:=by dsimp [C];grind
  have hC2:C≤4*x^5:=by dsimp [C];grind
  have hL:L≤16*x^2:=by
    have hh:2*x+2≤4*x:=by grind
    have ha:=mul_le_right hh (show 0≤2*x+2 by grind)
    have hb:=mul_le_left hh (show 0≤4*x by grind)
    dsimp [L]
    grind
  have hLB:=mul_le_right hL hB0
  have hBB:=mul_le_left hB (show 0≤16*x^2 by grind)
  have hlarge:=mul_le_left hC (show (0:K)≤1400 by grind)
  change 0≤B ∧ 2*x^5≤B+C ∧ B+C≤179*x^5 ∧ L*B≤1400*C
  exact ⟨hB0,by grind,by grind,by grind⟩


theorem ladderEdges_complete (u v:Vx N) (hu:keep u) (hv:keep v) (h:Adj u v):
    (u,v)∈ladderEdges N ∨ (v,u)∈ladderEdges N := by
  cases u <;> cases v <;> simp [Adj,keep,ladderEdges,List.mem_map,List.mem_range] at * <;> try omega
  case l.l i j =>
    rcases h with h|h
    · exact Or.inl ⟨i,by omega,rfl,h⟩
    · exact Or.inr ⟨j,by omega,rfl,h⟩
  case r.r i j =>
    rcases h with h|h
    · exact Or.inl ⟨i,by omega,rfl,h⟩
    · exact Or.inr ⟨j,by omega,rfl,h⟩
  case r.c i j => exact ⟨j,by omega,rfl,h.symm⟩
  case c.r i j => exact ⟨i,by omega,rfl,h.symm⟩


theorem ladderEdges_nodup (N:Nat):(ladderEdges N).Nodup := by
  unfold ladderEdges
  simp only [List.nodup_append]
  repeat' apply And.intro
  all_goals first
    | (apply List.Pairwise.map _ _ (List.nodup_range); intro u v h he; exact h (by simp_all))
    | (apply List.Pairwise.map _ _ (List.nodup_finRange N); intro u v h he; exact h (by simp_all))
    | (simp)
    | (intro a ha b hb; simp [List.mem_append,List.mem_map,List.mem_range] at ha hb; grind)
  all_goals grind


omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem baseCount_cast (N:Nat):
    (baseCount N:K)=24*(N:K)^3+68*(N:K)^2+63*(N:K)+20 := by
  rw [baseCount_exact]
  simp only [Semiring.natCast_add,Semiring.natCast_mul,Semiring.natCast_pow]
  simp only [←Semiring.ofNat_eq_natCast]

theorem actual_count_bounds (N:Nat) (hn:1≤N):
    let x:K:=(N:K)
    let m:K:=2*x+2
    let L:K:=m^2
    let J:K:=((N^4:Nat):K)
    let B:K:=(baseCount N:K)
    let C:K:=m*J
    let T:K:=C+B
    0≤B ∧ 0<C ∧ C≤T ∧ T≤90*C ∧ 2*x^5≤T ∧ T≤179*x^5 ∧ L*B≤1400*C := by
  dsimp only
  rw [baseCount_cast,Semiring.natCast_pow]
  have h:=count_field_bounds (K:=K) N hn
  dsimp only at h
  obtain ⟨hB,hlo,hhi,hLB⟩:=h
  let x:K:=(N:K)
  let m:K:=2*x+2
  let B:K:=24*x^3+68*x^2+63*x+20
  let C:K:=m*x^4
  let T:K:=C+B
  have hx:0<x:=natPos (by omega)
  have hm:0<m:=by dsimp [m];grind
  have h4:0<x^4:=by
    have hp:=sq_pos _ (sq_pos _ hx)
    have he:((x^2)^2)=x^4:=by grind
    rwa [he] at hp
  have hC:0<C:=OrderedRing.mul_pos hm h4
  have hClo:2*x^5≤C:=by dsimp [C,m];grind
  have hT: T≤90*C:=by
    have hh:T≤179*x^5:=by dsimp [T,C,m,B,x] at *;grind
    have hh':179*x^5≤90*C:=by have hp:=mul_le_left hClo (show (0:K)≤90 by grind);grind
    exact Std.le_trans hh hh'
  change 0≤B ∧ 0<C ∧ C≤T ∧ T≤90*C ∧ 2*x^5≤T ∧ T≤179*x^5 ∧ m^2*B≤1400*C
  exact ⟨hB,hC,by dsimp [T];grind,hT,by dsimp [T,C,m,B,x] at *;grind,by dsimp [T,C,m,B,x] at *;grind,by dsimp [C,m,B,x] at *;grind⟩

theorem actual_uniform_pair_total (N:Nat) (hn:1≤N)
    (D Tfit:Ambient N (N^4) (baseCount N)→Ambient N (N^4) (baseCount N)→K)
    (hmetric:∀p q:Clone N (N^4),D (.inl p) (.inl q)=cloneDist ((2*(N:K)+2)^2) p q)
    (ht:∀i j k l,Tfit i k+Tfit j l≤Tfit i j+Tfit k l ∨ Tfit i k+Tfit j l≤Tfit i l+Tfit j k):
    let m:K:=2*(N:K)+2
    let C:K:=m*((N^4:Nat):K)
    let T:K:=C+(baseCount N:K)
    (m-2)*T^2≤8100*sumAmbient (fun x=>sumAmbient (fun y=>absK (D x y-Tfit x y))) := by
  dsimp only
  let m:K:=2*(N:K)+2
  let C:K:=m*((N^4:Nat):K)
  let T:K:=C+(baseCount N:K)
  obtain ⟨hB,hC,hCT,hTC,_,_,_⟩:=actual_count_bounds (K:=K) N hn
  change 0<C at hC
  change C≤T at hCT
  change T≤90*C at hTC
  have hT:0≤T:=by grind
  have h90:0≤90*C:=by grind
  have h1:=mul_le_right hTC hT
  have h2:=mul_le_left hTC h90
  have hT2:T^2≤8100*C^2:=by grind
  have hN0:0≤(N:K):=by have h:=natPos (K:=K) (show 0<N by omega);grind
  have hm0:0≤m-2:=by dsimp [m];grind
  have hJ:0<N^4:=Nat.pow_pos (by omega)
  have hl:=ambient_pair_lower N (N^4) (baseCount N) hn hJ D Tfit hmetric ht
  change (m-2)*C^2≤_ at hl
  have hh:=mul_le_left hT2 hm0
  have hh2:=mul_le_left hl (show (0:K)≤8100 by grind)
  change (m-2)*T^2≤_
  exact Std.le_trans hh (by grind)

theorem actual_uniform_slim_total (N:Nat) (hn:1≤N)
    (S:Ambient N (N^4) (baseCount N)→Ambient N (N^4) (baseCount N)→Ambient N (N^4) (baseCount N)→K)
    (hAll:∀x y z,S x y z≤10*(2*(N:K)+2)^2)
    (hClone:∀p q r:Clone N (N^4),S (.inl p) (.inl q) (.inl r)≤5*(2*(N:K)+2)^2*(sb p.1 q.1 r.1:K)):
    let m:K:=2*(N:K)+2
    let C:K:=m*((N^4:Nat):K)
    let T:K:=C+(baseCount N:K)
    sumAmbient (fun x=>sumAmbient (fun y=>sumAmbient (S x y)))≤42060*T^3 := by
  dsimp only
  let m:K:=2*(N:K)+2
  let L:K:=m^2
  let J:K:=((N^4:Nat):K)
  let B:K:=(baseCount N:K)
  let C:K:=m*J
  let T:K:=C+B
  obtain ⟨hB,hC,hCT,_,_,_,hLB⟩:=actual_count_bounds (K:=K) N hn
  change 0≤B at hB
  change 0<C at hC
  change C≤T at hCT
  change L*B≤1400*C at hLB
  have hx:0<(N:K):=natPos (by omega)
  have hm:0<m:=by dsimp [m];grind
  have hL:0<L:=sq_pos _ hm
  have hJ:0<J:=natPos (K:=K) (Nat.pow_pos (show 0<N by omega))
  have hJ3:0≤J^3:=by
    have h:=OrderedRing.mul_nonneg (show 0≤J by grind) (show 0≤J^2 by have hh:=sq_pos _ hJ;grind)
    grind
  have hT:0<T:=by grind
  have hT2:0≤T^2:=by have h:=sq_pos _ hT;grind
  have hC2:0≤C^2:=by have h:=sq_pos _ hC;grind
  have h1:=mul_le_right hCT (show 0≤C by grind)
  have h2:=mul_le_left hCT (show 0≤T by grind)
  have hC2T:C^2≤T^2:=by grind
  have h3:=mul_le_right hCT hC2
  have h4:=mul_le_left hC2T (show 0≤T by grind)
  have hC3T:C^3≤T^3:=by grind
  have hpoly:T^2+T*C+C^2≤3*T^2:=by grind
  have hLB0:0≤L*B:=OrderedRing.mul_nonneg (by grind) hB
  have hbad:=mul_le_left hpoly hLB0
  have hbad2:=mul_le_right hLB (show 0≤3*T^2 by grind)
  have hbad3:=mul_le_right hCT hT2
  have hbadFinal:L*(T^3-C^3)≤4200*T^3:=by
    have he:T^3-C^3=B*(T^2+T*C+C^2):=by dsimp [T];grind
    rw [he]
    have ht:=mul_le_left hbad3 (show (0:K)≤4200 by grind)
    grind
  have hA:24*(N:K)≤12*m:=by dsimp [m];grind
  have hmul:=mul_le_left hA (show 0≤J^3*5*L by
    have hh:=OrderedRing.mul_nonneg hJ3 (show (0:K)≤5 by grind)
    exact OrderedRing.mul_nonneg hh (by grind))
  have hclone:J^3*5*L*24*(N:K)≤60*C^3:=by
    have he:J^3*5*L*(12*m)=60*C^3:=by dsimp [C,L];grind
    rw [he] at hmul
    grind
  have hbound:=ambient_slim_total N (N^4) (baseCount N) L S hAll hClone
  change sumAmbient (fun x=>sumAmbient (fun y=>sumAmbient (S x y)))≤
    J^3*5*L*24*(N:K)+10*L*(T^3-C^3) at hbound
  have hh1:=mul_le_left hC3T (show (0:K)≤60 by grind)
  have hh2:=mul_le_left hbadFinal (show (0:K)≤10 by grind)
  change sumAmbient (fun x=>sumAmbient (fun y=>sumAmbient (S x y)))≤42060*T^3
  grind

end GilbertQ7Clone

#print axioms GilbertQ7Clone.cloned_pair
#print axioms GilbertQ7Clone.cloned_reverse_pair
#print axioms GilbertQ7Clone.cloned_unscaled_error
#print axioms GilbertQ7Clone.clone_shift_bound
#print axioms GilbertQ7Clone.cloned_scaled_error

#print axioms GilbertQ7Clone.sumClone_pair_eq
#print axioms GilbertQ7Clone.ambient_pair_lower

#print axioms GilbertQ7Clone.sumAmbient_extendClone3
#print axioms GilbertQ7Clone.sumAmbient_bad3
#print axioms GilbertQ7Clone.sumClone_sb
#print axioms GilbertQ7Clone.ambient_slim_total

#print axioms GilbertQ7Clone.ladderEdges_sound
#print axioms GilbertQ7Clone.ladderEdges_complete
#print axioms GilbertQ7Clone.ladderEdges_nodup
#print axioms GilbertQ7Clone.baseCount_exact
#print axioms GilbertQ7Clone.cloneCount_exact
#print axioms GilbertQ7Clone.count_field_bounds

#print axioms GilbertQ7Clone.baseCount_cast
#print axioms GilbertQ7Clone.actual_count_bounds
#print axioms GilbertQ7Clone.actual_uniform_pair_total
#print axioms GilbertQ7Clone.actual_uniform_slim_total
