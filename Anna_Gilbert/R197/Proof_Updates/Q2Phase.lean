import Q2Disjoint
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2Phase
open Q2TraceBuild Q2ChosenTrace Q2Priority Q2Disjoint Q2Offsets Q2GraphWalk Q2RawDecomp

def count (x : Nat→Fin 3) (start : Nat) : Nat→Nat
| 0 => 0
| n+1 => count x start n + if x (start+n)=x (start+n+1) then 0 else 1

theorem count_split (x : Nat→Fin 3) (start a b : Nat) :
    count x start (a+b)=count x start a+count x (start+a) b := by
  induction b with
  | zero => simp [count]
  | succ b ih =>
    change count x start (a+b)+(if x (start+(a+b))=x (start+(a+b)+1) then 0 else 1) =
      count x start a+(count x (start+a) b+(if x ((start+a)+b)=x ((start+a)+b+1) then 0 else 1))
    rw [ih]
    simp [Nat.add_assoc]

theorem count_one (x : Nat→Fin 3) (start : Nat) : count x start 1≤1 := by
  simp [count]
  split <;> omega

theorem count_same (x y : Nat→Fin 3) (start len : Nat)
    (h : ∀ k≤len,x (start+k)=y (start+k)) :
    count x start len=count y start len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    have hh := ih (fun k hk=>h k (by omega))
    rw [count,count,hh,h len (by omega)]
    have h' := h (len+1) (by omega)
    rw [show start+(len+1)=start+len+1 by omega] at h'
    rw [h']

def defaultFrame : Frame := ⟨0,1,2,by decide,by decide,by decide⟩

def frameAt (x y : Nat→Fin 3) (k : Nat) : Frame :=
  if h : x k≠y k then
    ⟨x k,y k,other (x k) (y k),h,Ne.symm (other_ne_cap _ _ h.symm),Ne.symm (other_ne _ _ h)⟩
  else defaultFrame

theorem frame_correct (x y : Nat→Fin 3) (k : Nat) (h : x k≠y k) :
    (frameAt x y k).x=x k ∧ (frameAt x y k).y=y k := by
  simp [frameAt,h]

theorem disjoint_counts (ops : Nat→Op) (init : State) (s r : Bool)
    (start len : Nat) (x y : Nat→Fin 3) (dx dy : Nat→Int)
    (hx : ∀ k,k<len→Ordinary ops init (start+k) s (x k) (x (k+1)) (dx k))
    (hy : ∀ k,k<len→Ordinary ops init (start+k) r (y k) (y (k+1)) (dy k))
    (hn : ∀ k,k≤len→Norm (numerical ops init (start+k)))
    (hu : ∀ k<len,∀ c w,ops (start+k)=.upper c w→0<w)
    (hk : ∀ k<len,∀ c w,ops (start+k)=.keep c w→0≤w)
    (hne : ∀ k≤len,x k≠y k) :
    count x 0 len≤1 ∧ count y 0 len≤1 := by
  let a := frameAt x y
  have hX (k : Nat) (hl : k<len) :
      Ordinary ops init (start+k) s (a k).x (a (k+1)).x (dx k) := by
    rw [(frame_correct x y k (hne k (by omega))).1,
      (frame_correct x y (k+1) (hne (k+1) (by omega))).1]
    exact hx k hl
  have hY (k : Nat) (hl : k<len) :
      Ordinary ops init (start+k) r (a k).y (a (k+1)).y (dy k) := by
    rw [(frame_correct x y k (hne k (by omega))).2,
      (frame_correct x y (k+1) (hne (k+1) (by omega))).2]
    exact hy k hl
  have hb := actual_disjoint_one_switch ops init s r start len a dx dy hX hY hn hu hk
  have hcounts (k : Nat) (hl : k≤len) :
      count x 0 k≤events a k ∧ count y 0 k≤events a k := by
    induction k with
    | zero => simp [count,events]
    | succ k ih =>
      have hprev := ih (by omega)
      have h0 := frame_correct x y k (hne k (by omega))
      have h1 := frame_correct x y (k+1) (hne (k+1) (by omega))
      have hm : moved (a k) (a (k+1))↔x k≠x (k+1) ∨ y k≠y (k+1) := by
        unfold moved a
        rw [h0.1,h0.2,h1.1,h1.2]
      rw [count,count,events]
      simp only [Nat.zero_add]
      by_cases hxx : x k=x (k+1) <;> by_cases hyy : y k=y (k+1)
      · have hnm : ¬moved (a k) (a (k+1)) := fun h=>(hm.mp h).elim (fun h=>h hxx) (fun h=>h hyy)
        simp [hnm,hxx,hyy,hprev]
      · have hm' : moved (a k) (a (k+1)) := hm.mpr (Or.inr hyy)
        simp [hm',hxx,hyy]
        omega
      · have hm' : moved (a k) (a (k+1)) := hm.mpr (Or.inl hxx)
        simp [hm',hxx,hyy]
        omega
      · have hm' : moved (a k) (a (k+1)) := hm.mpr (Or.inl hxx)
        simp [hm',hxx,hyy]
        omega
  exact ⟨Nat.le_trans (hcounts len (Nat.le_refl _)).1 hb,
    Nat.le_trans (hcounts len (Nat.le_refl _)).2 hb⟩

theorem count_shift (x : Nat→Fin 3) (a len : Nat) :
    count (fun k=>x (a+k)) 0 len = count x a len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp [count,ih,Nat.add_assoc]

theorem subroute_disjoint_counts (ops : Nat→Op) (init : State) (s r : Bool)
    (start len : Nat) (x y : Nat→Fin 3) (dx dy : Nat→Int)
    (hx : ∀ k,k<len→Ordinary ops init (start+k) s (x k) (x (k+1)) (dx k))
    (hy : ∀ k,k<len→Ordinary ops init (start+k) r (y k) (y (k+1)) (dy k))
    (hn : ∀ k,k≤len→Norm (numerical ops init (start+k)))
    (hu : ∀ k<len,∀ c w,ops (start+k)=.upper c w→0<w)
    (hk : ∀ k<len,∀ c w,ops (start+k)=.keep c w→0≤w)
    (a b : Nat) (hab : a≤b) (hbl : b≤len)
    (hne : ∀ k,a≤k→k≤b→x k≠y k) :
    count x a (b-a)≤1 ∧ count y a (b-a)≤1 := by
  have h1 := disjoint_counts ops init s r (start+a) (b-a)
    (fun k=>x (a+k)) (fun k=>y (a+k)) (fun k=>dx (a+k)) (fun k=>dy (a+k))
    (fun k hl=>by simpa [Nat.add_assoc] using hx (a+k) (by omega))
    (fun k hl=>by simpa [Nat.add_assoc] using hy (a+k) (by omega))
    (fun k hl=>by simpa [Nat.add_assoc] using hn (a+k) (by omega))
    (fun k hl=>by simpa [Nat.add_assoc] using hu (a+k) (by omega))
    (fun k hl=>by simpa [Nat.add_assoc] using hk (a+k) (by omega))
    (fun k hl=>hne (a+k) (by omega) (by omega))
  rw [count_shift,count_shift] at h1
  exact h1

theorem actual_phase (ops : Nat→Op) (init : State) (s r : Bool)
    (start len : Nat) (x y : Nat→Fin 3) (dx dy : Nat→Int)
    (hx : ∀ k,k<len→Ordinary ops init (start+k) s (x k) (x (k+1)) (dx k))
    (hy : ∀ k,k<len→Ordinary ops init (start+k) r (y k) (y (k+1)) (dy k))
    (hn : ∀ k,k≤len→Norm (numerical ops init (start+k)))
    (hu : ∀ k<len,∀ c w,ops (start+k)=.upper c w→0<w)
    (hk : ∀ k<len,∀ c w,ops (start+k)=.keep c w→0≤w) :
    (count x 0 len≤1 ∧ count y 0 len≤1) ∨
    ∃ lo hi,lo≤hi ∧ hi≤len ∧
      (∀ k≤len,x k=y k↔lo≤k ∧ k≤hi) ∧
      count x 0 lo≤2 ∧ count y 0 lo≤2 ∧
      count x hi (len-hi)≤2 ∧ count y hi (len-hi)≤2 ∧
      count x lo (hi-lo)=count y lo (hi-lo) ∧
      count x 0 len=count x 0 lo+count x lo (hi-lo)+count x hi (len-hi) ∧
      count y 0 len=count y 0 lo+count y lo (hi-lo)+count y hi (len-hi) := by
  by_cases hm : ∃ k,k≤len ∧ x k=y k
  · right
    obtain ⟨lo,⟨hl,hle⟩,hmin⟩ := exists_least (fun k=>k≤len ∧ x k=y k) hm
    obtain ⟨hi,⟨hh,hhe⟩,hmax⟩ := exists_greatest (fun k=>k≤len ∧ x k=y k) len (fun k h=>h.1) hm
    have hlohi := hmin hi ⟨hh,hhe⟩
    have hmeeting (k : Nat) (hk' : k≤len) : x k=y k↔lo≤k ∧ k≤hi := by
      constructor
      · intro h
        exact ⟨hmin k ⟨hk',h⟩,hmax k ⟨hk',h⟩⟩
      · intro h
        have hroute := actual_common_route ops init s r (start+lo) (hi-lo)
          (fun j=>x (lo+j)) (fun j=>y (lo+j)) (fun j=>dx (lo+j)) (fun j=>dy (lo+j))
          (by simpa using hle) (by rw [show lo+(hi-lo)=hi by omega]; exact hhe)
          (fun j hj=>by simpa [Nat.add_assoc,Ordinary,selectedOrigin] using hx (lo+j) (by omega))
          (fun j hj=>by simpa [Nat.add_assoc,Ordinary,selectedOrigin] using hy (lo+j) (by omega))
        have h' := hroute (k-lo) (by omega)
        rwa [show lo+(k-lo)=k by omega] at h'
    have hpre : count x 0 lo≤2 ∧ count y 0 lo≤2 := by
      by_cases hz : lo=0
      · rw [hz]; simp [count]
      · have hdis := subroute_disjoint_counts ops init s r start len x y dx dy hx hy hn hu hk
          0 (lo-1) (Nat.zero_le _) (by omega)
          (fun k _ hk=>by intro h; have hh:=hmin k ⟨by omega,h⟩; omega)
        have hsplitX := count_split x 0 (lo-1) 1
        have hsplitY := count_split y 0 (lo-1) 1
        rw [show lo-1+1=lo by omega,Nat.zero_add] at hsplitX hsplitY
        simp only [Nat.sub_zero] at hdis
        have h1 := count_one x (lo-1)
        have h2 := count_one y (lo-1)
        omega
    have hpost : count x hi (len-hi)≤2 ∧ count y hi (len-hi)≤2 := by
      by_cases hz : hi=len
      · rw [hz, Nat.sub_self]; simp [count]
      · have hdis := subroute_disjoint_counts ops init s r start len x y dx dy hx hy hn hu hk
          (hi+1) len (by omega) (Nat.le_refl _)
          (fun k hk hk' => by intro h; have hh:=hmax k ⟨hk',h⟩; omega)
        have hsX := count_split x hi 1 (len-(hi+1))
        have hsY := count_split y hi 1 (len-(hi+1))
        rw [show 1+(len-(hi+1))=len-hi by omega] at hsX hsY
        have h1 := count_one x hi
        have h2 := count_one y hi
        omega
    have hcommon := count_same x y lo (hi-lo) (fun k hk=> (hmeeting (lo+k) (by omega)).mpr ⟨by omega,by omega⟩)
    have hsum (z : Nat→Fin 3) : count z 0 len=count z 0 lo+count z lo (hi-lo)+count z hi (len-hi) := by
      have h1 := count_split z 0 hi (len-hi)
      have h2 := count_split z 0 lo (hi-lo)
      rw [show hi+(len-hi)=len by omega,Nat.zero_add] at h1
      rw [show lo+(hi-lo)=hi by omega,Nat.zero_add] at h2
      omega
    exact ⟨lo,hi,hlohi,hh,hmeeting,hpre.1,hpre.2,hpost.1,hpost.2,hcommon,hsum x,hsum y⟩
  · left
    exact disjoint_counts ops init s r start len x y dx dy hx hy hn hu hk (fun k hk h=>hm ⟨k,hk,h⟩)

theorem phase_long_has_joint (ops : Nat→Op) (init : State) (s r : Bool)
    (start len : Nat) (x y : Nat→Fin 3) (dx dy : Nat→Int)
    (hx : ∀ k,k<len→Ordinary ops init (start+k) s (x k) (x (k+1)) (dx k))
    (hy : ∀ k,k<len→Ordinary ops init (start+k) r (y k) (y (k+1)) (dy k))
    (hn : ∀ k,k≤len→Norm (numerical ops init (start+k)))
    (hu : ∀ k<len,∀ c w,ops (start+k)=.upper c w→0<w)
    (hk : ∀ k<len,∀ c w,ops (start+k)=.keep c w→0≤w)
    (hlong : 5<count x 0 len) :
    ∃ lo hi,lo≤hi ∧ hi≤len ∧ (∀ k≤len,x k=y k↔lo≤k ∧ k≤hi) ∧
      2≤count x lo (hi-lo) ∧ 2≤count y lo (hi-lo) ∧
      count x hi (len-hi)≤2 ∧ count y hi (len-hi)≤2 := by
  rcases actual_phase ops init s r start len x y dx dy hx hy hn hu hk with h|h
  · omega
  · obtain ⟨lo,hi,hlo,hhi,hm,hpX,hpY,hsX,hsY,hc,hSumX,hSumY⟩ := h
    exact ⟨lo,hi,hlo,hhi,hm,by omega,by omega,hsX,hsY⟩

#print axioms actual_phase
#print axioms phase_long_has_joint
#print axioms count_split
#print axioms count_same
#print axioms disjoint_counts
#print axioms subroute_disjoint_counts
end Q2Phase
