import Std
namespace GilbertQ2TraceGlobal
set_option autoImplicit false
set_option maxHeartbeats 2000000

/- One common-route argument for arbitrary finite time intervals,
ordinary arc costs and integer priorities. The assumptions are
exactly the Bellman inequalities and smallest tight predecessor rule,
not an enumeration of traces. -/
def gap (f g : Nat→Nat→Int) (route : Nat→Nat) (k : Nat) : Int :=
  g k (route k)-f k (route k)

theorem monotone_le_segment (a : Nat→Int) (n : Nat)
    (h : ∀ k, k<n → a k≤a (k+1)) :
    ∀ i j, i≤j → j≤n → a i≤a j := by
  intro i j hij hj
  induction j with
  | zero =>
    have h0 : i=0 := by omega
    rw [h0]
    exact Int.le_refl _
  | succ j ih =>
    by_cases heq : i=j+1
    · rw [heq]
      exact Int.le_refl _
    · have hle : i≤j := by omega
      have hjn : j≤n := by omega
      have hstep := h j (by omega)
      have hp := ih hle hjn
      omega

theorem monotone_ge_segment (a : Nat→Int) (n : Nat)
    (h : ∀ k, k<n → a (k+1)≤a k) :
    ∀ i j, i≤j → j≤n → a j≤a i := by
  have h' : ∀ k, k<n → (-a k)≤(-a (k+1)) := by
    intro k hk
    have hh := h k hk
    omega
  intro i j hij hj
  have hh := monotone_le_segment (fun k => -a k) n h' i j hij hj
  omega

theorem common_route
    (n : Nat) (x y : Nat→Nat) (f g : Nat→Nat→Int)
    (arc : Nat→Nat→Nat→Prop) (cost : Nat→Nat→Nat→Int)
    (start : x 0=y 0) (finish : x n=y n)
    (ex : ∀ k, k<n → arc k (x k) (x (k+1)))
    (ey : ∀ k, k<n → arc k (y k) (y (k+1)))
    (bf : ∀ k i j, k<n → arc k i j →
      f (k+1) j≤f k i+cost k i j)
    (bg : ∀ k i j, k<n → arc k i j →
      g (k+1) j≤g k i+cost k i j)
    (tx : ∀ k, k<n →
      f (k+1) (x (k+1))=f k (x k)+cost k (x k) (x (k+1)))
    (ty : ∀ k, k<n →
      g (k+1) (y (k+1))=g k (y k)+cost k (y k) (y (k+1)))
    (smallx : ∀ k i, k<n → arc k i (x (k+1)) →
      f (k+1) (x (k+1))=f k i+cost k i (x (k+1)) → x k≤i)
    (smally : ∀ k i, k<n → arc k i (y (k+1)) →
      g (k+1) (y (k+1))=g k i+cost k i (y (k+1)) → y k≤i) :
    ∀ k, k≤n → x k=y k := by
  have down : ∀ k, k<n → gap f g x (k+1)≤gap f g x k := by
    intro k hk
    have h1 := bg k (x k) (x (k+1)) hk (ex k hk)
    have h2 := tx k hk
    unfold gap
    omega
  have up : ∀ k, k<n → gap f g y k≤gap f g y (k+1) := by
    intro k hk
    have h1 := bf k (y k) (y (k+1)) hk (ey k hk)
    have h2 := ty k hk
    unfold gap
    omega
  have hs : gap f g x 0=gap f g y 0 := by simp [gap,start]
  have hf : gap f g x n=gap f g y n := by simp [gap,finish]
  have hendx := monotone_ge_segment (gap f g x) n down 0 n (Nat.zero_le n) (Nat.le_refl n)
  have hendy := monotone_le_segment (gap f g y) n up 0 n (Nat.zero_le n) (Nat.le_refl n)
  have hxe : gap f g x 0=gap f g x n := by omega
  have hye : gap f g y 0=gap f g y n := by omega
  have constx (k : Nat) (hk : k≤n) : gap f g x k=gap f g x 0 := by
    have a := monotone_ge_segment (gap f g x) n down 0 k (Nat.zero_le k) hk
    have b := monotone_ge_segment (gap f g x) n down k n hk (Nat.le_refl n)
    omega
  have consty (k : Nat) (hk : k≤n) : gap f g y k=gap f g y 0 := by
    have a := monotone_le_segment (gap f g y) n up 0 k (Nat.zero_le k) hk
    have b := monotone_le_segment (gap f g y) n up k n hk (Nat.le_refl n)
    omega
  have gx (k : Nat) (hk : k<n) :
      g (k+1) (x (k+1))=g k (x k)+cost k (x k) (x (k+1)) := by
    have a := constx k (by omega)
    have b := constx (k+1) (by omega)
    have c := tx k hk
    unfold gap at a b
    omega
  have fy (k : Nat) (hk : k<n) :
      f (k+1) (y (k+1))=f k (y k)+cost k (y k) (y (k+1)) := by
    have a := consty k (by omega)
    have b := consty (k+1) (by omega)
    have c := ty k hk
    unfold gap at a b
    omega
  have step (k : Nat) (hk : k<n) (he : x (k+1)=y (k+1)) : x k=y k := by
    have h1 := ey k hk
    have h2 := fy k hk
    rw [←he] at h1 h2
    have h3 := smallx k (y k) hk h1 h2
    have h4 := ex k hk
    have h5 := gx k hk
    rw [he] at h4 h5
    have h6 := smally k (x k) hk h4 h5
    omega
  have back (j : Nat) (hj : j≤n) : x (n-j)=y (n-j) := by
    induction j with
    | zero => simpa using finish
    | succ j ih =>
      apply step (n-(j+1)) (by omega)
      have hn : n-(j+1)+1=n-j := by omega
      rw [hn]
      exact ih (by omega)
  intro k hk
  have hh := back (n-k) (by omega)
  have hnk : n-(n-k)=k := by omega
  simpa only [hnk] using hh

/- A split into three mark-free phases: each has at most two
pre-common and two post-common switches, plus its shared switches.
The only way to have more than 15 switches is a phase with two or
more common switches. The last such phase leaves at most 12. -/
theorem phase_detection
    (p0 c0 q0 p1 c1 q1 p2 c2 q2 : Nat)
    (hp0 : p0≤2) (hq0 : q0≤2) (hp1 : p1≤2) (hq1 : q1≤2)
    (hp2 : p2≤2) (hq2 : q2≤2)
    (h : 15<p0+c0+q0+p1+c1+q1+p2+c2+q2) :
    2≤c0 ∨ 2≤c1 ∨ 2≤c2 := by omega

theorem last_common_tail_bound
    (p0 c0 q0 p1 c1 q1 p2 c2 q2 : Nat)
    (_hp0 : p0≤2) (hq0 : q0≤2) (hp1 : p1≤2) (hq1 : q1≤2)
    (hp2 : p2≤2) (hq2 : q2≤2)
    (h : 2≤c0 ∨ 2≤c1 ∨ 2≤c2) :
    (2≤c2 ∧ q2≤12) ∨
    (2≤c1 ∧ c2≤1 ∧ q1+p2+c2+q2≤12) ∨
    (2≤c0 ∧ c1≤1 ∧ c2≤1 ∧ q0+p1+c1+q1+p2+c2+q2≤12) := by
  omega

theorem short_trace_word_bound (birth switches mark stays : Nat)
    (hb : birth≤1) (hs : switches≤20) (hm : mark≤1)
    (hstay : stays≤switches+mark+1) :
    birth+switches+mark+stays≤44 := by omega

theorem tail_trace_word_bound (switches marks stays : Nat)
    (hs : switches≤12) (hm : marks≤2)
    (hstay : stays≤switches+marks+1) :
    switches+marks+stays≤29 := by omega

#print axioms common_route
#print axioms phase_detection
#print axioms last_common_tail_bound
#print axioms short_trace_word_bound
#print axioms tail_trace_word_bound
end GilbertQ2TraceGlobal
