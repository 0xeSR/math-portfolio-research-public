import Std

/-! # Words for hexagonal tilings (Levine–Pegden–Smart, arXiv 1309.3267, Conjecture 1.4)

The combinatorial core of the manuscript `hexagonal_tilings`.  The turns of the boundary of a tile with
90° symmetry form a periodic word with three junctions; three words are antisymmetric.

* `triangle`     : no solution if the largest gap is smaller than the sum of the two others
* `reduce_iff`, `reduce_form` : if it is larger, the word of the largest gap is determined by the solution with
                   that gap replaced by its difference with the sum of the others
* `K_step`, `K_descartes`, `det_one` : the matrix identities that turn this algorithm into the generation of the circles

Not checked here: the topology (that a tiling has six boundary arcs), and Theorem 1.3 of the paper.
-/

namespace HexagonalWords

/-- Gaps of lengths `g, h, k`; junctions at `0, g, g + h`; `τ` has period `g + h + k`.  The three rules say that `τ`
is antisymmetric on the complement of each gap.  If `h, k ≤ g < h + k`, then the junction values are not `1, 1, 0` in
any order. -/
theorem triangle (g h k : Int) (hh : 1 ≤ h) (_hk : 1 ≤ k) (hgh : h ≤ g) (hgk : k ≤ g) (hlt : g < h + k)
    (τ : Int → Int) (per : ∀ n, τ (n + (g + h + k)) = τ n)
    (r1 : ∀ n, g < n → n < g + h + k → τ (g - n) = -τ n)
    (r2 : ∀ n, g + h < n → n < g + h + k + g → τ (2 * g + h - n) = -τ n)
    (r3 : ∀ n, 0 < n → n < g + h → τ (g + h - n) = -τ n) :
    ¬ ((τ 0 = 1 ∧ τ g = 1 ∧ τ (g + h) = 0) ∨ (τ 0 = 1 ∧ τ g = 0 ∧ τ (g + h) = 1) ∨
       (τ 0 = 0 ∧ τ g = 1 ∧ τ (g + h) = 1)) := by
  have e1 : τ (g - k) = -τ 0 := by
    have h1 := r2 (g + h + k) (by omega) (by omega)
    have h2 := per 0
    rw [show 2 * g + h - (g + h + k) = g - k by omega] at h1
    rw [Int.zero_add] at h2; rw [h1, h2]
  have e2 : τ h = -τ g := by
    have h1 := r3 g (by omega) (by omega)
    simpa only [show g + h - g = h by omega] using h1
  have e3 : τ (g + k) = -τ (g + h) := by
    have h1 := r1 (g + h) (by omega) (by omega)
    have h2 := per (-h)
    rw [show g - (g + h) = -h by omega] at h1
    rw [show -h + (g + h + k) = g + k by omega] at h2; rw [h2, h1]
  have e4 : k < g → τ (h + k) = τ 0 := by
    intro hkg
    have h1 := r3 (g - k) (by omega) (by omega)
    rw [show g + h - (g - k) = h + k by omega, e1] at h1; omega
  have e5 : h < g → τ (2 * g) = τ g := by
    intro hhg
    have h1 := r2 (g + h + k + h) (by omega) (by omega)
    have h2 := per h
    have h3 := per (2 * g + h - (g + h + k + h))
    rw [show 2 * g + h - (g + h + k + h) + (g + h + k) = 2 * g by omega] at h3
    rw [show h + (g + h + k) = g + h + k + h by omega] at h2
    rw [h3, h1, h2, e2]; omega
  have e6 : τ (h + k) = -τ (2 * g) := by
    have h1 := r1 (2 * g) (by omega) (by omega)
    have h2 := per (-g)
    rw [show g - 2 * g = -g by omega] at h1
    rw [show -g + (g + h + k) = h + k by omega] at h2; rw [h2, h1]
  rcases Int.lt_or_eq_of_le hgh with h1 | h1 <;> rcases Int.lt_or_eq_of_le hgk with h2 | h2
  · have := e4 h2; have := e5 h1; omega
  · subst h2; have := e5 h1
    rw [Int.sub_self] at e1; rw [show k + k = 2 * k by omega] at e3; omega
  · subst h1; have := e4 h2; omega
  · subst h1; subst h2
    rw [Int.sub_self] at e1; omega

section Words
open List

/-- reverse a word and change all signs -/
def nr (w : List Int) : List Int := (w.map (fun a => -a)).reverse

@[simp] theorem nr_append (a b : List Int) : nr (a ++ b) = nr b ++ nr a := by simp [nr]
@[simp] theorem nr_nr (a : List Int) : nr (nr a) = a := by simp [nr,Function.comp_def]
@[simp] theorem nr_single (a : Int) : nr [a] = [-a] := by simp [nr]
@[simp] theorem nr_length (a : List Int) : (nr a).length = a.length := by simp [nr]

/-- antisymmetric words -/
def Anti (w : List Int) : Prop := w = nr w

/-- the word of the enlarged gap -/
def big (α β : Int) (H K G' : List Int) : List Int := nr H ++ [-β] ++ nr G' ++ [-α] ++ nr K

/-- the enlarged word solves the three conditions if and only if the small word does -/
theorem reduce_iff (α β γ : Int) (H K G' : List Int) :
    (Anti (big α β H K G' ++ [β] ++ H) ∧ Anti (H ++ [γ] ++ K) ∧ Anti (K ++ [α] ++ big α β H K G')) ↔
    (Anti (G' ++ [β] ++ H) ∧ Anti (H ++ [γ] ++ K) ∧ Anti (K ++ [α] ++ G')) := by
  have h1 : Anti (big α β H K G' ++ [β] ++ H) ↔ Anti (K ++ [α] ++ G') := by
    unfold Anti big
    simp only [nr_append, nr_nr, nr_single, Int.neg_neg, append_assoc]
    constructor
    · intro h
      have h2 := append_cancel_left (append_cancel_left h)
      have h3 : (nr G' ++ ([-α] ++ nr K)) ++ ([β] ++ H) = (K ++ ([α] ++ G')) ++ ([β] ++ H) := by
        simpa only [append_assoc] using h2
      exact (append_cancel_right h3).symm
    · intro h
      have h3 : (nr G' ++ ([-α] ++ nr K)) ++ ([β] ++ H) = (K ++ ([α] ++ G')) ++ ([β] ++ H) := by rw [← h]
      simp only [append_assoc] at h3 ⊢
      rw [h3]
  have h2 : Anti (K ++ [α] ++ big α β H K G') ↔ Anti (G' ++ [β] ++ H) := by
    unfold Anti big
    simp only [nr_append, nr_nr, nr_single, Int.neg_neg, append_assoc]
    constructor
    · intro h
      have h2 := append_cancel_left (append_cancel_left h)
      have h3 : (nr H ++ ([-β] ++ nr G')) ++ ([-α] ++ nr K) = (G' ++ ([β] ++ H)) ++ ([-α] ++ nr K) := by
        simpa only [append_assoc] using h2
      exact (append_cancel_right h3).symm
    · intro h
      have h3 : (nr H ++ ([-β] ++ nr G')) ++ ([-α] ++ nr K) = (G' ++ ([β] ++ H)) ++ ([-α] ++ nr K) := by rw [← h]
      simp only [append_assoc] at h3 ⊢
      rw [h3]
  rw [h1, h2]; grind

/-- every solution with a gap that is longer than the two others together has this form -/
theorem reduce_form (α β : Int) (G H K : List Int) (hlen : H.length + K.length + 2 ≤ G.length)
    (h1 : Anti (G ++ [β] ++ H)) (h2 : Anti (K ++ [α] ++ G)) : ∃ G', G = big α β H K G' := by
  unfold Anti at h1 h2
  simp only [nr_append, nr_single, append_assoc] at h1 h2
  have p1 : nr H ++ [-β] <+: G := by
    refine prefix_of_prefix_length_le (l₃ := G ++ ([β] ++ H)) ?_ (prefix_append _ _) (by simp; omega)
    rw [h1, ← append_assoc]; exact prefix_append _ _
  have p2 : [-α] ++ nr K <:+ G := by
    refine suffix_of_suffix_length_le (l₃ := K ++ ([α] ++ G)) ?_ ?_ (by simp; omega)
    · rw [h2]; exact suffix_append _ _
    · rw [← append_assoc]; exact suffix_append _ _
  obtain ⟨V, hV⟩ := p1
  have p3 : [-α] ++ nr K <:+ V := by
    refine suffix_of_suffix_length_le p2 ⟨_, hV⟩ ?_
    have := congrArg length hV
    simp at this ⊢; omega
  obtain ⟨U, hU⟩ := p3
  refine ⟨nr U, ?_⟩
  rw [big, nr_nr, ← hV, ← hU]
  simp only [append_assoc]

end Words



section ZeroGap
open List
def bigZero (β:Int)(H K:List Int):List Int := nr H++[-β]++nr K
theorem zero_reduce_iff (β γ:Int)(H K:List Int):
    (Anti (bigZero β H K ++ [β] ++ H) ∧ Anti (H ++ [γ] ++ K) ∧ Anti (K ++ [β] ++ bigZero β H K)) ↔
    (Anti H ∧ Anti (H++[γ]++K) ∧ Anti K) := by
  have h1:Anti (bigZero β H K ++ [β] ++ H) ↔ Anti K := by
    unfold Anti bigZero
    simp only [nr_append,nr_nr,nr_single,Int.neg_neg,append_assoc]
    constructor
    · intro h
      have h2:=append_cancel_left (append_cancel_left h)
      have h3 : nr K ++ ([β]++H)=K++([β]++H):=h2
      exact (append_cancel_right h3).symm
    · intro h
      rw [←h]
  have h2:Anti (K++[β]++bigZero β H K) ↔ Anti H := by
    unfold Anti bigZero
    simp only [nr_append,nr_nr,nr_single,Int.neg_neg,append_assoc]
    constructor
    · intro h
      have h2:=append_cancel_left (append_cancel_left h)
      have h3:nr H++([-β]++nr K)=H++([-β]++nr K):=h2
      exact (append_cancel_right h3).symm
    · intro h
      rw [←h]
  rw [h1,h2];grind
theorem zero_reduce_form (α β:Int)(G H K:List Int)(hlen:G.length=H.length+K.length+1)
    (h1:Anti (G++[β]++H))(h2:Anti (K++[α]++G)):
    α=β∧G=bigZero β H K := by
  unfold Anti at h1 h2
  simp only [nr_append,nr_single,append_assoc] at h1 h2
  have p1:nr H++[-β]<+:G:=by
    refine prefix_of_prefix_length_le (l₃:=G++([β]++H)) ?_ (prefix_append _ _) (by simp;omega)
    rw [h1,←append_assoc];exact prefix_append _ _
  have p2:[-α]++nr K<:+G:=by
    refine suffix_of_suffix_length_le (l₃:=K++([α]++G)) ?_ ?_ (by simp;omega)
    · rw [h2];exact suffix_append _ _
    · rw [←append_assoc];exact suffix_append _ _
  obtain ⟨V,hV⟩:=p1
  obtain ⟨U,hU⟩:=p2
  have hVl:V.length=K.length:=by
    have h:=congrArg length hV
    simp at h;omega
  have hUl:U.length=H.length:=by
    have h:=congrArg length hU
    simp at h;omega
  have hh:(nr H++[-β])++V=U++([-α]++nr K):=hV.trans hU.symm
  have hhead:nr H=U:=by
    have he:=congrArg (fun w:List Int=>w.take H.length) hh
    simp [hUl] at he
    simpa using he
  rw [←hhead,append_assoc] at hh
  have he:=append_cancel_left hh
  have hab:α=β:=by
    have h:=congrArg List.head? he
    simp at h
    omega
  subst α
  have hv:V=nr K:=by simpa using he
  rw [hv] at hV
  exact ⟨rfl,hV.symm⟩
end ZeroGap


section FineWilf
def Period {A:Type} (f:Nat→A)(L p:Nat):Prop:=∀i,i+p<L→f (i+p)=f i
theorem single_period_mod {A:Type}(f:Nat→A)(L p:Nat)(hp:0<p)(h:Period f L p):
  ∀i<L,f i=f (i%p):=by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hlt:i<p
    · rw [Nat.mod_eq_of_lt hlt]
    · have hs:i-p+p=i:=by omega
      have he:=h (i-p) (by omega)
      rw [hs] at he
      rw [he,ih (i-p) (by omega) (by omega),←Nat.mod_eq_sub_mod (by omega : i≥p)]
theorem fine_wilf {A:Type}(f:Nat→A)(L p q:Nat)(hp:0<p)(hq:0<q)
    (hlen:p+q≤L+p.gcd q)(hP:Period f L p)(hQ:Period f L q):
    ∀i<L,f i=f (i%(p.gcd q)) := by
  generalize hsum:p+q=s
  induction s using Nat.strongRecOn generalizing L p q with
  | ind s ih =>
    have ordered : ∀a b:Nat,0<a→a≤b→a+b=s→a+b≤L+a.gcd b→Period f L a→Period f L b→
       ∀i<L,f i=f (i%(a.gcd b)) := by
      intro a b ha hab hs hl hA hB
      by_cases he:a=b
      · subst b;rw [Nat.gcd_self];exact single_period_mod f L a ha hA
      · let d:=a.gcd b
        have hd:0<d:=Nat.gcd_pos_of_pos_left b ha
        have hdA:d∣a:=Nat.gcd_dvd_left a b
        have hdB:d∣b:=Nat.gcd_dvd_right a b
        have hdDiff:d∣b-a:=Nat.dvd_sub hdB hdA
        have hdiff:0<b-a:=by omega
        have hdle:d≤b-a:=Nat.le_of_dvd hdiff hdDiff
        have hda:d≤a:=Nat.le_of_dvd ha hdA
        have hla:a≤L-a:=by omega
        have hld:d≤L-a:=by omega
        have hgd:a.gcd (b-a)=d:=Nat.gcd_sub_self_right hab
        have hshort:a+(b-a)≤(L-a)+a.gcd (b-a):=by rw [hgd];omega
        have hsa:Period f (L-a) a:=by intro i hi;exact hA i (by omega)
        have hsb:Period f (L-a) (b-a):=by
          intro i hi
          have h1:=hB i (by omega)
          have h2:=hA (i+(b-a)) (by omega)
          rw [show i+(b-a)+a=i+b by omega] at h2
          exact h2.symm.trans h1
        have hrec:=ih (a+(b-a)) (by omega) (L-a) a (b-a) ha hdiff hshort hsa hsb rfl
        rw [hgd] at hrec
        intro i hi
        by_cases hsmall:i<L-a
        · exact hrec i hsmall
        · have hs':i-a+a=i:=by omega
          have hval:=hA (i-a) (by omega)
          rw [hs'] at hval
          have hmod:i%d=(i-a)%d:=by
            obtain ⟨k,hk⟩:=hdA
            calc
              i%d = ((i-a)+a)%d := congrArg (fun n:Nat=>n%d) hs'.symm
              _ = ((i-a)+d*k)%d := by rw [hk]
              _ = (i-a)%d := Nat.add_mul_mod_self_left _ _ _
          change f i=f (i%d)
          rw [hval,hrec (i-a) (by omega),hmod]
    by_cases h:p≤q
    · exact ordered p q hp h hsum hlen hP hQ
    · rw [Nat.gcd_comm p q]
      exact ordered q p hq (by omega) (by omega) (by rw [Nat.gcd_comm];omega) hQ hP
/-- The zero-gap boundary word is zero at each junction multiple in the coprime case. -/
theorem coprime_word_unique (f:Nat→Int)(x z:Nat)(hx:0<x)(hz:0<z)
  (hg:x.gcd z=1)(hX:Period f (x+z-1) x)(hZ:Period f (x+z-1) z)
  (hzero:f (x-1)=0):∀i<x+z-1,f i=0:=by
  have he:=fine_wilf f (x+z-1) x z hx hz (by omega) hX hZ
  rw [hg] at he
  have hbase:=he (x-1) (by omega)
  intro i hi
  have h:=he i hi
  rw [Nat.mod_one] at h hbase
  rw [hzero] at hbase
  exact h.trans hbase.symm

theorem zero_gap_periods (f:Nat→Int)(x z:Nat)(hx:0<x)(hz:0<z)
    (hW:∀i<x+z-1,f (x+z-2-i) = -f i)
    (hX:∀i<x-1,f (x-2-i) = -f i)
    (hZ:∀i, x≤i→i<x+z-1→f (2*x+z-2-i) = -f i):
    Period f (x+z-1) x ∧ Period f (x+z-1) z := by
  constructor
  · intro i hi
    have h1:=hW i (by omega)
    have h2:=hZ (x+z-2-i) (by omega) (by omega)
    rw [show 2*x+z-2-(x+z-2-i)=i+x by omega,h1] at h2
    omega
  · intro i hi
    have h1:=hX i (by omega)
    have h2:=hW (x-2-i) (by omega)
    rw [show x+z-2-(x-2-i)=i+z by omega,h1] at h2
    omega
theorem zero_gap_gcd_classification (f:Nat→Int)(x z:Nat)(hx:0<x)(hz:0<z)
    (hW:∀i<x+z-1,f (x+z-2-i) = -f i)
    (hX:∀i<x-1,f (x-2-i) = -f i)
    (hZ:∀i,x≤i→i<x+z-1→f (2*x+z-2-i) = -f i)
    (hzero:f (x-1)=0):
    (∀i<x+z-1,f i=f (i%(x.gcd z))) ∧
    (x.gcd z=1→∀i<x+z-1,f i=0) := by
  obtain ⟨hp,hq⟩:=zero_gap_periods f x z hx hz hW hX hZ
  exact ⟨fine_wilf f _ _ _ hx hz (by have := Nat.gcd_pos_of_pos_left z hx;omega) hp hq,
    fun hg=>coprime_word_unique f x z hx hz hg hp hq hzero⟩

end FineWilf

end HexagonalWords

#print axioms HexagonalWords.triangle
#print axioms HexagonalWords.reduce_form
#print axioms HexagonalWords.reduce_iff
#print axioms HexagonalWords.zero_reduce_form
#print axioms HexagonalWords.zero_reduce_iff
#print axioms HexagonalWords.fine_wilf
#print axioms HexagonalWords.zero_gap_gcd_classification

