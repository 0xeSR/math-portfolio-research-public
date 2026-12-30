import Std
namespace GilbertQ2Repair
set_option autoImplicit false
set_option maxHeartbeats 2000000
/- Finite one-point extension, including the explicit constructive witness.
Each triangle side is an integer, and each arm has a finite interval. -/
def Tri (a b c : Int) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ b+c ∧ b ≤ a+c ∧ c ≤ a+b
def Arm (l h d : Int) : Prop := l ≤ d ∧ d ≤ h
def PairOK (li hi lj hj dij : Int) : Prop :=
  li - hj ≤ dij ∧ lj - hi ≤ dij ∧ dij ≤ hi + hj

theorem extension_necessity (l0 h0 l1 h1 l2 h2 a b c x y z : Int)
    (hx : Arm l0 h0 x) (hy : Arm l1 h1 y) (hz : Arm l2 h2 z)
    (hxy : Tri x y a) (hxz : Tri x z b) (hyz : Tri y z c) :
    PairOK l0 h0 l1 h1 a ∧ PairOK l0 h0 l2 h2 b ∧ PairOK l1 h1 l2 h2 c := by
  unfold Arm at *
  unfold Tri at *
  unfold PairOK
  omega

theorem extension_sufficiency (l0 h0 l1 h1 l2 h2 a b c : Int)
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2)
    (hh0 : l0 ≤ h0) (hh1 : l1 ≤ h1) (hh2 : l2 ≤ h2)
    (ht : Tri a b c)
    (p01 : PairOK l0 h0 l1 h1 a) (p02 : PairOK l0 h0 l2 h2 b)
    (p12 : PairOK l1 h1 l2 h2 c) :
    ∃ x y z, Arm l0 h0 x ∧ Arm l1 h1 y ∧ Arm l2 h2 z ∧
      Tri x y a ∧ Tri x z b ∧ Tri y z c := by
  let x := min h0 (min (h1+a) (h2+b))
  let y := min h1 (min (h0+a) (h2+c))
  let z := min h2 (min (h0+b) (h1+c))
  refine ⟨x,y,z, ?_⟩
  unfold x y z Arm Tri
  unfold Tri at ht
  unfold PairOK at p01 p02 p12
  omega

theorem extension_iff (l0 h0 l1 h1 l2 h2 a b c : Int)
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2)
    (hh0 : l0 ≤ h0) (hh1 : l1 ≤ h1) (hh2 : l2 ≤ h2)
    (ht : Tri a b c) :
    (∃ x y z, Arm l0 h0 x ∧ Arm l1 h1 y ∧ Arm l2 h2 z ∧
      Tri x y a ∧ Tri x z b ∧ Tri y z c) ↔
    PairOK l0 h0 l1 h1 a ∧ PairOK l0 h0 l2 h2 b ∧ PairOK l1 h1 l2 h2 c := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩
    exact extension_necessity l0 h0 l1 h1 l2 h2 a b c x y z hx hy hz hxy hxz hyz
  · rintro ⟨p01,p02,p12⟩
    exact extension_sufficiency l0 h0 l1 h1 l2 h2 a b c hl0 hl1 hl2 hh0 hh1 hh2 ht p01 p02 p12

/- Exact projection through a kept simple slide. a,b are old moving
arm upper bounds, ra,rb the lower bounds; c is stationary distance.
The explicit projected intervals are exactly the author's slide rule. -/
theorem kept_slide_iff (ra a rb b c u v w : Int)
    (hra : 0 ≤ ra) (hrb : 0 ≤ rb) (ha : ra ≤ a) (hb : rb ≤ b)
    (hw : 0 ≤ w) (hnew : Tri u v c) (hold : PairOK ra a rb b c) :
    (∃ x y z, Arm ra a x ∧ Arm rb b y ∧ Arm w w z ∧
      Tri x y c ∧ Tri x z u ∧ Tri y z v) ↔
    (max 0 (max (ra-w) (w-a)) ≤ u ∧ u ≤ a+w ∧
      max 0 (max (rb-w) (w-b)) ≤ v ∧ v ≤ b+w) := by
  have ht : Tri c u v := by unfold Tri at *; omega
  rw [extension_iff ra a rb b w w c u v hra hrb hw ha hb (Int.le_refl w) ht]
  unfold PairOK at *
  unfold Tri at hnew
  omega

/- A lower-only slide is modeled with a finite harmless cap H.  This is
an exact projection; when H exceeds all other relevant values, the
subtracted lower bounds and upper bounds involving H are inactive. -/
theorem lower_slide_projection (ra a rb b c u v w H : Int)
    (hra : 0 ≤ ra) (hrb : 0 ≤ rb) (ha : ra ≤ a) (hb : rb ≤ b)
    (hw : 0 ≤ w) (hH : w ≤ H) (hnew : Tri u v c) (hold : PairOK ra a rb b c)
    (big1 : ra ≤ H) (big2 : rb ≤ H) (big3 : u ≤ a+H) (big4 : v ≤ b+H) :
    (∃ x y z, Arm ra a x ∧ Arm rb b y ∧ Arm w H z ∧
      Tri x y c ∧ Tri x z u ∧ Tri y z v) ↔
      (max 0 (w-a) ≤ u ∧ max 0 (w-b) ≤ v) := by
  have ht : Tri c u v := by unfold Tri at *; omega
  rw [extension_iff ra a rb b w H c u v hra hrb hw ha hb hH ht]
  unfold PairOK at *
  unfold Tri at hnew
  omega

/- Quantitative local invariants for disjoint mixed traces. -/
def MixedInv (dx dy dz rx ry : Int) : Prop :=
  dx ≥ dz+ry ∧ dx+rx ≥ dy+ry

theorem mixed_persist (dx dy dz rx ry dx' dy' dz' rx' ry' x y z : Int)
    (h : MixedInv dx dy dz rx ry) (hz : z ≤ x+y)
    (a : dx'=dx+x) (b : ry'=ry-y) (c : dz'≤dz+z)
    (d : rx'≥rx-x) (e : dy'≤dy+y) : MixedInv dx' dy' dz' rx' ry' := by
  unfold MixedInv at *
  omega

theorem mixed_no_single (dx dy dz rx ry w : Int)
    (h : MixedInv dx dy dz rx ry) (hp : 0 < ry) (hw : 0 < w) :
    ¬ dx+w ≤ dz := by unfold MixedInv at h; omega

theorem mixed_no_exchange (dx dy dz rx ry w : Int)
    (h : MixedInv dx dy dz rx ry) (hw : 0 < w) :
    ¬ (dx+w≤dy ∧ ry-w≥rx) := by unfold MixedInv at h; omega

theorem demands_persist (rx ry rz rx' ry' rz' x y z : Int)
    (h : rz ≥ rx+ry) (hz : z ≤ x+y)
    (a : rx'=rx-x) (b : ry'=ry-y) (c : rz'≥rz-z) :
    rz'≥rx'+ry' := by omega

theorem demands_no_switch (rx ry rz w : Int)
    (h : rz ≥ rx+ry) (hp : 0 < rx) (hq : 0 < ry) (hw : 0 < w) :
    ¬ (rx-w≥rz ∨ ry-w≥rz) := by omega

/- The exceptional residual in the joint trace cannot propagate prior
to its expiry. This proves the critical strictly-positive margins of
the common-switch argument without enumerating states. -/
theorem joint_expiry (A B w La Lb Lc Da Db Dc : Int)
    (hAB : B≤A) (hBw : w<B) (_hw : 0<w)
    (hk : Lc<w) (hLb : 0≤Lb) (hmove : La≤Lb+Lc) (hLa : Da≤A+La)
    (hDb : Db=A+w+Lb) (hDc : Dc≤w+Lc) :
    Da < Db ∧ Dc < Db := by omega

theorem residual_no_propagation (A B w Lb Lc Da Db Dc : Int)
    (hAB : B≤A) (hBw : w<B) (hw : 0<w) (hLb : 0≤Lb) (hLc : 0≤Lc)
    (hDb : Db=A+w+Lb) (hDc : Dc≤w+Lc) (htri : Db≤Da+Dc) :
    w-Lc < Da ∧ w-Lc < Db := by omega

theorem cap_replay_cmp (r u w : Int) (hu : u≤w) :
    max r u - w ≤ max (r-w) 0 := by omega

/- Explicit word enumeration; no external finite-cardinality axiom. -/
def words (A : List Int) : Nat → List Int
  | 0 => [0]
  | n+1 => A.flatMap (fun a => (words A n).map (fun v => a+v))

theorem flatMap_const_len {α β : Type} (xs : List α) (f : α→List β) (k : Nat)
    (h : ∀ x, x∈xs → (f x).length=k) :
    (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]
    omega

theorem words_length (A : List Int) (n : Nat) : (words A n).length=A.length^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    unfold words
    rw [flatMap_const_len A _ (A.length^n) (fun x _ => by simp [ih])]
    rw [Nat.pow_succ, Nat.mul_comm]

theorem sum_mem_words (A xs : List Int) (n : Nat)
    (hlen : xs.length=n) (h : ∀ x, x∈xs → x∈A) :
    xs.sum∈words A n := by
  induction xs generalizing n with
  | nil => subst n; simp [words]
  | cons a t ih =>
    cases n with
    | zero => simp at hlen
    | succ n =>
      have ht : t.length=n := by simp at hlen; exact hlen
      have hm := ih n ht (fun x hx => h x (by simp [hx]))
      simp only [words,List.sum_cons,List.mem_flatMap,List.mem_map]
      exact ⟨a,h a (by simp),t.sum,hm,rfl⟩

theorem pad_sum_mem (A xs : List Int) (n : Nat)
    (h0 : 0∈A) (hlen : xs.length≤n) (h : ∀ x, x∈xs → x∈A) :
    xs.sum∈words A n := by
  let ys := xs ++ List.replicate (n-xs.length) (0:Int)
  have hl : ys.length=n := by simp [ys]; omega
  have hs : ys.sum=xs.sum := by simp [ys]
  rw [← hs]
  apply sum_mem_words A ys n hl
  intro x hx
  simp only [ys,List.mem_append] at hx
  rcases hx with hx|hx
  · exact h x hx
  · have hx0 : x=0 := by simpa using (List.eq_of_mem_replicate hx)
    simpa [hx0] using h0

/- Dominance pruning: same code means either both short values equal or
both long values differ by the same common shift. -/
def Profile := Fin 6 → Int
def dominates (a b : Profile) : Prop := ∀ i, a i≥b i
def SameCode (long : Fin 6→Bool) (a b : Profile) (ref : Fin 6) : Prop :=
  ∀ i, if long i then a i-a ref=b i-b ref else a i=b i

theorem same_code_comparable (long : Fin 6→Bool) (a b : Profile) (ref : Fin 6)
    (h : SameCode long a b ref) : dominates a b ∨ dominates b a := by
  by_cases hc : a ref ≥ b ref
  · left
    intro i
    specialize h i
    split at h <;> omega
  · right
    intro i
    specialize h i
    split at h <;> omega

/- A finite codes of code lists bounds a pairwise undominated table.
We use a direct list induction so this is kernel-checked under Std. -/
theorem nodup_subset_length {α : Type} [BEq α] [LawfulBEq α]
    (xs ys : List α) (hn : xs.Nodup) (h : ∀ x, x∈xs → x∈ys) :
    xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a t ih =>
    have hh := List.nodup_cons.mp hn
    have hy : a∈ys := h a (by simp)
    have ht : ∀ x, x∈t → x∈ys.erase a := by
      intro x hx
      have hne : x≠a := by intro eq; subst x; exact hh.1 hx
      exact (List.mem_erase_of_ne hne).2 (h x (by simp [hx]))
    have hl := ih (ys.erase a) hh.2 ht
    rw [List.length_erase_of_mem hy] at hl
    have hpos : 0<ys.length := by cases ys <;> simp_all
    simp
    omega

theorem map_nodup_of_pairwise {α β : Type} (f : α→β) (xs : List α)
    (hn : xs.Nodup) (hinj : ∀ a, a∈xs → ∀ b, b∈xs → f a=f b → a=b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := List.nodup_cons.mp hn
    simp only [List.map_cons,List.nodup_cons,List.mem_map]
    constructor
    · rintro ⟨x,hx,he⟩
      have heq : x=a := hinj x (by simp [hx]) a (by simp) he
      subst x
      exact h.1 hx
    · exact ih h.2 (fun x hx y hy he => hinj x (by simp [hx]) y (by simp [hy]) he)

theorem counted_antichain {α β : Type} [BEq β] [LawfulBEq β]
    (rows : List α) (code : α→β) (codes : List β)
    (hn : rows.Nodup) (hinj : ∀ a, a∈rows → ∀ b, b∈rows → code a=code b → a=b)
    (hm : ∀ a, a∈rows → code a∈codes) : rows.length ≤ codes.length := by
  have hnodup : (rows.map code).Nodup := map_nodup_of_pairwise code rows hn hinj
  have hsubset : ∀ c, c∈rows.map code → c∈codes := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact hm a ha
  simpa using nodup_subset_length (rows.map code) codes hnodup hsubset


/- Explicit enumeration for the global polynomial-count step. A row's
classification (short/long) may vary; the chosen reference is fixed
within a class or supplied externally for each of its six possibilities. -/
def enumWords {α : Type} (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => A.flatMap (fun a => (enumWords A n).map (fun w => a::w))

theorem enumWords_length {α : Type} (A : List α) (n : Nat) :
    (enumWords A n).length = A.length^n := by
  induction n with
  | zero => simp [enumWords]
  | succ n ih =>
    unfold enumWords
    rw [flatMap_const_len A _ (A.length^n) (fun _ _ => by simp [ih])]
    rw [Nat.pow_succ, Nat.mul_comm]

theorem enumWords_mem {α : Type} (A xs : List α) (n : Nat)
    (hl : xs.length=n) (h : ∀ x, x∈xs → x∈A) : xs∈enumWords A n := by
  induction xs generalizing n with
  | nil => subst n; simp [enumWords]
  | cons a t ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      have hlen : t.length=n := by simpa using hl
      have ht := ih n hlen (fun x hx => h x (by simp [hx]))
      simp only [enumWords,List.mem_flatMap,List.mem_map]
      exact ⟨a,h a (by simp),t,ht,rfl⟩

def tagAlphabet (short long : List Int) : List (Bool × Int) :=
  short.map (fun x => (false,x)) ++ long.map (fun x => (true,x))

def rowCode (long : Fin 6→Bool) (ref : Fin 6) (a : Profile) : List (Bool×Int) :=
  List.ofFn (fun i => (long i, if long i then a i-a ref else a i))

theorem rowCode_matches (longA longB : Fin 6→Bool) (ref : Fin 6) (a b : Profile)
    (he : rowCode longA ref a = rowCode longB ref b) :
    longA = longB ∧ SameCode longA a b ref := by
  have hp (i : Fin 6) :
      (longA i, if longA i then a i-a ref else a i) =
      (longB i, if longB i then b i-b ref else b i) := by
    have hg := congrArg (fun xs : List (Bool×Int) => xs[i.val]?) he
    simp only [rowCode,List.getElem?_ofFn,i.isLt,dite_true,Option.some.injEq] at hg
    exact hg
  have hb : longA = longB := funext (fun i => congrArg Prod.fst (hp i))
  refine ⟨hb, ?_⟩
  intro i
  have hi := congrArg Prod.snd (hp i)
  rw [← hb] at hi
  by_cases h : longA i = true
  · simpa [h] using hi
  · simpa [h] using hi

theorem rowCode_mem (short longValues : List Int) (long : Fin 6→Bool)
    (ref : Fin 6) (a : Profile)
    (hs : ∀ i, long i=false → a i∈short)
    (hd : ∀ i, long i=true → a i-a ref∈longValues) :
    rowCode long ref a ∈ enumWords (tagAlphabet short longValues) 6 := by
  apply enumWords_mem
  · simp [rowCode]
  · intro x hx
    unfold rowCode at hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have hb := Bool.eq_false_or_eq_true (long i)
    rcases hb with h|h
    · simp only [tagAlphabet,h,if_true,List.mem_append,List.mem_map]
      exact Or.inr ⟨a i-a ref,hd i h,rfl⟩
    · simp only [tagAlphabet,h,Bool.false_eq_true,if_false,List.mem_append,List.mem_map]
      exact Or.inl ⟨a i,hs i h,rfl⟩

/- End-to-end count once each retained row has short descriptions and
bounded differences to the common chosen reference. This verifies the
actual polynomial formula, not merely a comparison on sampled rows. -/
theorem profile_count (rows : List Profile) (classification : Profile→Fin 6→Bool)
    (ref : Fin 6) (short longValues : List Int)
    (hn : rows.Nodup)
    (anti : ∀ a, a∈rows → ∀ b, b∈rows → dominates a b → a=b)
    (hs : ∀ a, a∈rows → ∀ i, classification a i=false → a i∈short)
    (hd : ∀ a, a∈rows → ∀ i, classification a i=true → a i-a ref∈longValues) :
    rows.length ≤ (short.length + longValues.length)^6 := by
  have he := counted_antichain rows (fun a => rowCode (classification a) ref a)
    (enumWords (tagAlphabet short longValues) 6) hn ?_ ?_
  · simpa [enumWords_length,tagAlphabet] using he
  · intro a ha b hb hc
    have h := (rowCode_matches (classification a) (classification b) ref a b hc).2
    rcases same_code_comparable _ a b ref h with hab|hba
    · exact anti a ha b hb hab
    · exact (anti b hb a ha hba).symm
  · intro a ha
    exact rowCode_mem short longValues (classification a) ref a (hs a ha) (hd a ha)

/- The finite description list in the original count: W supplies simple
words; a label and two W-values plus a choice of extremum supply one
common difference. Two short tails are then added/subtracted. -/
def centers (W : List Int) (labels : List Nat)
    (extreme : Bool → Nat → Int → Int → Int) : List Int :=
  W ++ [false,true].flatMap (fun k =>
    labels.flatMap (fun l => W.flatMap (fun h => W.map (fun a => extreme k l h a))))

theorem centers_length (W : List Int) (labels : List Nat)
    (extreme : Bool → Nat → Int → Int → Int) :
    (centers W labels extreme).length = W.length + 2*labels.length*W.length*W.length := by
  unfold centers
  rw [List.length_append]
  rw [flatMap_const_len _ _ (labels.length*(W.length*W.length))]
  · simp [Nat.mul_assoc]
  · intro k _
    rw [flatMap_const_len _ _ (W.length*W.length)]
    intro l _
    rw [flatMap_const_len _ _ W.length (fun _ _ => by simp)]

def tailDifferences (C W : List Int) : List Int :=
  C.flatMap (fun c => W.flatMap (fun a => W.map (fun b => c+a-b)))

theorem tailDifferences_length (C W : List Int) :
    (tailDifferences C W).length=C.length*W.length*W.length := by
  unfold tailDifferences
  rw [flatMap_const_len _ _ (W.length*W.length)]
  · rw [Nat.mul_assoc]
  · intro c _
    rw [flatMap_const_len _ _ W.length (fun _ _ => by simp)]

theorem global_dictionary_bound (A : List Int) (labels : List Nat)
    (extreme : Bool→Nat→Int→Int→Int)
    (rows : List Profile) (classification : Profile→Fin 6→Bool) (ref : Fin 6)
    (hn : rows.Nodup)
    (anti : ∀ a, a∈rows → ∀ b, b∈rows → dominates a b → a=b)
    (hs : ∀ a, a∈rows → ∀ i, classification a i=false → a i∈words A 50)
    (hd : ∀ a, a∈rows → ∀ i, classification a i=true →
      a i-a ref ∈ tailDifferences (centers (words A 50) labels extreme) (words A 50)) :
    rows.length ≤ (A.length^50 +
      (A.length^50 + 2*labels.length*A.length^50*A.length^50)*
        A.length^50*A.length^50)^6 := by
  have h := profile_count rows classification ref (words A 50)
    (tailDifferences (centers (words A 50) labels extreme) (words A 50))
    hn anti hs hd
  simpa only [tailDifferences_length,centers_length,words_length] using h

#print axioms global_dictionary_bound

#print axioms extension_iff
#print axioms kept_slide_iff
#print axioms lower_slide_projection
#print axioms mixed_persist
#print axioms joint_expiry
#print axioms residual_no_propagation
#print axioms pad_sum_mem
#print axioms same_code_comparable
#print axioms counted_antichain
end GilbertQ2Repair
