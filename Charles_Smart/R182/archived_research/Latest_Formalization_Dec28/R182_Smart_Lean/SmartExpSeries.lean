import SmartExpMinimal
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000
namespace SmartExpSeries
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem natK_add (m n : Nat) : natK (K:=K) (m+n)=natK m+natK n := by
  induction n with
  | zero => simp [natK];grind
  | succ n ih => rw [Nat.add_succ];simp only [natK,ih];grind

theorem natK_mono (m n : Nat) (h : m≤n) : natK (K:=K) m≤natK n := by
  have he : m+(n-m)=n := by omega
  have hm:=natK_add (K:=K) m (n-m)
  rw [he] at hm
  have hpos:=natK_nonneg (K:=K) (n-m)
  grind

/-- Order completeness forces the natural-number embedding to be unbounded. -/
theorem archimedean [CompleteOrder K] (x : K) : ∃ n : Nat,x<natK (K:=K) n := by
  classical
  apply Classical.byContradiction
  intro hn
  let P : K→Prop := fun y=>∃n:Nat,y=natK (K:=K) n
  have hbounded : ∃ z:K,∀y,P y→y≤z := by
    refine ⟨x,?_⟩
    intro y hy
    obtain ⟨n,he⟩:=hy
    rw [he]
    apply Classical.byContradiction
    intro h
    exact hn ⟨n,by grind⟩
  obtain ⟨s,hu,hl⟩:=CompleteOrder.supremum P ⟨natK (K:=K) 0,⟨0,rfl⟩⟩ hbounded
  have hlo : ∀y,P y→y≤s-1 := by
    intro y hy
    obtain ⟨n,he⟩:=hy
    have hh:=hu (natK (K:=K) (n+1)) ⟨n+1,rfl⟩
    rw [he]
    simp only [natK] at hh
    grind
  have hh:=hl (s-1) hlo
  grind

/-- Ordinary finite initial-segment sum, with no analytic library. -/
def sumRange : Nat→(Nat→K)→K
  | 0,_=>0
  | n+1,f=>sumRange n f+f n

theorem sumRange_congr (n : Nat) (f g : Nat→K) (h : ∀i<n,f i=g i) :
    sumRange n f=sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi=>h i (by omega)),h n (by omega)]

theorem sumRange_add (n : Nat) (f g : Nat→K) :
    sumRange n (fun i=>f i+g i)=sumRange n f+sumRange n g := by
  induction n with
  | zero => simp [sumRange];grind
  | succ n ih => simp [sumRange,ih];grind

theorem sumRange_mul (n : Nat) (f : Nat→K) (a : K) :
    sumRange n (fun i=>a*f i)=a*sumRange n f := by
  induction n with
  | zero=>simp [sumRange] <;> grind
  | succ n ih=>simp [sumRange,ih];grind

theorem sumRange_nonneg (n : Nat) (f : Nat→K) (h : ∀i<n,0≤f i) :
    0≤sumRange n f := by
  induction n with
  | zero=>simp [sumRange] <;> grind
  | succ n ih=>
    have h0:=h n (by omega)
    have ht:=ih (fun i hi=>h i (by omega))
    simp only [sumRange]
    grind

theorem sumRange_mono (n : Nat) (f g : Nat→K) (h : ∀i<n,f i≤g i) :
    sumRange n f≤sumRange n g := by
  induction n with
  | zero=>simp [sumRange] <;> grind
  | succ n ih=>
    have h0:=h n (by omega)
    have ht:=ih (fun i hi=>h i (by omega))
    simp only [sumRange]
    grind

theorem sumRange_length_mono (n m : Nat) (f : Nat→K)
    (h : n≤m) (hn : ∀i,0≤f i) : sumRange n f≤sumRange m f := by
  induction m with
  | zero =>
    have he:n=0:=by omega
    rw [he]
    grind
  | succ m ih =>
    by_cases he:n=m+1
    · rw [he]
      grind
    · have hm:=ih (by omega)
      have hp:=hn m
      simp only [sumRange]
      grind

theorem sumRange_shift (n : Nat) (f : Nat→K) :
    sumRange (n+1) f=f 0+sumRange n (fun i=>f (i+1)) := by
  induction n with
  | zero=>simp [sumRange] <;> grind
  | succ n ih=>simp only [sumRange] at ih ⊢;grind

noncomputable def term (x : K) (j : Nat) : K := x^j*(factK (K:=K) j)⁻¹
noncomputable def seriesPartial (x : K) (n : Nat) : K := sumRange n (term x)

theorem pow_nonnegative (x : K) (hx : 0≤x) (j : Nat) : 0≤x^j := by
  induction j with
  | zero=>rw [Semiring.pow_zero];grind
  | succ j ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih hx

theorem term_nonneg (x : K) (hx : 0≤x) (j : Nat) : 0≤term x j := by
  unfold term
  exact OrderedRing.mul_nonneg (pow_nonnegative x hx j)
    (by have h:=positive_inv _ (factK_pos (K:=K) j);grind)

theorem term_zero (x : K) : term x 0=1 := by unfold term;rw [Semiring.pow_zero];simp [factK];grind

theorem term_one (x : K) : term x 1=x := by
  unfold term
  rw [show (1:Nat)=0+1 by rfl,Semiring.pow_succ,Semiring.pow_zero]
  simp [factK,natK]
  grind

theorem term_two (x : K) : term x 2=x*x/2 := by
  unfold term
  rw [show (2:Nat)=1+1 by rfl,Semiring.pow_succ,show (1:Nat)=0+1 by rfl,Semiring.pow_succ,Semiring.pow_zero]
  simp [factK,natK]
  grind

theorem term_recurrence (x : K) (j : Nat) :
    natK (K:=K) (j+1)*term x (j+1)=x*term x j := by
  have hf:=factK_pos (K:=K) j
  have hn:=natK_succ_pos (K:=K) j
  unfold term
  rw [Semiring.pow_succ]
  simp only [factK]
  grind

theorem partial_nonneg (x : K) (hx : 0≤x) (n : Nat) : 0≤seriesPartial x n :=
  sumRange_nonneg n _ (fun j _=>term_nonneg x hx j)

theorem partial_mono (x : K) (hx : 0≤x) (n m : Nat) (h : n≤m) :
    seriesPartial x n≤seriesPartial x m := sumRange_length_mono n m (term x) h (term_nonneg x hx)

theorem term_half (x : K) (hx : 0≤x) (j : Nat)
    (h : 2*x≤natK (K:=K) (j+1)) : 2*term x (j+1)≤term x j := by
  have hp:=term_nonneg x hx j
  have hn:=natK_succ_pos (K:=K) j
  have hm:=OrderedRing.mul_le_mul_of_nonneg_right h hp
  have he:=term_recurrence x j
  apply Classical.byContradiction
  intro hbad
  have hh:=OrderedRing.mul_lt_mul_of_pos_left (by grind:term x j<2*term x (j+1)) hn
  grind

/-- Uniform bound for all seriesPartial sums once every successive tail ratio
    is at most one half. -/
theorem partial_bound_at (x : K) (hx : 0≤x) (N : Nat)
    (hN : 2*x≤natK (K:=K) (N+1)) :
    ∀ n : Nat,seriesPartial x n≤seriesPartial x N+2*term x N := by
  have hinv : ∀ r : Nat,seriesPartial x (N+r)+2*term x (N+r)≤seriesPartial x N+2*term x N := by
    intro r
    induction r with
    | zero=>simp [Nat.add_zero] <;> grind
    | succ r ih=>
      have hm:=natK_mono (K:=K) (N+1) (N+r+1) (by omega)
      have hhalf:=term_half x hx (N+r) (by grind)
      have he : seriesPartial x (N+(r+1))=seriesPartial x (N+r)+term x (N+r) := by rw [Nat.add_succ];rfl
      rw [he]
      change seriesPartial x (N+r)+term x (N+r)+2*term x (N+r+1)≤_
      grind
  intro n
  by_cases hn:n≤N
  · have h:=partial_mono x hx n N hn
    have hp:=term_nonneg x hx N
    grind
  · have he:N+(n-N)=n:=by omega
    have hh:=hinv (n-N)
    rw [he] at hh
    have hp:=term_nonneg x hx n
    grind

theorem partial_bounded [CompleteOrder K] (x : K) (hx : 0≤x) :
    ∃ C:K,∀n:Nat,seriesPartial x n≤C := by
  obtain ⟨N,hN⟩:=archimedean (K:=K) (2*x)
  have hm:=natK_mono (K:=K) N (N+1) (by omega)
  exact ⟨seriesPartial x N+2*term x N,partial_bound_at x hx N (by grind)⟩

theorem partial_sup_exists [CompleteOrder K] (x : K) (hx : 0≤x) :
    ∃ s:K,(∀n:Nat,seriesPartial x n≤s)∧∀z:K,(∀n:Nat,seriesPartial x n≤z)→s≤z := by
  let P : K→Prop := fun y=>∃n:Nat,y=seriesPartial x n
  obtain ⟨C,hC⟩:=partial_bounded x hx
  obtain ⟨s,hu,hl⟩:=CompleteOrder.supremum P ⟨seriesPartial x 0,⟨0,rfl⟩⟩
    ⟨C,by intro y hy;obtain ⟨n,he⟩:=hy;rw [he];exact hC n⟩
  refine ⟨s,fun n=>hu _ ⟨n,rfl⟩,?_⟩
  intro z hz
  apply hl z
  intro y hy
  obtain ⟨n,he⟩:=hy
  rw [he]
  exact hz n

noncomputable def posExp [CompleteOrder K] (x : K) : K := by
  classical
  exact if hx:0≤x then Classical.choose (partial_sup_exists x hx) else 1

theorem posExp_spec [CompleteOrder K] (x : K) (hx : 0≤x) :
    (∀n:Nat,seriesPartial x n≤posExp x)∧∀z:K,(∀n:Nat,seriesPartial x n≤z)→posExp x≤z := by
  classical
  unfold posExp
  rw [dif_pos hx]
  exact Classical.choose_spec (partial_sup_exists x hx)

theorem partial_one (x : K) : seriesPartial x 1=1 := by
  unfold seriesPartial
  simp only [sumRange,term_zero]
  grind

theorem partial_two (x : K) : seriesPartial x 2=1+x := by
  unfold seriesPartial
  simp only [sumRange,term_zero,term_one]
  grind

theorem posExp_ge_one [CompleteOrder K] (x : K) (hx : 0≤x) : 1≤posExp x := by
  have h:=(posExp_spec x hx).1 1
  rw [partial_one] at h
  exact h

/-- Near-zero positive series has explicit quadratic remainder. -/
theorem posExp_near_zero [CompleteOrder K] (x : K) (hx : 0≤x) (hx1 : x≤1/2) :
    1+x≤posExp x ∧ posExp x≤1+x+x*x := by
  have h:=(posExp_spec x hx).1 2
  rw [partial_two] at h
  refine ⟨h,?_⟩
  have hN : 2*x≤natK (K:=K) (2+1) := by simp [natK];grind
  have hb:=partial_bound_at x hx 2 hN
  have hsup:=(posExp_spec x hx).2 _ hb
  rw [partial_two,term_two] at hsup
  grind

theorem posExp_zero [CompleteOrder K] : posExp (0:K)=1 := by
  have h:=posExp_near_zero (0:K) (by grind) (by grind)
  grind

noncomputable def convolution (x y : K) (k : Nat) : K :=
  sumRange (k+1) (fun i=>term x i*term y (k-i))

/-- Cauchy diagonal recurrence, proved by finite reindexing and the
    factorial-term recurrence. This avoids any assumed binomial theorem. -/
theorem convolution_recurrence (x y : K) (k : Nat) :
    natK (K:=K) (k+1)*convolution x y (k+1)=(x+y)*convolution x y k := by
  let a:=term x
  let b:=term y
  let f1:=fun i : Nat=>natK (K:=K) i*a i*b (k+1-i)
  let f2:=fun i : Nat=>natK (K:=K) (k+1-i)*a i*b (k+1-i)
  have hsplit : natK (K:=K) (k+1)*convolution x y (k+1)=
      sumRange (k+2) f1+sumRange (k+2) f2 := by
    unfold convolution
    rw [←sumRange_mul,←sumRange_add]
    apply sumRange_congr
    intro i hi
    have hI : i+(k+1-i)=k+1 := by omega
    have hnat:=natK_add (K:=K) i (k+1-i)
    rw [hI] at hnat
    unfold f1 f2 a b
    grind
  have h1 : sumRange (k+2) f1=x*convolution x y k := by
    rw [sumRange_shift]
    have h0 : f1 0=0 := by unfold f1; simp [natK];grind
    rw [h0]
    unfold convolution
    rw [←sumRange_mul]
    have he : sumRange (k+1) (fun i=>f1 (i+1))=
        sumRange (k+1) (fun i=>x*(term x i*term y (k-i))) := by
      apply sumRange_congr
      intro i hi
      have hR:=term_recurrence x i
      have hI : k+1-(i+1)=k-i := by omega
      unfold f1 a b
      rw [hI]
      grind
    rw [he]
    grind
  have h2 : sumRange (k+2) f2=y*convolution x y k := by
    change sumRange (k+1) f2+f2 (k+1)=_
    have h0 : f2 (k+1)=0 := by unfold f2;simp [Nat.sub_self,natK];grind
    rw [h0]
    unfold convolution
    rw [←sumRange_mul]
    have he : sumRange (k+1) f2=
        sumRange (k+1) (fun i=>y*(term x i*term y (k-i))) := by
      apply sumRange_congr
      intro i hi
      have hI : k+1-i=(k-i)+1 := by omega
      have hR:=term_recurrence y (k-i)
      unfold f2 a b
      rw [hI]
      grind
    rw [he]
    grind
  rw [hsplit,h1,h2]
  grind

theorem convolution_term (x y : K) (k : Nat) :
    convolution x y k=term (x+y) k := by
  induction k with
  | zero =>
    unfold convolution
    simp only [sumRange,Nat.sub_zero,term_zero]
    grind
  | succ k ih =>
    have h1:=convolution_recurrence x y k
    rw [ih] at h1
    have h2:=term_recurrence (x+y) k
    have hn:=natK_succ_pos (K:=K) k
    have hne : natK (K:=K) (k+1)≠0 := by grind
    have he:=h1.trans h2.symm
    have hm:=congrArg (fun z : K=>(natK (K:=K) (k+1))⁻¹*z) he
    grind

noncomputable def triangle (x y : K) (n : Nat) : K :=
  sumRange n (fun i=>term x i*seriesPartial y (n-i))

/-- Triangular finite sum equals the initial segment of the convolution. -/
theorem triangle_partial (x y : K) (n : Nat) :
    triangle x y n=seriesPartial (x+y) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have htri : triangle x y (n+1)=triangle x y n+convolution x y n := by
      unfold triangle convolution
      change sumRange n (fun i=>term x i*seriesPartial y (n+1-i))+
        term x n*seriesPartial y (n+1-n)=
        sumRange n (fun i=>term x i*seriesPartial y (n-i))+
        (sumRange n (fun i=>term x i*term y (n-i))+term x n*term y (n-n))
      have hsum : sumRange n (fun i=>term x i*seriesPartial y (n+1-i))=
          sumRange n (fun i=>term x i*seriesPartial y (n-i))+
          sumRange n (fun i=>term x i*term y (n-i)) := by
        rw [←sumRange_add]
        apply sumRange_congr
        intro i hi
        have he:n+1-i=(n-i)+1:=by omega
        rw [he]
        change term x i*(seriesPartial y (n-i)+term y (n-i))=
          term x i*seriesPartial y (n-i)+term x i*term y (n-i)
        grind
      rw [hsum,show n+1-n=1 by omega,partial_one,Nat.sub_self,term_zero]
      grind
    rw [htri,ih,convolution_term]
    rfl

theorem sumRange_mul_right (n : Nat) (f : Nat→K) (a : K) :
    sumRange n (fun i=>f i*a)=sumRange n f*a := by
  have he : (fun i=>f i*a)=(fun i=>a*f i) := by funext i;grind
  rw [he,sumRange_mul]
  grind

/-- Upper triangular/product inequality for the nonnegative series. -/
theorem partial_add_le_product (x y : K) (hx : 0≤x) (hy : 0≤y) (n : Nat) :
    seriesPartial (x+y) n≤seriesPartial x n*seriesPartial y n := by
  rw [←triangle_partial]
  unfold triangle
  have h := sumRange_mono n (fun i=>term x i*seriesPartial y (n-i))
    (fun i=>term x i*seriesPartial y n) (by
      intro i hi
      exact OrderedRing.mul_le_mul_of_nonneg_left (partial_mono y hy (n-i) n (by omega))
        (term_nonneg x hx i))
  rw [sumRange_mul_right] at h
  exact h

/-- Every finite rectangular product is below a sufficiently large
    triangular initial segment. -/
theorem product_le_partial_add (x y : K) (hx : 0≤x) (hy : 0≤y) (n m : Nat) :
    seriesPartial x n*seriesPartial y m≤seriesPartial (x+y) (n+m) := by
  rw [←triangle_partial]
  unfold triangle
  have h := sumRange_mono n (fun i=>term x i*seriesPartial y m)
    (fun i=>term x i*seriesPartial y (n+m-i)) (by
      intro i hi
      exact OrderedRing.mul_le_mul_of_nonneg_left (partial_mono y hy m (n+m-i) (by omega))
        (term_nonneg x hx i))
  rw [sumRange_mul_right] at h
  have h2 := sumRange_length_mono n (n+m) (fun i=>term x i*seriesPartial y (n+m-i))
    (by omega) (fun i=>OrderedRing.mul_nonneg (term_nonneg x hx i) (partial_nonneg y hy _))
  change seriesPartial x n*seriesPartial y m≤_ at h
  grind

/-- Positive exponential addition is a consequence of exact finite
    convolution and the defining least-upper-bound property. -/
theorem posExp_add [CompleteOrder K] (x y : K) (hx : 0≤x) (hy : 0≤y) :
    posExp (x+y)=posExp x*posExp y := by
  have hz : 0≤x+y := by grind
  have hEx:=posExp_ge_one x hx
  have hEy:=posExp_ge_one y hy
  have hEz:=posExp_ge_one (x+y) hz
  have hUpper : posExp (x+y)≤posExp x*posExp y := by
    apply (posExp_spec (x+y) hz).2
    intro n
    have hp:=partial_add_le_product x y hx hy n
    have h1:=(posExp_spec x hx).1 n
    have h2:=(posExp_spec y hy).1 n
    have h3:=OrderedRing.mul_le_mul_of_nonneg_right h1 (partial_nonneg y hy n)
    have h4:=OrderedRing.mul_le_mul_of_nonneg_left h2 (by grind:0≤posExp x)
    grind
  have hProd : ∀ n m : Nat,seriesPartial x n*seriesPartial y m≤posExp (x+y) := by
    intro n m
    have h:=product_le_partial_add x y hx hy n m
    have hh:=(posExp_spec (x+y) hz).1 (n+m)
    grind
  have hN : ∀ n : Nat,seriesPartial x n*posExp y≤posExp (x+y) := by
    intro n
    let c:=seriesPartial x n
    have hc:=partial_nonneg x hx n
    by_cases he:c=0
    · change c*posExp y≤_
      rw [he]
      grind
    · have hcp : 0<c := by unfold c at he ⊢;grind
      have hbound : ∀m:Nat,seriesPartial y m≤posExp (x+y)/c := by
        intro m
        have hh:=hProd n m
        change c*seriesPartial y m≤_ at hh
        apply Classical.byContradiction
        intro hbad
        have hmul:=OrderedRing.mul_lt_mul_of_pos_left (by grind:posExp (x+y)/c<seriesPartial y m) hcp
        have hEq:c*(posExp (x+y)/c)=posExp (x+y) := by grind
        rw [hEq] at hmul
        grind
      have hsup:=(posExp_spec y hy).2 _ hbound
      have hm:=OrderedRing.mul_le_mul_of_nonneg_left hsup (by grind:0≤c)
      have hEq:c*(posExp (x+y)/c)=posExp (x+y) := by grind
      rw [hEq] at hm
      exact hm
  have hLower : posExp x*posExp y≤posExp (x+y) := by
    have hbound : ∀n:Nat,seriesPartial x n≤posExp (x+y)/posExp y := by
      intro n
      have hh:=hN n
      apply Classical.byContradiction
      intro hbad
      have hm:=OrderedRing.mul_lt_mul_of_pos_right (by grind:posExp (x+y)/posExp y<seriesPartial x n)
        (by grind:0<posExp y)
      have hEq:(posExp (x+y)/posExp y)*posExp y=posExp (x+y) := by grind
      rw [hEq] at hm
      grind
    have hs:=(posExp_spec x hx).2 _ hbound
    have hm:=OrderedRing.mul_le_mul_of_nonneg_right hs (by grind:0≤posExp y)
    have hEq:(posExp (x+y)/posExp y)*posExp y=posExp (x+y) := by grind
    rw [hEq] at hm
    exact hm
  grind

/-- Full exponential on the order-complete field, obtained from the
    positive factorial series and reciprocal extension. -/
noncomputable def seriesExp [CompleteOrder K] (x : K) : K := by
  classical
  exact if 0≤x then posExp x else (posExp (-x))⁻¹

theorem seriesExp_nonneg_arg [CompleteOrder K] (x : K) (hx : 0≤x) :
    seriesExp x=posExp x := by
  classical
  simp [seriesExp,hx]

theorem seriesExp_neg_arg [CompleteOrder K] (x : K) (hx : x<0) :
    seriesExp x=(posExp (-x))⁻¹ := by
  classical
  simp [seriesExp,show ¬0≤x by grind]

theorem seriesExp_zero [CompleteOrder K] : seriesExp (0:K)=1 := by
  rw [seriesExp_nonneg_arg _ (by grind),posExp_zero]

theorem seriesExp_positive [CompleteOrder K] (x : K) : 0<seriesExp x := by
  by_cases hx:0≤x
  · rw [seriesExp_nonneg_arg x hx]
    have h:=posExp_ge_one x hx
    grind
  · rw [seriesExp_neg_arg x (by grind)]
    have h:=posExp_ge_one (-x) (by grind)
    exact positive_inv _ (by grind)

/-- Mixed-sign addition, using the positive-series law only. -/
theorem seriesExp_mixed_add [CompleteOrder K] (x y : K)
    (hx : 0≤x) (hy : y<0) :
    seriesExp (x+y)=seriesExp x*seriesExp y := by
  rw [seriesExp_nonneg_arg x hx,seriesExp_neg_arg y hy]
  have hEy:=posExp_ge_one (-y) (by grind)
  have hEx:=posExp_ge_one x hx
  have hneY : posExp (-y)≠0 := by grind
  by_cases hz:0≤x+y
  · rw [seriesExp_nonneg_arg _ hz]
    have he:=posExp_add (x+y) (-y) hz (by grind)
    rw [show x+y+(-y)=x by grind] at he
    have hm:=congrArg (fun t : K=>t*(posExp (-y))⁻¹) he
    grind
  · rw [seriesExp_neg_arg _ (by grind)]
    have he:=posExp_add (-(x+y)) x (by grind) hx
    rw [show -(x+y)+x= -y by grind] at he
    have hEz:=posExp_ge_one (-(x+y)) (by grind)
    have hneZ : posExp (-(x+y))≠0 := by grind
    have hm:=congrArg (fun t : K=>t*(posExp (-y))⁻¹*(posExp (-(x+y)))⁻¹) he
    grind

theorem seriesExp_add [CompleteOrder K] (x y : K) :
    seriesExp (x+y)=seriesExp x*seriesExp y := by
  by_cases hx:0≤x
  · by_cases hy:0≤y
    · rw [seriesExp_nonneg_arg _ (by grind:0≤x+y),seriesExp_nonneg_arg x hx,
        seriesExp_nonneg_arg y hy]
      exact posExp_add x y hx hy
    · exact seriesExp_mixed_add x y hx (by grind)
  · by_cases hy:0≤y
    · have h:=seriesExp_mixed_add y x hy (by grind)
      rw [show y+x=x+y by grind] at h
      grind
    · rw [seriesExp_neg_arg _ (by grind:x+y<0),seriesExp_neg_arg x (by grind),
        seriesExp_neg_arg y (by grind)]
      have he:=posExp_add (-x) (-y) (by grind) (by grind)
      rw [show -x+(-y)= -(x+y) by grind] at he
      rw [he]
      have hEx:=posExp_ge_one (-x) (by grind)
      have hEy:=posExp_ge_one (-y) (by grind)
      have hneX:posExp (-x)≠0:=by grind
      have hneY:posExp (-y)≠0:=by grind
      grind

/-- Both one-sided near-zero series remainders are quadratic. -/
theorem seriesExp_near_zero [CompleteOrder K] (h : K)
    (hs : ab h≤1/2) :
    0≤seriesExp h-1-h ∧ seriesExp h-1-h≤ab h*ab h := by
  by_cases hn:0≤h
  · rw [seriesExp_nonneg_arg h hn,ab_eq_nonneg h hn] at *
    have hh:=posExp_near_zero h hn hs
    grind
  · let t:= -h
    have ht : 0<t:=by unfold t;grind
    have hab : ab h=t := by
      unfold t
      rw [←ab_neg h,ab_eq_nonneg (-h) (by grind)]
    rw [hab] at hs ⊢
    rw [seriesExp_neg_arg h (by grind)]
    have hEq : (posExp (-h))⁻¹-1-h=(posExp t)⁻¹-1+t := by unfold t;grind
    rw [hEq]
    have hP:=posExp_near_zero t (by grind) hs
    let R:=posExp t-1-t
    have hR : 0≤R ∧ R≤t*t := by unfold R;grind
    have hmul1:=OrderedRing.mul_nonneg (by grind:0≤1-t) hR.1
    have hmul2:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:1-t≤1) hR.1
    have hNum : 0≤1-posExp t+t*posExp t ∧ 1-posExp t+t*posExp t≤t*t := by
      have he : 1-posExp t+t*posExp t=t*t-(1-t)*R := by unfold R;grind
      rw [he]
      grind
    have hE : 0<posExp t := by have h:=posExp_ge_one t (by grind);grind
    have hInv:=positive_inv _ hE
    have hInvLe : (posExp t)⁻¹≤1 := by
      have h:=posExp_ge_one t (by grind)
      have hm:=OrderedRing.mul_le_mul_of_nonneg_right h (by grind:0≤(posExp t)⁻¹)
      grind
    have he : (posExp t)⁻¹-1+t=(1-posExp t+t*posExp t)*(posExp t)⁻¹ := by grind
    have hpos:=OrderedRing.mul_nonneg hNum.1 (by grind:0≤(posExp t)⁻¹)
    have hm1:=OrderedRing.mul_le_mul_of_nonneg_right hNum.2 (by grind:0≤(posExp t)⁻¹)
    have hm2:=OrderedRing.mul_le_mul_of_nonneg_left hInvLe (sq_nonneg t)
    rw [he]
    grind

theorem seriesExp_derivative_zero [CompleteOrder K] :
    HasD (seriesExp (K:=K)) 0 1 := by
  apply hasD_of_ab
  intro ε he
  obtain ⟨δ,hδ,hδ1,hδε⟩:=minpos (1/2:K) ε (positive_div _ _ (by grind) (by grind)) he
  refine ⟨δ,hδ,?_⟩
  intro h hl hu _
  have hsmall:=ab_small h δ hδ hl hu
  have hh:=seriesExp_near_zero h (by grind)
  have hEq : seriesExp (0+h)-seriesExp (0:K)-1*h=seriesExp h-1-h := by
    rw [seriesExp_zero,show (0:K)+h=h by grind]
    grind
  rw [hEq,ab_eq_nonneg _ hh.1]
  have hm:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:ab h≤ε) (ab_nonneg h)
  grind

theorem seriesExp_derivative [CompleteOrder K] (x : K) :
    HasD (seriesExp (K:=K)) x (seriesExp x) := by
  have h0 : HasD (seriesExp (K:=K)) (x-x) 1 := by
    rw [show x-x=0 by grind]
    exact seriesExp_derivative_zero
  have hT:=d_translate (seriesExp (K:=K)) x 1 x h0
  have hS:=d_shift_scale (fun t : K=>seriesExp (t-x)) x 1 (seriesExp x) hT
  have he : (fun t : K=>seriesExp x*seriesExp (t-x))=seriesExp := by
    funext t
    have hh:=seriesExp_add x (t-x)
    rw [show x+(t-x)=t by grind] at hh
    exact hh.symm
  rw [he,show seriesExp x*1=seriesExp x by grind] at hS
  exact hS

/-- Actual normalized exponential existence, using only order completeness
    and the field/order operations. No scalar-exponential axiom remains. -/
theorem normalized_exp_exists [CompleteOrder K] :
    ∃ exp : K→K,NormalizedExp exp :=
  ⟨seriesExp,seriesExp_zero,seriesExp_derivative⟩

theorem constructed_normalized_exp [CompleteOrder K] : NormalizedExp (seriesExp (K:=K)) :=
  ⟨seriesExp_zero,seriesExp_derivative⟩

/-- Principal R182 construction with no additional analytic-function
    interface: actual factorial-series exponential on the complete field. -/
theorem full_smooth_example_constructed [CompleteOrder K] (n : Nat) :
    let exp:=seriesExp (K:=K)
    let u:=diagMap (phiJets exp 0) (n:=n)
    TightConstant u∧(∀v,¬TighterOne u v)∧
    (∀x,HasFDDiag u x (slope exp x))∧
    (∀(i:Fin (n+1)) (x:Vec (K:=K) (n+1)),jet exp i [] x=u x i)∧
    (∀(i:Fin (n+1)) (l:List (Fin (n+1))) (x:Vec (K:=K) (n+1)),HasFDScalar (jet exp i l) x (fun j=>jet exp i (j::l) x))∧
    (0<n→¬AffineMap u)∧
    (∀k,0<k→k≤n+1→∃x:Vec (K:=K) (n+1),∃r:K,OpenStratum exp k x r) :=
  full_smooth_example_from_normalized seriesExp constructed_normalized_exp n

#print axioms archimedean
#print axioms partial_bounded
#print axioms posExp_near_zero
#print axioms convolution_term
#print axioms triangle_partial
#print axioms posExp_add
#print axioms seriesExp_add
#print axioms seriesExp_near_zero
#print axioms seriesExp_derivative
#print axioms normalized_exp_exists
#print axioms full_smooth_example_constructed
end
end SmartExpSeries
