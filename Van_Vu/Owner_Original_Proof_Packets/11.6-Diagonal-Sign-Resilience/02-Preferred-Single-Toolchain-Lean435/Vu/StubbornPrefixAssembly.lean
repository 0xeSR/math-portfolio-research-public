module

public import Vu.StubbornFiniteNetCount
public import Vu.StubbornLittlewoodOfford
public import Vu.StubbornOperatorNorm

@[expose] public section

/-! Finite concentration-scale upper bound and assembly of rounded
nets with the kernel-checked prefix probability machinery. -/
namespace Vu.StubbornPrefixAssembly
open scoped BigOperators
open Finset Classical MeasureTheory
open scoped ENNReal
open Vu.StubbornFiniteNetCount Vu.StubbornIntegerNetCount Vu.StubbornBoxNormalization Vu.StubbornBoxes
open Vu.StubbornRoundingSlabs Vu.StubbornRoundedNet
open Vu.StubbornLittlewoodOfford Vu.StubbornFiniteNet
open Vu.StubbornPrefixNet Vu.StubbornOperatorNorm
noncomputable section

variable {n : ℕ}

/-- Sign-window LO bound at radius ν/h, where at least δn
coordinates exceed that radius and h²=n. -/
theorem spread_small_window (x : Fin n→ℝ) (h ν δ : ℝ) (hh : 0<h)
    (hν : 0<ν) (hδ : 0<δ) (hδ1 : δ≤1) (hn : h^2=n)
    (hspread : δ*n ≤ ((univ.filter (fun i => ν/h < |x i|)).card:ℝ)) (t : ℝ) :
    cubeMass (fun b => |X x b-t|≤ν/h) ≤ 2/(δ*h) := by
  classical
  let P := {i : Fin n // ν/h < |x i|}
  let g := Fintype.card P
  have hg : g=(univ.filter (fun i => ν/h< |x i|)).card := by
    simp [g,P,Fintype.card_subtype]
  have hgn : g≤n := by rw [hg]; exact (card_filter_le ..).trans_eq (by simp)
  have hc := signWindow_card_partial x t (ν/h) (by positivity)
    (fun i => ν/h < |x i|) (fun _ hi => hi)
  rw [Fintype.card_fin] at hc
  change (signWindow x t (ν/h)).card≤2^(n-g)*g.choose (g/2) at hc
  have he : (univ.filter (fun b => |X x b-t|≤ν/h)) = signWindow x t (ν/h) := by
    ext b
    simp only [mem_filter,mem_univ,true_and,signWindow]
    simp [X,signSum,signVal,sgn,mul_comm]
  let ρ : ℝ := (g.choose (g/2):ℝ)/(2:ℝ)^g
  have hmass : cubeMass (fun b => |X x b-t|≤ν/h)≤ρ := by
    rw [cubeMass_eq_subsetMass,he]
    unfold subsetMass
    rw [Fintype.card_fin]
    have hcr : ((signWindow x t (ν/h)).card:ℝ)≤2^(n-g)*(g.choose (g/2):ℝ) := by
      exact_mod_cast hc
    refine (div_le_div_of_nonneg_right hcr (by positivity)).trans_eq ?_
    have hpow : (2:ℝ)^n=2^(n-g)*2^g := by rw [←pow_add,Nat.sub_add_cancel hgn]
    rw [hpow]
    dsimp [ρ]
    field_simp <;> ring
  have hρ0 : 0≤ρ := by dsimp [ρ]; positivity
  have hcent := centralOddEvenSquared g
  have hcentR : ((g/2+1:ℕ):ℝ)*(g.choose (g/2):ℝ)^2≤(4:ℝ)^g := by
    exact_mod_cast hcent
  have hc2 : ((g/2+1:ℕ):ℝ)*ρ^2≤1 := by
    dsimp [ρ]
    rw [div_pow,←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    rw [one_mul,←pow_mul,Nat.mul_comm, pow_mul]
    norm_num
    simpa using hcentR
  have hcoef : δ*h^2/2≤((g/2+1:ℕ):ℝ) := by
    rw [hn]
    rw [← hg] at hspread
    have hg' : (g:ℝ)≤2*((g/2+1:ℕ):ℝ) := by exact_mod_cast (show g≤2*(g/2+1) by omega)
    linarith
  have hsmall := (mul_le_mul_of_nonneg_right hcoef (sq_nonneg ρ)).trans hc2
  have hρ : ρ≤2/(δ*h) := by
    rw [le_div_iff₀ (mul_pos hδ hh)]
    have hupper : (ρ*(δ*h))^2 ≤ 2*δ := by
      calc
        _ = (2*δ)*(δ*h^2/2*ρ^2) := by ring
        _ ≤ (2*δ)*1 := mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = _ := by ring
    have hsquare : (ρ*(δ*h))^2≤(2:ℝ)^2 := by linarith only [hupper,hδ1]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsquare (by norm_num))
  exact hmass.trans hρ

/-- Finite union bound over arbitrary center sets in a single sign cube. -/
theorem cubeMass_union {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (P : α→(ι→Bool)→Prop) :
    cubeMass (fun b => ∃ x∈S,P x b)≤∑ x∈S,cubeMass (P x) := by
  classical
  rw [show (∑ x ∈ S,cubeMass (P x)) =
      cubeAvg (fun b => ∑ x ∈ S, if P x b then (1:ℝ) else 0) from
      (cubeAvg_finsum S (fun x b => if P x b then 1 else 0)).symm]
  apply cubeAvg_mono
  intro b
  by_cases hb : ∃ x∈S,P x b
  · obtain ⟨x,hx,hpx⟩ := hb
    rw [if_pos (show ∃ x∈S,P x b from ⟨x,hx,hpx⟩)]
    calc
      _ = (if P x b then (1:ℝ) else 0) := by simp [hpx]
      _ ≤ _ := Finset.single_le_sum (f:=fun j=>if P j b then (1:ℝ) else 0)
        (fun i _=>by split <;>norm_num) hx
  · rw [if_neg hb]
    apply sum_nonneg
    intro i _
    split <;>norm_num

/-- Cover any window of radius a by consecutive radius r0 windows.
Only floor(a/r0)+1 centers are needed. -/
theorem cover_window {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι→ℝ) (a r0 t : ℝ) (hr0 : 0<r0) (ha : 0≤a)
    (C : ℝ) (hC : 0≤C) (hsmall : ∀ c, cubeMass (fun b => |X v b-c|≤r0)≤C) :
    cubeMass (fun b => |X v b-t|≤a)≤(a/r0+1)*C := by
  let J := ⌊a/r0⌋₊+1
  let c := fun j : ℕ => t-a+(2*(j:ℝ)+1)*r0
  have hcover : ∀ b : ι→Bool, |X v b-t|≤a →
      ∃ j∈range J, |X v b-c j|≤r0 := by
    intro b hb
    let z := (X v b-(t-a))/(2*r0)
    have hz : 0≤z := by
      dsimp [z]
      apply div_nonneg _ (by positivity)
      linarith [(abs_le.mp hb).1]
    have hza : z≤a/r0 := by
      dsimp [z]
      rw [div_le_div_iff₀ (by positivity : 0<2*r0) hr0]
      nlinarith [(abs_le.mp hb).2]
    let j := ⌊z⌋₊
    have hj : j<J := Nat.lt_succ_of_le (Nat.floor_mono hza)
    have hlo : (j:ℝ)≤z := Nat.floor_le hz
    have hhi : z<(j:ℝ)+1 := Nat.lt_floor_add_one _
    refine ⟨j,mem_range.mpr hj,abs_le.mpr ⟨?_,?_⟩⟩
    · have hh := (le_div_iff₀ (by positivity : 0<2*r0)).mp hlo
      try dsimp [z] at hh
      try dsimp [c]
      nlinarith
    · have hh := (div_lt_iff₀ (by positivity : 0<2*r0)).mp hhi
      try dsimp [z] at hh
      try dsimp [c]
      nlinarith
  refine (cubeMass_mono hcover).trans ((cubeMass_union (range J) _).trans ?_)
  calc
    _ ≤ ∑ _ ∈ range J, C := sum_le_sum (fun j _=>hsmall (c j))
    _ = (J:ℝ)*C := by simp
    _ ≤ (a/r0+1)*C := by
      apply mul_le_mul_of_nonneg_right _ hC
      have hF := Nat.floor_le (show 0≤a/r0 by positivity)
      dsimp [J]
      push_cast
      linarith

/-- Large radius windows have linear mass bound; this forces the
maximum admissible concentration scale below ν/h when L is chosen
large enough. -/
theorem spread_large_window (x : Fin n→ℝ) (h ν δ : ℝ)
    (hh : 0<h) (hν : 0<ν) (hδ : 0<δ) (hδ1 : δ≤1) (hn : h^2=n)
    (hspread : δ*n ≤ ((univ.filter (fun i => ν/h < |x i|)).card:ℝ))
    (a t : ℝ) (ha : ν/h≤a) :
    cubeMass (fun b => |X x b-t|≤a)≤4*a/(δ*ν) := by
  have hr0 : 0<ν/h := by positivity
  refine (cover_window x a (ν/h) t hr0 (hr0.le.trans ha) (2/(δ*h))
    (by positivity) (spread_small_window x h ν δ hh hν hδ hδ1 hn hspread)).trans ?_
  have ha' : 1≤a/(ν/h) := (le_div_iff₀ hr0).mpr (by simpa using ha)
  calc
    _ ≤ (2*(a/(ν/h)))*(2/(δ*h)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp [hh.ne',hν.ne',hδ.ne'] <;> ring

/-- Select a finite scale and take its upper bound from the spread
LO estimate, avoiding any continuity/supremum issue for Q. -/
theorem finite_scale_bounded (x : Fin n→ℝ) (h ν δ L : ℝ)
    (hh : 0<h) (hν : 0<ν) (hδ : 0<δ) (hδ1 : δ≤1) (hL : 0<L)
    (hLlarge : 4/(δ*ν)<L) (hn : h^2=n)
    (hspread : δ*n≤((univ.filter (fun i => ν/h< |x i|)).card:ℝ)) :
    ∃ τ c : ℝ, 0<τ ∧ τ<ν/h ∧ L*τ≤cubeMass (fun b => |X x b-c|≤τ) ∧
      ∀ a≥τ, ∀ t : ℝ, cubeMass (fun b => |X x b-t|≤a)≤L*a := by
  obtain ⟨τ,c,hτ,hupper,hlower,hlarge,hsmall⟩ := exists_finite_scale x L hL
  have ht : τ<ν/h := by
    by_contra! hbad
    have hm := spread_large_window x h ν δ hh hν hδ hδ1 hn hspread τ c hbad
    have hgt := mul_lt_mul_of_pos_right hLlarge hτ
    have he : 4/(δ*ν)*τ=4*τ/(δ*ν) := by ring
    linarith
  exact ⟨τ,c,hτ,ht,hlarge,hsmall⟩

/-- Finite dyadic covering: a scale strictly larger than t0 and at
most 2^J t0 falls into one of the J half-open scale intervals. -/
theorem dyadic_cover (t0 τ : ℝ) (_ht0 : 0<t0) (hτ : t0<τ)
    (J : ℕ) (hJ : τ≤(2:ℝ)^J*t0) :
    ∃ j∈range J, τ≤(2:ℝ)^(j+1)*t0 ∧ ((2:ℝ)^(j+1)*t0)/2<τ := by
  induction J with
  | zero => norm_num at hJ; linarith
  | succ J ih =>
    by_cases h : τ≤(2:ℝ)^J*t0
    · obtain ⟨j,hj,hlo,hhi⟩ := ih h
      exact ⟨j,range_mono (Nat.le_succ _) hj,hlo,hhi⟩
    · refine ⟨J,mem_range.mpr (Nat.lt_succ_self _),hJ,?_⟩
      rw [pow_succ]
      linarith


/-- The stronger (existential) bad-prefix event. A measurable selected
normal with a large exact atom is necessarily in this event. -/
def badKernelNormal (ν L t0 : ℝ) (s : ℕ)
    (A : SignRows (n-1) n) : Prop :=
  ∃ x : Fin n→ℝ, (∑ i, (x i)^2)=1 ∧
    (∀ y : Fin n→ℝ, (univ.filter (fun i => y i≠0)).card≤s →
      ν^2<∑ i, (x i-y i)^2) ∧
    (∀ i, X x (A i)=0) ∧
    L*t0<cubeMass (fun b => X x b=0)

/-- The exact final finite conditional-prefix theorem, given only the
stated integer-net cardinality bound at the admissible scales.

This is stronger than the selected-normal version and uses the
fully verified norm exceptional estimate with K=512. -/
theorem prefix_bad_normal_of_count (n : ℕ) (hn : 1024≤n)
    (ν δ L t0 Cnet M : ℝ) (s : ℕ)
    (hν : 0<ν) (hν1 : ν≤1) (hδ : 0<δ) (hδ1 : δ≤1)
    (hs : δ*n≤(s+1:ℕ)) (hL : 0<L) (hL1 : 1≤144*L)
    (hLlarge : 4/(δ*ν)<L) (ht0 : 0<t0) (htmin : (1/2:ℝ)^n≤t0)
    (hCnet : 0≤Cnet)
    (hM : (512:ℝ)^2+144*L*Cnet+4≤M)
    (hcount : ∀ T, t0<T → T≤2*ν/Real.sqrt n →
      ((finiteNet n (Real.sqrt n) T ν L s).card:ℝ)≤Real.exp (-M*n)*(Cnet/T)^n) :
    rowMass (badKernelNormal (n:=n) ν L t0 s)≤(1/4:ℝ)^n := by
  classical
  have hn0 : 0<n := by omega
  have hnR : (0:ℝ)<n := by exact_mod_cast hn0
  let h := Real.sqrt n
  have hh : 0<h := Real.sqrt_pos.mpr hnR
  have hh2 : h^2=(n:ℝ) := Real.sq_sqrt hnR.le
  have hh32 : 32≤h := by
    have hnR' : (1024:ℝ)≤n := by exact_mod_cast hn
    nlinarith
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt ((ν/h)/t0) (by norm_num : (1:ℝ)<2)
  have hJ' : ν/h≤(2:ℝ)^J*t0 := ((div_lt_iff₀ ht0).mp hJ).le
  let T := fun j : ℕ => (2:ℝ)^(j+1)*t0
  have hTpos : ∀ j, 0<T j := by intro j; dsimp [T]; positivity
  have hTlo : ∀ j, t0<T j := by
    intro j
    have hp : (1:ℝ)<2^(j+1) := one_lt_pow₀ (by norm_num) (by omega)
    dsimp [T]
    nlinarith [mul_lt_mul_of_pos_right hp ht0]
  let N := fun j : ℕ => if T j≤2*ν/h then
    (finiteNet n h (T j) ν L s).image (fun y i => (y i:ℝ))
    else ∅
  let P := fun j : ℕ => fun A : SignRows (n-1) n =>
    ∃ v∈N j, (∑ i, (X v (A i))^2)≤(512:ℝ)^2*(n:ℝ)^2
  have hNcard : ∀ j, ((N j).card:ℝ)≤Real.exp (-M*n)*(Cnet/(T j))^n := by
    intro j
    by_cases hj : T j≤2*ν/h
    · have hcard := hcount (T j) (hTlo j) hj
      dsimp [N]
      rw [if_pos hj]
      exact (show (((finiteNet n h (T j) ν L s).image
        (fun y i => (y i:ℝ))).card:ℝ) ≤
          ((finiteNet n h (T j) ν L s).card:ℝ) by exact_mod_cast card_image_le).trans hcard
    · dsimp [N]
      rw [if_neg hj,card_empty,Nat.cast_zero]
      have hpos := hTpos j
      positivity
  have hNsmall : ∀ j, ∀ v∈N j, ∀ a≥h,
      cubeMass (fun b => |X v b|≤a)≤(36*L)*(T j)*a/h := by
    intro j v hv a ha
    by_cases hj : T j≤2*ν/h
    · dsimp [N] at hv
      rw [if_pos hj] at hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      obtain ⟨_,_,hySmall,_⟩ := (mem_filter.mp hy).2
      exact hySmall a ha
    · dsimp [N] at hv
      rw [if_neg hj] at hv
      simp at hv
  have hD : 4≤M-512^2-(144*L*Cnet) := by linarith
  have hconst : 4*(36*L)*Cnet≤Real.exp (144*L*Cnet) := by
    nlinarith [Real.add_one_le_exp (144*L*Cnet)]
  have hnet : rowMass (fun A => ∃ j∈range J,P j A)≤(1/2:ℝ)*(1/4:ℝ)^n := by
    apply dyadic_net_union hn0 J P t0 (M-512^2-(144*L*Cnet)) ht0 htmin hD
    intro j _
    have hh' := fixed_net_exponential hn0 (N j) h (36*L) (T j) 512 Cnet M
      (144*L*Cnet) hh hh2 (by linarith) (hTpos j) hCnet hconst
      (hNcard j) (hNsmall j)
    exact hh'
  have hcover : ∀ A,badKernelNormal ν L t0 s A→normGood 512 A→∃ j∈range J,P j A := by
    intro A hbad hnorm
    obtain ⟨x,hunit,hincomp,hker,hatom⟩ := hbad
    have hspread := incompressible_spread x h ν s hh hν (by simpa using hh2) hincomp
    have hspread' : δ*n ≤ ((univ.filter (fun i => ν/h < |x i|)).card:ℝ) := by
      exact hs.trans (by exact_mod_cast (show s+1≤(univ.filter (fun i => ν/h < |x i|)).card by omega))
    obtain ⟨τ,c,hτ,hτupper,hlarge,hsmall⟩ :=
      finite_scale_bounded x h ν δ L hh hν hδ hδ1 hL hLlarge hh2 hspread'
    have hτ0 : t0<τ := by
      by_contra! hbadτ
      have hab : cubeMass (fun b => X x b=0)≤cubeMass (fun b => |X x b-0|≤τ) := by
        apply cubeMass_mono
        intro b hb
        rw [hb,sub_self,abs_zero]
        exact hτ.le
      have hb := (hab.trans (hsmall τ le_rfl 0)).trans
        (mul_le_mul_of_nonneg_left hbadτ hL.le)
      exact (not_le_of_gt hatom) hb
    obtain ⟨j,hj,hτT,hTτ⟩ := dyadic_cover t0 τ ht0 hτ0 J (hτupper.le.trans hJ')
    have hcap : T j≤2*ν/h := by
      calc
        T j ≤ 2*(ν/h) := by dsimp [T]; linarith
        _ = _ := by ring
    have hTν : T j≤ν/2 := by
      have he : 2*ν/h≤ν/2 := (div_le_iff₀ hh).mpr (by nlinarith [mul_le_mul_of_nonneg_right hh32 hν.le])
      exact hcap.trans he
    have hT1 : T j≤1 := by linarith
    obtain ⟨y,hy,hyerr⟩ := finiteNet_witness x h ν L τ c (T j) s
      (by linarith) hν hL hτ (hTpos j) hτT hTτ hT1 hTν hh2 hunit hspread hlarge hsmall
    let v := fun i => (y i:ℝ)
    have hv : v∈N j := by
      dsimp [N]
      rw [if_pos hcap]
      exact mem_image.mpr ⟨y,hy,rfl⟩
    have he := rounded_energy 512 (h/τ) A x v hnorm hker (by simpa [v,hh2] using hyerr)
    exact ⟨j,hj,v,hv,he⟩
  exact conditional_norm_union J (badKernelNormal ν L t0 s) P 512 hcover
    (prefix_norm_exception n (by omega)) hnet


/-- Polynomial multiple of the atomic sign-cube concentration scale. -/
def targetScale (n D : ℕ) : ℝ := (n:ℝ)^D*(1/2:ℝ)^n

/-- Fully assembled finite prefix probability, conditional only on the
continuous coefficient-box rarity input. The integer-net count is a proved
consequence of that precise continuous input (no additional assumption). -/
theorem prefix_bad_normal_of_rarity (n : ℕ) (hn : 1024≤n)
    (ν δ L B M : ℝ) (s D : ℕ)
    (hν : 0<ν) (hν1 : ν≤1) (hδ : 0<δ) (hδ1 : δ≤1)
    (hs : δ*n≤(s+1:ℕ)) (hL : 0<L) (hL1 : 1≤144*L)
    (hLlarge : 4/(δ*ν)<L) (hB : 0≤B)
    (hBigL : 8*Real.sqrt (2*Real.pi)*Real.exp 18*B≤L)
    (hM : (512:ℝ)^2+144*L*netConst ν+4≤M)
    (hrare : ∀ T, targetScale n D<T → T≤2*ν/Real.sqrt n →
      ∀ q∈(finiteNet n (Real.sqrt n) T ν L s).image (boxIndex (netWidth ν T)),
      Measure.pi (fun i => scaledInterval (ENNReal.ofReal (1/(netWidth ν T:ℝ)))
        (boxLo (netWidth ν T) q i) (boxLo (netWidth ν T) q i+netWidth ν T))
        (boxDensityEvent (netWidth ν T) q (centerSet n T) (Real.sqrt n) (B*T/Real.sqrt n)) ≤
        ENNReal.ofReal (Real.exp (-M*n))) :
    rowMass (badKernelNormal (n:=n) ν L (targetScale n D) s)≤(1/4:ℝ)^n := by
  have hn0 : 0<n := by omega
  have hnpos : (0:ℝ)<n := by exact_mod_cast hn0
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hsqrt : 0<Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hsqrt2 : (Real.sqrt n)^2=n := Real.sq_sqrt hnpos.le
  have hsqrt32 : 32≤Real.sqrt n := by
    have hnR : (1024:ℝ)≤n := by exact_mod_cast hn
    nlinarith
  have ht0 : 0<targetScale n D := by unfold targetScale; positivity
  have htmin : (1/2:ℝ)^n≤targetScale n D := by
    unfold targetScale
    simpa using (mul_le_mul_of_nonneg_right (one_le_pow₀ hn1 (n:=D)) (by positivity : 0≤(1/2:ℝ)^n))
  apply prefix_bad_normal_of_count n hn ν δ L (targetScale n D) (netConst ν) M s
    hν hν1 hδ hδ1 hs hL hL1 hLlarge ht0 htmin (by unfold netConst; positivity) hM
  intro T hTlo hThi
  have hT : 0<T := ht0.trans hTlo
  have hTs : T≤ν/16 := by
    apply hThi.trans
    apply (div_le_iff₀ hsqrt).mpr
    nlinarith [mul_le_mul_of_nonneg_right hsqrt32 hν.le]
  exact finiteNet_cardinality (Real.sqrt n) T ν L B M s hn0 hsqrt hν hν1 hT hTs hL hB hBigL hsqrt2 (hrare T hTlo hThi)

#print axioms prefix_bad_normal_of_rarity

#print axioms prefix_bad_normal_of_count

#print axioms spread_small_window
#print axioms finite_scale_bounded
#print axioms dyadic_cover

end
end Vu.StubbornPrefixAssembly
