import Mathlib.Tactic
open Set Finset
namespace FFCProj
noncomputable section
private def upd {d:ℕ} (x:Fin d→ℝ) (i j:Fin d) (u v:ℝ) :=
   Function.update (Function.update x i u) j v

private theorem sum_update_calc {d:ℕ} (x:Fin d→ℝ)(i:Fin d)(u:ℝ)(f:ℝ→ℝ) :
    (∑ a,f ((Function.update x i u) a))=(∑ a,f (x a))-f (x i)+f u := by
  classical
  have he : (fun a => f ((Function.update x i u) a)) = Function.update (fun a=>f (x a)) i (f u) := by
    funext a
    by_cases ha:a=i
    · subst a; simp
    · simp only [Function.update_of_ne ha]
  rw [he,sum_update_of_mem (mem_univ _),sdiff_singleton_eq_erase]
  have hp := sum_erase_add (univ:Finset (Fin d)) (fun a=>f (x a)) (mem_univ i)
  linarith

private theorem sum_upd {d:ℕ} (x:Fin d→ℝ) {i j:Fin d} (hij:i≠j) (u v:ℝ) (f:ℝ→ℝ):
    (∑ a,f (upd x i j u v a))=(∑ a,f (x a))-f (x i)-f (x j)+f u+f v := by
  unfold upd
  rw [sum_update_calc,sum_update_calc,Function.update_of_ne hij.symm]
  ring

def Simplex {d:ℕ} (c:ℝ) : Set (Fin d→ℝ) :=
  Set.Icc (fun _=>0) (fun _=>c) ∩ {x | ∑ i,x i=c}

/-- Structural property of symmetric multiaffine polynomials, exposed here
as the pairwise restriction that must later be proved for the source kernel. -/
def PairAffine {d:ℕ} (F:(Fin d→ℝ)→ℝ) : Prop := ∀ x i j, i≠j → ∃ A B : ℝ,
  ∀ u v : ℝ,u+v=x i+x j → F (upd x i j u v) = A + B*(u*v)

/-- The least value on a simplex is attained with all nonzero coordinates equal. -/
theorem simplex_min_sparse {d:ℕ} {c:ℝ} (s0:Fin d→ℝ) (hs0:s0∈Simplex c)
    (F:(Fin d→ℝ)→ℝ) (hc:Continuous F) (ha:PairAffine F) :
  ∃ x∈Simplex c,F x≤F s0 ∧ ∀ i j,0<x i → 0<x j → x i=x j := by
  have hK : IsCompact (Simplex (d:=d) c) := by
    apply isCompact_Icc.inter_right
    exact isClosed_eq (by fun_prop) continuous_const
  obtain ⟨y,hy,hmin⟩ := hK.exists_isMinOn ⟨s0,hs0⟩ hc.continuousOn
  let T := Simplex (d:=d) c ∩ {x | F x=F y}
  have hT : IsCompact T := hK.inter_right (isClosed_eq hc continuous_const)
  let N := fun x : Fin d→ℝ => ∑ a,(x a)^2
  obtain ⟨x,hx,hmax⟩ := hT.exists_isMaxOn ⟨y,hy,rfl⟩ (f:=N) (by dsimp [N];fun_prop)
  obtain ⟨hxS,hFx⟩ := hx
  change F x=F y at hFx
  refine ⟨x,hxS,hFx.trans_le (hmin hs0),?_⟩
  intro i j hi hj
  by_contra hne
  have hij : i≠j := fun he => hne (congrArg x he)
  let u := x i; let v := x j
  have hsumij : u+v≤c := by
    have hsub : ({i,j}:Finset (Fin d)) ⊆ univ := subset_univ _
    have h := sum_le_sum_of_subset_of_nonneg (f:=x) hsub (fun a _ _ => hxS.1.1 a)
    simp [hij] at h
    exact h.trans_eq hxS.2
  have update_feas (e f:ℝ) (he:0≤e) (hf:0≤f) (hef:e+f=u+v) : upd x i j e f ∈ Simplex c := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a
      by_cases h1:a=j
      · subst a; exact (by simpa [upd] using hf)
      by_cases h2:a=i
      · subst a; simpa [upd,Function.update_of_ne hij] using he
      · simpa [upd,Function.update_of_ne h1,Function.update_of_ne h2] using hxS.1.1 a
    · intro a
      have hc1 : e≤c := by linarith
      have hc2 : f≤c := by linarith
      by_cases h1:a=j
      · subst a; simpa [upd] using hc2
      by_cases h2:a=i
      · subst a; simpa [upd,Function.update_of_ne hij] using hc1
      · simpa [upd,Function.update_of_ne h1,Function.update_of_ne h2] using hxS.1.2 a
    · have h := sum_upd x hij e f id
      simp only [id_eq] at h
      change (∑a,upd x i j e f a)=c
      dsimp [u,v] at hef
      have hxsum : ∑ a,x a=c := hxS.2
      linarith only [h,hef,hxsum]
  obtain ⟨A,B,hpair⟩ := ha x i j hij
  have id_up : upd x i j u v=x := by funext a; simp [upd,u,v]
  have orig := hpair u v rfl; rw [id_up] at orig
  let z := upd x i j (u+v) 0
  let t := (u+v)/2
  have hz : z∈Simplex c := update_feas _ _ (by dsimp [u,v];linarith) le_rfl (by ring)
  have ht : 0≤t := by dsimp [t,u,v];linarith
  have ht2 : t+t=u+v := by dsimp [t];ring
  have het := hpair t t ht2
  have hez := hpair (u+v) 0 (by ring)
  change F z=_ at hez
  have hzmin := hmin hz
  have htmin := hmin (update_feas t t ht ht ht2)
  change F y≤F z at hzmin
  change F y≤F (upd x i j t t) at htmin
  have huv : 0<u*v := mul_pos hi hj
  have huv' : u*v<t*t := by
    have hh := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    dsimp [u,v,t] at *; nlinarith only [hh]
  have hB : B=0 := by
    rcases lt_trichotomy B 0 with neg|eq|pos
    · have b := mul_lt_mul_of_neg_left huv' neg; linarith
    · exact eq
    · have b := mul_pos pos huv; linarith
  have hzEq : F z=F y := by rw [hB] at hez orig; linarith
  have hmx := hmax (show z∈T from ⟨hz,hzEq⟩)
  have normz := sum_upd x hij (u+v) 0 (fun a=>a^2)
  change N z≤N x at hmx
  dsimp [N,z] at hmx
  dsimp [u,v] at normz huv
  nlinarith only [hmx,normz,huv]

#print axioms simplex_min_sparse
end
end FFCProj
