import SmartExpSeries
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace SmartGlobalSpectrum
open Lean.Grind SmartTight SmartSmooth SmartExpCalculus SmartExpMinimal SmartExpSeries
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- The constructed exponential is exactly ANY normalized solution of the
    scalar ODE in the same exact derivative semantics. -/
theorem normalized_exp_unique [CompleteOrder K] (F G : K→K)
    (HF : NormalizedExp F) (HG : NormalizedExp G) : F=G := by
  funext x
  let f:=fun t=>F t*G (-t)
  have hf : ∀ t,HasD f t 0 := by
    intro t
    have h:=d_mul F (fun t=>G (-t)) t (F t) (-G (-t))
      (HF.derivative t) (exp_neg_arg G HG t)
    rw [show F t*G (-t)+(-G (-t))*F t=0 by grind] at h
    exact h
  have he:=zero_derivative_constant f hf x 0
  unfold f at he
  rw [show -(0:K)=0 by grind,HF.atZero,HG.atZero] at he
  have h1 : F x*G (-x)=1 := by grind
  have h2:=exp_reciprocal_from_ode G HG x
  have hm:=congrArg (fun t : K=>t*G x) h1
  grind

theorem constructed_exponential_unique [CompleteOrder K] (F : K→K)
    (HF : NormalizedExp F) : seriesExp (K:=K)=F :=
  normalized_exp_unique seriesExp F constructed_normalized_exp HF

/-- Arbitrary-coordinate, not just leading-coordinate, exact one-eigenspace. -/
theorem gram_one_active {n : Nat} (d v : Vec (K:=K) n)
    (hd : ∀ i,0<d i ∧ d i≤1) :
    gramOp d v=v ↔ ∀ i : Fin n,d i≠1→v i=0 := by
  constructor
  · intro h i hn
    have he:=congrFun h i
    have hs : d i*d i≠1 := fun hh=>hn ((square_one_iff _ (hd i).1 (hd i).2).mp hh)
    unfold gramOp at he
    grind
  · intro h
    funext i
    unfold gramOp
    by_cases hn:d i=1
    · rw [hn]
      grind
    · rw [h i hn]
      grind

def ActiveCoordinate {n : Nat} (x : Vec (K:=K) (n+1)) :=
  {i : Fin (n+1) // i.val=0 ∨ x i≤1/2}

def restrictActive {n : Nat} (x : Vec (K:=K) (n+1)) (v : Vec (K:=K) (n+1)) :
    ActiveCoordinate x→K := fun i=>v i.val

noncomputable def embedActive {n : Nat} (x : Vec (K:=K) (n+1))
    (f : ActiveCoordinate x→K) : Vec (K:=K) (n+1) := by
  classical
  exact fun i=>if h:i.val=0 ∨ x i≤1/2 then f ⟨i,h⟩ else 0

theorem restrict_embed_active {n : Nat} (x : Vec (K:=K) (n+1))
    (f : ActiveCoordinate x→K) : restrictActive x (embedActive x f)=f := by
  classical
  funext i
  rcases i with ⟨i,hi⟩
  simp only [restrictActive,embedActive,dif_pos hi]

theorem embed_active_eigen {n : Nat} (exp : K→K) (H : ExpData exp)
    (x : Vec (K:=K) (n+1)) (f : ActiveCoordinate x→K) :
    gramOp (slope exp x) (embedActive x f)=embedActive x f := by
  classical
  apply (gram_one_active _ _ (slope_pos exp H x)).mpr
  intro i hn
  have ha : ¬(i.val=0 ∨ x i≤1/2) := fun h=>hn ((slope_one exp H x i).mpr h)
  simp only [embedActive,dif_neg ha]

theorem embed_restrict_eigen {n : Nat} (exp : K→K) (H : ExpData exp)
    (x : Vec (K:=K) (n+1)) (v : Vec (K:=K) (n+1))
    (he : gramOp (slope exp x) v=v) :
    embedActive x (restrictActive x v)=v := by
  classical
  funext i
  by_cases h:i.val=0 ∨ x i≤1/2
  · simp only [embedActive,restrictActive,dif_pos h]
  · have hn : slope exp x i≠1 := fun hh=>h ((slope_one exp H x i).mp hh)
    have hz: v i=0 := (gram_one_active _ _ (slope_pos exp H x)).mp he i hn
    simp only [embedActive,dif_neg h,hz]

theorem embed_active_add {n : Nat} (x : Vec (K:=K) (n+1))
    (f g : ActiveCoordinate x→K) :
    embedActive x (fun i=>f i+g i)=fun i=>embedActive x f i+embedActive x g i := by
  classical
  funext i
  by_cases h:i.val=0 ∨ x i≤1/2
  · simp only [embedActive,dif_pos h]
  · simp only [embedActive,dif_neg h]
    grind

theorem embed_active_scale {n : Nat} (x : Vec (K:=K) (n+1))
    (f : ActiveCoordinate x→K) (r : K) :
    embedActive x (fun i=>r*f i)=fun i=>r*embedActive x f i := by
  classical
  funext i
  by_cases h:i.val=0 ∨ x i≤1/2
  · simp only [embedActive,dif_pos h]
  · simp only [embedActive,dif_neg h]
    grind

/-- Global largest eigenvalue 1 and exact coordinate model of its whole
    eigenspace at EVERY point of the constructed actual map. The active
    index subtype is exactly first coordinate plus x_i≤1/2. -/
theorem global_constructed_spectrum [CompleteOrder K] {n : Nat}
    (x : Vec (K:=K) (n+1)) :
    let exp:=seriesExp (K:=K)
    (∀ i,slope exp x i=1↔i.val=0∨x i≤1/2)∧
    (∀ lam : K,∀ v:Vec (K:=K) (n+1),(∃ i,v i≠0)→
      (∀ i,gramOp (slope exp x) v i=lam*v i)→lam≤1)∧
    (∃v:Vec (K:=K) (n+1),(∃ i,v i≠0)∧gramOp (slope exp x) v=v)∧
    (∀ f:ActiveCoordinate x→K,gramOp (slope exp x) (embedActive x f)=embedActive x f)∧
    (∀ f:ActiveCoordinate x→K,restrictActive x (embedActive x f)=f)∧
    (∀ v:Vec (K:=K) (n+1),gramOp (slope exp x) v=v→embedActive x (restrictActive x v)=v) := by
  let exp:=seriesExp (K:=K)
  have H : ExpData exp := expData_from_basic exp (basicExp_from_normalized exp constructed_normalized_exp)
  change (∀ i,slope exp x i=1↔i.val=0∨x i≤1/2)∧_
  refine ⟨slope_one exp H x,?_,?_,embed_active_eigen exp H x,restrict_embed_active x,embed_restrict_eigen exp H x⟩
  · intro lam v hn he
    exact gram_eigen_le _ v lam (slope_pos exp H x) hn he
  · let v:Vec (K:=K) (n+1):=axis 0 1
    refine ⟨v,⟨0,by simp [v,axis];grind⟩,?_⟩
    apply (gram_one_active _ _ (slope_pos exp H x)).mpr
    intro i hn
    have hne:i≠0 := by
      intro he
      rw [he] at hn
      exact hn ((slope_one exp H x 0).mpr (Or.inl rfl))
    simp [v,axis,hne]

#print axioms normalized_exp_unique
#print axioms constructed_exponential_unique
#print axioms global_constructed_spectrum
end
end SmartGlobalSpectrum
