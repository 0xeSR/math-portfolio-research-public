import TugGeometry
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
namespace R176TugModulus
open Lean.Grind SmartTight R176TugGeometry
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable [CompleteOrder K]
variable {n : Nat}

def IsSup (P : K→Prop) (s : K) : Prop :=
  (∀a,P a→a≤s)∧∀b,(∀a,P a→a≤b)→s≤b

theorem sup_unique (P : K→Prop) (a b : K) (ha:IsSup P a) (hb:IsSup P b) : a=b := by
  have h1:=ha.2 b hb.1
  have h2:=hb.2 a ha.1
  grind

theorem dist_zero_eq {n : Nat} (x y : Vec (K:=K) n) (h:dist x y=0) : x=y := by
  have hs:=(dist_spec x y).2
  rw [h] at hs
  have hz:distSq x y=0:=by grind
  funext i
  have hh:=coord_sq_le x y i
  rw [hz] at hh
  have h1:=sq_le_sign (x i-y i) 0 (by grind) (by grind)
  have h2:=sq_le_sign (-(x i-y i)) 0 (by grind) (by grind)
  grind

/-- Literal boundary-biased rho: interior-interior denominator is
    max(step size, distance), and boundary denominator is actual distance. -/
noncomputable def rho (O : Vec (K:=K) n→Prop) (eps : K)
    (x z : Vec (K:=K) n) : K := by
  classical
  exact if O x ∧ O z then (if dist x z≤eps then eps else dist x z) else dist x z

theorem rho_interior_step (O : Vec (K:=K) n→Prop) (eps : K)
    (x z : Vec (K:=K) n) (hx:O x) (hz:O z) (hd:dist x z≤eps) :
    rho O eps x z=eps := by
  classical
  simp [rho,hx,hz,hd]

theorem rho_positive (O : Vec (K:=K) n→Prop) (eps : K) (heps:0<eps)
    (x z : Vec (K:=K) n) (hx:O x) : 0<rho O eps x z := by
  classical
  by_cases hz:O z
  · by_cases hd:dist x z≤eps
    · rw [rho_interior_step O eps x z hx hz hd]
      exact heps
    · simp [rho,hx,hz,hd]
      grind
  · have hn:dist x z≠0:=by intro he;have hh:=dist_zero_eq x z he;rw [←hh] at hz;exact hz hx
    have hp:= (dist_spec x z).1
    simp [rho,hx,hz]
    grind

def BallValue (O : Vec (K:=K) n→Prop) (eps : K)
    (u : Vec (K:=K) n→K) (x : Vec (K:=K) n) (a : K) : Prop :=
  ∃z,closure O z∧dist x z≤eps∧a=u z

def PlusScore (O : Vec (K:=K) n→Prop) (eps : K)
    (u : Vec (K:=K) n→K) (x : Vec (K:=K) n) (a : K) : Prop :=
  ∃z,closure O z∧dist x z≤eps∧a=(u z-u x)/rho O eps x z

def MinusScore (O : Vec (K:=K) n→Prop) (eps : K)
    (u : Vec (K:=K) n→K) (x : Vec (K:=K) n) (a : K) : Prop :=
  ∃z,closure O z∧dist x z≤eps∧a=(u x-u z)/rho O eps x z

/-- Exact finite-difference equation in terms of the actual score suprema,
    with no assumed extrema attainment. -/
def GameEquation (O : Vec (K:=K) n→Prop) (eps : K)
    (u f : Vec (K:=K) n→K) : Prop :=
  ∀x,O x→∃sp sm : K,IsSup (PlusScore O eps u x) sp∧
    IsSup (MinusScore O eps u x) sm∧sm-sp=eps*f x

def Modulus (O : Vec (K:=K) n→Prop) (u : Vec (K:=K) n→K) (ω : K→K) : Prop :=
  ∀x y,closure O x→closure O y→u x-u y≤ω (dist x y)

def Nondecreasing (ω : K→K) : Prop := ∀a b,a≤b→ω a≤ω b

theorem modulus_neg (O : Vec (K:=K) n→Prop) (u : Vec (K:=K) n→K) (ω : K→K)
    (hm:Modulus O u ω) : Modulus O (fun x=>-u x) ω := by
  intro x y hx hy
  have hh:=hm y x hy hx
  rw [dist_symm y x] at hh
  grind

/-- Value supremum exists directly from a modulus and bounded step ball:
    no Euclidean compactness or maximum theorem required. -/
theorem ball_sup_exists (O : Vec (K:=K) n→Prop) (eps : K) (heps:0≤eps)
    (u : Vec (K:=K) n→K) (ω : K→K) (hm:Modulus O u ω) (hmono:Nondecreasing ω)
    (x : Vec (K:=K) n) (hx:closure O x) :
    ∃M,IsSup (BallValue O eps u x) M := by
  have hnonempty:∃a,BallValue O eps u x a:=⟨u x,x,hx,by rw [dist_same];exact heps,rfl⟩
  have hb:∃b:K,∀a,BallValue O eps u x a→a≤b:=by
    refine ⟨u x+ω eps,?_⟩
    intro a ha
    obtain ⟨z,hz,hd,he⟩:=ha
    have h:=hm z x hz hx
    rw [dist_symm z x] at h
    have hh:=hmono _ _ hd
    grind
  exact CompleteOrder.supremum (BallValue O eps u x) hnonempty hb

def affineImage (P : K→Prop) (c eps : K) (a : K) : Prop :=
  ∃b,P b∧a=(b+c)/eps

theorem affine_sup (P : K→Prop) (s c eps : K) (hs:IsSup P s) (heps:0<eps) :
    IsSup (affineImage P c eps) ((s+c)/eps) := by
  have hi:=positive_inv eps heps
  constructor
  · intro a ha
    obtain ⟨b,hb,he⟩:=ha
    have hh:=hs.1 b hb
    have hm:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:b+c≤s+c) (by grind:0≤eps⁻¹)
    grind
  · intro a ha
    have hUpper:∀b,P b→b≤a*eps-c:=by
      intro b hb
      have hh:=ha ((b+c)/eps) ⟨b,hb,rfl⟩
      have hm:=OrderedRing.mul_le_mul_of_nonneg_right hh (by grind:0≤eps)
      have he:((b+c)/eps)*eps=b+c:=by grind
      rw [he] at hm
      grind
    have hh:=hs.2 _ hUpper
    have hm:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:s+c≤a*eps) (by grind:0≤eps⁻¹)
    have he:a*eps*eps⁻¹=a:=by grind
    rw [he] at hm
    rw [show (s+c)/eps=(s+c)*eps⁻¹ by grind]
    exact hm

theorem sup_congr (P Q : K→Prop) (s:K) (h:∀a,P a↔Q a) (hs:IsSup P s) : IsSup Q s := by
  refine ⟨fun a ha=>hs.1 a ((h a).mpr ha),?_⟩
  intro b hb
  exact hs.2 b (fun a ha=>hb a ((h a).mp ha))

/-- On a genuinely interior full ball, the actual game score sets are
    affine images of the actual value sets. -/
theorem plus_score_affine (O : Vec (K:=K) n→Prop) (eps : K)
    (u : Vec (K:=K) n→K) (x : Vec (K:=K) n) (hx:O x)
    (full:∀z,dist x z≤eps→O z) (a : K) :
    affineImage (BallValue O eps u x) (-u x) eps a↔PlusScore O eps u x a := by
  constructor
  · rintro ⟨b,⟨z,hz,hd,hb⟩,ha⟩
    refine ⟨z,hz,hd,?_⟩
    rw [rho_interior_step O eps x z hx (full z hd) hd]
    grind
  · rintro ⟨z,hz,hd,ha⟩
    refine ⟨u z,⟨z,hz,hd,rfl⟩,?_⟩
    rw [rho_interior_step O eps x z hx (full z hd) hd] at ha
    grind

theorem minus_score_affine (O : Vec (K:=K) n→Prop) (eps : K)
    (u : Vec (K:=K) n→K) (x : Vec (K:=K) n) (hx:O x)
    (full:∀z,dist x z≤eps→O z) (a : K) :
    affineImage (BallValue O eps (fun z=>-u z) x) (u x) eps a↔MinusScore O eps u x a := by
  constructor
  · rintro ⟨b,⟨z,hz,hd,hb⟩,ha⟩
    refine ⟨z,hz,hd,?_⟩
    rw [rho_interior_step O eps x z hx (full z hd) hd]
    grind
  · rintro ⟨z,hz,hd,ha⟩
    refine ⟨-u z,⟨z,hz,hd,rfl⟩,?_⟩
    rw [rho_interior_step O eps x z hx (full z hd) hd] at ha
    grind

/-- Exact interior central difference: N is the supremum of -u, i.e.
    negative infimum, so no max/min attainment is needed. -/
theorem interior_equation (O : Vec (K:=K) n→Prop) (eps : K) (heps:0<eps)
    (u f : Vec (K:=K) n→K) (heq:GameEquation O eps u f)
    (x : Vec (K:=K) n) (hx:O x) (full:∀z,dist x z≤eps→O z)
    (M N : K) (hM:IsSup (BallValue O eps u x) M)
    (hN:IsSup (BallValue O eps (fun z=>-u z) x) N) :
    eps*eps*f x=2*u x-M+N := by
  obtain ⟨sp,sm,hsp,hsm,hpde⟩:=heq x hx
  have hp:=affine_sup (BallValue O eps u x) M (-u x) eps hM heps
  have hm:=affine_sup (BallValue O eps (fun z=>-u z) x) N (u x) eps hN heps
  have hp':IsSup (PlusScore O eps u x) ((M-u x)/eps) := by
    have hh:=sup_congr _ _ _ (plus_score_affine O eps u x hx full) hp
    have he:(M+(-u x))/eps=(M-u x)/eps:=by grind
    rw [he] at hh
    exact hh
  have hm':IsSup (MinusScore O eps u x) ((u x+N)/eps) := by
    have hh:=sup_congr _ _ _ (minus_score_affine O eps u x hx full) hm
    have he:(N+u x)/eps=(u x+N)/eps:=by grind
    rw [he] at hh
    exact hh
  have hP:=sup_unique _ _ _ hsp hp'
  have hQ:=sup_unique _ _ _ hsm hm'
  rw [hP,hQ] at hpde
  have hmul:=congrArg (fun z:K=>eps*z) hpde
  grind

/-- Opposite-ball transport is derived from actual coordinate translation,
    so the sup comparison is unconditional once the two full balls exist. -/
theorem ball_sup_compare (O : Vec (K:=K) n→Prop) (eps : K)
    (u : Vec (K:=K) n→K) (ω : K→K) (hm:Modulus O u ω)
    (x y : Vec (K:=K) n) (fullY:∀z,dist y z≤eps→O z)
    (Mx My : K) (hMx:IsSup (BallValue O eps u x) Mx)
    (hMy:IsSup (BallValue O eps u y) My) :
    Mx-My≤ω (dist x y) := by
  have hh:=hMx.2 (My+ω (dist x y)) (by
    intro a ha
    obtain ⟨z,hz,hd,he⟩:=ha
    let w:=translate x y z
    have hdist:=translate_ball_dist x y z
    have hw:dist y w≤eps:=by change dist y (translate x y z)≤eps;rw [hdist.1];exact hd
    have hwC:=inside_closure O w (fullY w hw)
    have hbound:=hMy.1 (u w) ⟨w,hwC,hw,rfl⟩
    have hmod:=hm z w hz hwC
    change u z-u w≤ω (dist z (translate x y z)) at hmod
    rw [hdist.2] at hmod
    grind)
  grind

/-- Principal payoff-modulus converse for the actual boundary-biased game
    on finite-dimensional Euclidean coordinates over any complete ordered
    field. All translated-ball, supremum and boundary-clearance hypotheses
    have been discharged from their exact geometric definitions. -/
theorem actual_payoff_modulus_converse (O : Vec (K:=K) n→Prop)
    (hOpen:IsOpenDomain O) (eps : K) (heps:0<eps)
    (u f : Vec (K:=K) n→K) (ω : K→K)
    (hEq:GameEquation O eps u f) (hMod:Modulus O u ω) (hMono:Nondecreasing ω)
    (x y : Vec (K:=K) n) (hx:O x) (hy:O y)
    (hFarX:∀b,boundary O b→eps<dist x b)
    (hFarY:∀b,boundary O b→eps<dist y b) :
    eps*eps*(f x-f y)≤4*ω (dist x y) ∧
    eps*eps*(f y-f x)≤4*ω (dist x y) := by
  have fullX:=full_ball_from_boundary_clearance O hOpen x hx eps hFarX
  have fullY:=full_ball_from_boundary_clearance O hOpen y hy eps hFarY
  have hxC:=inside_closure O x hx
  have hyC:=inside_closure O y hy
  obtain ⟨Mx,hMx⟩:=ball_sup_exists O eps (by grind) u ω hMod hMono x hxC
  obtain ⟨My,hMy⟩:=ball_sup_exists O eps (by grind) u ω hMod hMono y hyC
  have hNeg:=modulus_neg O u ω hMod
  obtain ⟨Nx,hNx⟩:=ball_sup_exists O eps (by grind) (fun z=>-u z) ω hNeg hMono x hxC
  obtain ⟨Ny,hNy⟩:=ball_sup_exists O eps (by grind) (fun z=>-u z) ω hNeg hMono y hyC
  have hEx:=interior_equation O eps heps u f hEq x hx fullX Mx Nx hMx hNx
  have hEy:=interior_equation O eps heps u f hEq y hy fullY My Ny hMy hNy
  have hUxy:=hMod x y hxC hyC
  have hUyx:=hMod y x hyC hxC
  have hMxy:=ball_sup_compare O eps u ω hMod x y fullY Mx My hMx hMy
  have hMyx:=ball_sup_compare O eps u ω hMod y x fullX My Mx hMy hMx
  have hNxy:=ball_sup_compare O eps (fun z=>-u z) ω hNeg x y fullY Nx Ny hNx hNy
  have hNyx:=ball_sup_compare O eps (fun z=>-u z) ω hNeg y x fullX Ny Nx hNy hNx
  rw [dist_symm y x] at hUyx hMyx hNyx
  constructor <;> grind

/-- Direct obstruction to a proposed all-scale modulus when the payoff
    differs by one at two boundary-clear interior points. -/
theorem payoff_jump_excludes_modulus (O : Vec (K:=K) n→Prop)
    (hOpen:IsOpenDomain O) (eps : K) (heps:0<eps)
    (u f : Vec (K:=K) n→K) (ω : K→K)
    (hEq:GameEquation O eps u f) (hMono:Nondecreasing ω)
    (x y : Vec (K:=K) n) (hx:O x) (hy:O y)
    (hFarX:∀b,boundary O b→eps<dist x b)
    (hFarY:∀b,boundary O b→eps<dist y b)
    (jump:f x-f y=1) (tooSmall:4*ω (dist x y)<eps*eps) :
    ¬Modulus O u ω := by
  intro hMod
  have h:=actual_payoff_modulus_converse O hOpen eps heps u f ω hEq hMod hMono
    x y hx hy hFarX hFarY
  have hh:=h.1
  rw [jump] at hh
  grind

#print axioms ball_sup_exists
#print axioms interior_equation
#print axioms ball_sup_compare
#print axioms actual_payoff_modulus_converse
#print axioms payoff_jump_excludes_modulus
end
end R176TugModulus
