import SmartQ4Positive
namespace SmartQ4Envelope
open Lean.Grind SmartQ4 SmartQ4Positive
variable {K X:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
def SupExists (K:Type) [LE K] : Prop :=
  ∀ P:K→Prop, (∃a,P a)→(∃b,∀a,P a→a≤b)→
    ∃s,(∀a,P a→a≤s)∧(∀b,(∀a,P a→a≤b)→s≤b)
variable (m:Raw X K)
noncomputable def rho (z x:X) : K := if m.inside z then m.eps else m.d x z
theorem rho_pos (x z:X)(hx:m.inside x=true):0<rho m z x := rho_positive m x z hx
noncomputable def Objective (h:K)(x y:X):K := m.u y-penalty m h (m.d x y)
def MaxData (h:K) : Prop := ∀x,∃y,∀z,Objective m h x z≤Objective m h x y
noncomputable def env (h:K)(hm:MaxData m h)(x:X):K :=
  Objective m h x (Classical.choose (hm x))
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem env_upper (h:K)(hm:MaxData m h)(x y:X):Objective m h x y≤env m h hm x :=
  Classical.choose_spec (hm x) y
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem env_attain (h:K)(hm:MaxData m h)(x:X):∃y,env m h hm x=Objective m h x y :=
  ⟨Classical.choose (hm x),rfl⟩
theorem env_difference_bound (h:K)(hm:MaxData m h)(x z:X):
    env m h hm z-env m h hm x≤2*m.K1*m.D+m.Kbound*(m.D+2*m.eps):=by
  obtain ⟨y,hy⟩:=env_attain m h hm z
  have hx:=env_upper m h hm x x
  have hp:=m.osc_bound y x
  have hL:=m.Kbound_nonneg
  have hdx:=m.self_dist x
  have hd:=m.nonneg_dist z y
  have hD:=m.diameter z y
  have he:=m.eps_pos
  have hθ:=m.diameter x x
  have h1:=OrderedRing.mul_nonneg hL hd
  have h2:=OrderedRing.mul_nonneg hL m.D_nonneg
  have h3:=OrderedRing.mul_nonneg hL (show 0≤m.eps by grind)
  have h4:=OrderedRing.mul_nonneg hL (show 0≤m.D+2*m.eps by grind)
  unfold Objective at hx hy
  rw[hdx] at hx
  unfold penalty at hx hy
  split at hx <;> split at hy <;> grind
def Score (h:K)(hm:MaxData m h)(pos:Bool)(x:X)(a:K):Prop :=
  ∃z,m.d x z≤m.eps ∧
    a=(if pos then env m h hm z-env m h hm x else env m h hm x-env m h hm z)/rho m z x
theorem score_nonempty (h:K)(hm:MaxData m h)(pos:Bool)(x:X)(hx:m.inside x=true):
    Score m h hm pos x 0:=by
  refine ⟨x,?_,?_⟩
  · rw[m.self_dist];have:=m.eps_pos;grind
  · unfold rho; rw[hx]; cases pos <;> simp <;> grind
theorem score_bounded (h:K)(hm:MaxData m h)(pos:Bool)(x:X)(hx:m.inside x=true)
    (hr:∃r,0<r∧∀z,m.d x z≤m.eps→r≤rho m z x):
    ∃b,∀a,Score m h hm pos x a→a≤b:=by
  obtain ⟨r,hr,hlo⟩:=hr
  let U:K:=2*m.K1*m.D+m.Kbound*(m.D+2*m.eps)
  have hU:0≤U:=by
    have h1:=m.K1_nonneg;have h2:=m.D_nonneg;have h3:=m.Kbound_nonneg;have h4:=m.eps_pos
    have hp:=OrderedRing.mul_nonneg h1 h2
    have hq:=OrderedRing.mul_nonneg h3 (show 0≤m.D+2*m.eps by grind)
    unfold U;grind
  refine ⟨U/r,?_⟩
  intro a ha
  obtain ⟨z,hz,heq⟩:=ha
  have hρ:=rho_pos m x z hx
  have hrr:=hlo z hz
  have h1:=env_difference_bound m h hm x z
  have h2:=env_difference_bound m h hm z x
  have hdiv:(U/r)*r=U:=Field.div_mul_cancel (by grind)
  have hb:0≤U/r:=by
    have hri:0≤r⁻¹:=Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hr)
    have heq:U/r=U*r⁻¹:=by grind
    rw[heq];exact OrderedRing.mul_nonneg hU hri
  have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hrr hb
  have haeq:a*rho m z x=(if pos then env m h hm z-env m h hm x else env m h hm x-env m h hm z):=by
    rw[heq,Field.div_mul_cancel (by grind : rho m z x≠0)]
  by_cases h:a≤U/r
  · exact h
  · have ht:=OrderedRing.mul_lt_mul_of_pos_right (show U/r<a by grind) hρ
    unfold U at hdiv
    cases pos <;> simp at haeq <;> grind
noncomputable def sSlope (sup:SupExists K)(h:K)(hm:MaxData m h)
    (pos:Bool)(lower:∀x,m.inside x=true→∃r,0<r∧∀z,m.d x z≤m.eps→r≤rho m z x)(x:X):K :=
  if hx:m.inside x=true then Classical.choose (sup (Score m h hm pos x)
    ⟨0,score_nonempty m h hm pos x hx⟩
    (score_bounded m h hm pos x hx (lower x hx))) else 0
theorem sSlope_spec (sup:SupExists K)(h:K)(hm:MaxData m h)
    (pos:Bool)(lower:∀x,m.inside x=true→∃r,0<r∧∀z,m.d x z≤m.eps→r≤rho m z x)(x:X)(hx:m.inside x=true):
    (∀a,Score m h hm pos x a→a≤sSlope m sup h hm pos lower x)∧
    (∀b,(∀a,Score m h hm pos x a→a≤b)→sSlope m sup h hm pos lower x≤b):=by
  unfold sSlope;rw[dif_pos hx]
  exact Classical.choose_spec (sup (Score m h hm pos x)
    ⟨0,score_nonempty m h hm pos x hx⟩
    (score_bounded m h hm pos x hx (lower x hx)))
noncomputable def buildEnvelope (sup:SupExists K)(h:K)(hm:MaxData m h)
    (lower:∀x,m.inside x=true→∃r,0<r∧∀z,m.d x z≤m.eps→r≤rho m z x):Envelope m h := by
  let v:=env m h hm
  let p:=sSlope m sup h hm true lower
  let q:=sSlope m sup h hm false lower
  refine ⟨v,p,q,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact env_upper m h hm
  · exact env_attain m h hm
  · intro x hx; exact (sSlope_spec m sup h hm true lower x hx).1 0 (score_nonempty m h hm true x hx)
  · intro x hx; exact (sSlope_spec m sup h hm false lower x hx).1 0 (score_nonempty m h hm false x hx)
  · intro x z hx hz
    have hρ:=rho_pos m x z hx
    have hs:Score m h hm true x ((v z-v x)/rho m z x):=⟨z,hz,by simp [v]⟩
    have hb: (v z-v x)/rho m z x≤p x:=(sSlope_spec m sup h hm true lower x hx).1 _ hs
    have ht:=OrderedRing.mul_le_mul_of_nonneg_right hb (show 0≤rho m z x by grind)
    rw[Field.div_mul_cancel (by grind : rho m z x≠0)] at ht
    exact ht
  · intro x z hx hz
    have hρ:=rho_pos m x z hx
    have hs:Score m h hm false x ((v x-v z)/rho m z x):=⟨z,hz,by simp [v]⟩
    have hb: (v x-v z)/rho m z x≤q x:=(sSlope_spec m sup h hm false lower x hx).1 _ hs
    have ht:=OrderedRing.mul_le_mul_of_nonneg_right hb (show 0≤rho m z x by grind)
    rw[Field.div_mul_cancel (by grind : rho m z x≠0)] at ht
    exact ht
  · intro x hx c hc hb
    apply (sSlope_spec m sup h hm true lower x hx).2 c
    intro a ha; obtain ⟨z,hz,heq⟩:=ha
    have hρ:=rho_pos m x z hx
    have h:=hb z hz
    have haeq:a*rho m z x=v z-v x:=by
      rw[heq];simp;rw[Field.div_mul_cancel (by grind : rho m z x≠0)]
    by_cases hle:a≤c
    · exact hle
    · have ht:=OrderedRing.mul_lt_mul_of_pos_right (show c<a by grind) hρ
      unfold rho at ht haeq
      grind
  · intro x hx c hc hb
    apply (sSlope_spec m sup h hm false lower x hx).2 c
    intro a ha; obtain ⟨z,hz,heq⟩:=ha
    have hρ:=rho_pos m x z hx
    have h:=hb z hz
    have haeq:a*rho m z x=v x-v z:=by
      rw[heq];simp;rw[Field.div_mul_cancel (by grind : rho m z x≠0)]
    by_cases hle:a≤c
    · exact hle
    · have ht:=OrderedRing.mul_lt_mul_of_pos_right (show c<a by grind) hρ
      unfold rho at ht haeq
      grind
theorem actual_positive_bound (sup:SupExists K)(h:K)(hm:MaxData m h)
    (lower:∀x,m.inside x=true→∃r,0<r∧∀z,m.d x z≤m.eps→r≤rho m z x)
    (hh:0<h)(f0 eta G:K)(hf0:0<f0)(heta:0≤eta)(hG:0≤G)
    (hf:∀x,m.inside x=true→f0≤m.f x)
    (hmod:∀x y,m.d x y≤h→m.f x-m.f y≤eta)
    (hboundary:∀x,m.inside x=false→-G≤m.u x∧m.u x≤G)
    (upperOK lowerOK:(X→K)→Prop)(hupper:upperOK (env m h hm))
    (hlower:∀c:K,0<c→lowerOK (scaled m c G))
    (comparison:PositiveComparison m upperOK lowerOK)
    (x y:X)(hxy:m.d x y≤h):
    m.u y-m.u x≤m.Kbound*m.d x y+(eta/f0)*(2*G+m.K1*m.D):=by
  exact local_positive_bound m (buildEnvelope m sup h hm lower) hh f0 eta G hf0 heta hG hf hmod hboundary
    upperOK lowerOK hupper hlower comparison x y hxy
#print axioms SmartQ4Envelope.buildEnvelope
#print axioms SmartQ4Envelope.actual_positive_bound
end SmartQ4Envelope
