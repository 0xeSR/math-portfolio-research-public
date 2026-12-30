import SmartQ4Signed
namespace SmartQ4Positive
open SmartQ4 Lean.Grind
variable {K X:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
variable (m:Raw X K)
theorem coarse_bound_aux (n:Nat)(x y:X)(h:n≥0)(hd:m.d x y≤(n:K)*m.eps):
    m.u y-m.u x≤m.Kbound*(m.d x y+m.eps):=by
  induction n generalizing x y with
  | zero =>
    rw [Semiring.natCast_zero] at hd
    have he:m.d x y=0:=by have:=m.nonneg_dist x y;grind
    have heq:=m.zero_dist x y he
    subst y
    have hp:=OrderedRing.mul_nonneg m.Kbound_nonneg (show 0≤m.d x x+m.eps by have:=m.nonneg_dist x x;have:=m.eps_pos;grind)
    grind
  | succ n ih =>
    have hL:=m.Kbound_nonneg
    have heps:=m.eps_pos
    have he0:0≤m.eps:=by grind
    have hde:=m.diameter x y
    by_cases hx:m.inside x=true
    · by_cases hy:m.inside y=true
      · by_cases hnear:m.d x y≤m.eps
        · have hu:=m.sp_upper x y hx hnear
          simp [hy] at hu
          have hs:=m.slope_plus_bound x hx
          have hh:=OrderedRing.mul_le_mul_of_nonneg_right hs he0
          have hp:=OrderedRing.mul_nonneg hL (m.nonneg_dist x y)
          grind
        · obtain ⟨w,hw,hxw,hwy⟩:=m.project x y hx (by grind)
          have hu:=m.sp_upper x w hx (by grind)
          simp [hw] at hu
          have hs:=m.slope_plus_bound x hx
          have hh:=OrderedRing.mul_le_mul_of_nonneg_right hs he0
          have hrem:m.d w y≤(n:K)*m.eps:=by
            rw [Semiring.natCast_succ] at hd;grind
          have hind:=ih w y (by omega) hrem
          rw [hwy] at hind
          grind
      · have hy0:=Bool.eq_false_iff.mpr hy
        have hb: m.u y-m.u x≤m.K1*m.d x y:=(m.boundary_both x y hy0).2
        have hk:=OrderedRing.mul_le_mul_of_nonneg_right m.Kbound_ge_K1 (m.nonneg_dist x y)
        have hp:=OrderedRing.mul_nonneg hL he0
        grind
    · have hx0:=Bool.eq_false_iff.mpr hx
      have hb: m.u y-m.u x≤m.K1*m.d y x:=(m.boundary_both y x hx0).1
      rw [m.symm_dist y x] at hb
      have hk:=OrderedRing.mul_le_mul_of_nonneg_right m.Kbound_ge_K1 (m.nonneg_dist x y)
      have hp:=OrderedRing.mul_nonneg hL he0
      grind
theorem coarse_bound (x y:X):m.u y-m.u x≤m.Kbound*(m.d x y+m.eps):=by
  obtain ⟨n,hn,_⟩:=m.chainN
  exact coarse_bound_aux m n x y (by omega) (by have:=m.diameter x y;grind)
noncomputable def penalty (h r:K):K:=by classical exact if r≤h then m.Kbound*r else m.Kbound*r+2*m.Kbound*m.eps
structure Envelope (m:Raw X K)(h:K) where
 v : X→K
 p : X→K
 q : X→K
 env_upper : ∀x y,m.u y-penalty m h (m.d x y)≤v x
 env_attain : ∀x,∃y,v x=m.u y-penalty m h (m.d x y)
 p_nonneg : ∀x,m.inside x=true→0≤p x
 q_nonneg : ∀x,m.inside x=true→0≤q x
 p_upper : ∀x z,m.inside x=true→m.d x z≤m.eps→v z-v x≤p x*(if m.inside z then m.eps else m.d x z)
 q_upper : ∀x z,m.inside x=true→m.d x z≤m.eps→v x-v z≤q x*(if m.inside z then m.eps else m.d x z)
 p_least : ∀x,m.inside x=true→∀c,0≤c→(∀z,m.d x z≤m.eps→v z-v x≤c*(if m.inside z then m.eps else m.d x z))→p x≤c
 q_least : ∀x,m.inside x=true→∀c,0≤c→(∀z,m.d x z≤m.eps→v x-v z≤c*(if m.inside z then m.eps else m.d x z))→q x≤c
namespace Envelope
variable {h:K}(a:Envelope m h)
theorem dominates (hh:0<h)(x:X):m.u x≤a.v x:=by
  have he:=a.env_upper x x
  rw [m.self_dist] at he
  unfold penalty at he
  rw [if_pos (by grind : (0:K)≤h)] at he
  grind
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem near_estimate (x y:X)(hxy:m.d x y≤h):m.u y-m.Kbound*m.d x y≤a.v x:=by
  have he:=a.env_upper x y
  unfold penalty at he
  rw [if_pos hxy] at he
  exact he
theorem boundary_equal (hh:0<h)(x:X)(hx:m.inside x=false):a.v x=m.u x:=by
  obtain ⟨y,hy⟩:=a.env_attain x
  have hbd: m.u y-m.u x≤m.K1*m.d y x:=(m.boundary_both y x hx).1
  rw [m.symm_dist y x] at hbd
  have hd:=m.nonneg_dist x y
  have hp:=OrderedRing.mul_le_mul_of_nonneg_right m.Kbound_ge_K1 hd
  have heps:=m.eps_pos
  have hL:=m.Kbound_nonneg
  have hprod:=OrderedRing.mul_nonneg hL (show 0≤m.eps by grind)
  have hdom:=a.dominates m hh x
  unfold penalty at hy
  split at hy <;> grind
theorem nearby_max (hh:0<h)(hL:0<m.Kbound)(x:X)(hx:m.inside x=true):
    ∃y,m.inside y=true∧m.d x y≤h∧a.v x=m.u y-m.Kbound*m.d x y:=by
  obtain ⟨y,hy⟩:=a.env_attain x
  have hdom:=a.dominates m hh x
  have hd:m.d x y≤h:=by
    by_cases he:m.d x y≤h
    · exact he
    · unfold penalty at hy
      rw [if_neg he] at hy
      have hc:=coarse_bound m x y
      have hpos:=OrderedRing.mul_pos hL m.eps_pos
      grind
  have heq:a.v x=m.u y-m.Kbound*m.d x y:=by unfold penalty at hy;rw [if_pos hd] at hy;exact hy
  by_cases hyi:m.inside y=true
  · exact ⟨y,hyi,hd,heq⟩
  · have hy0:=Bool.eq_false_iff.mpr hyi
    have hbd: m.u y-m.u x≤m.K1*m.d x y:=(m.boundary_both x y hy0).2
    have hp:=OrderedRing.mul_le_mul_of_nonneg_right m.Kbound_ge_K1 (m.nonneg_dist x y)
    have hv:a.v x=m.u x:=by grind
    refine ⟨x,hx,?_,?_⟩
    · rw [m.self_dist];grind
    · rw [hv,m.self_dist];grind
theorem project_near (x y z:X)(hx:m.inside x=true)(hyz:m.d y z≤m.eps):
  ∃w,m.d x w≤m.eps∧m.d w z≤m.d x y∧
    ((w=z∧m.d x z≤m.eps)∨(m.inside w=true∧m.d x w=m.eps∧m.d w z=m.d x z-m.eps∧m.eps<m.d x z)):=by
  have ht:=m.tri x y z
  by_cases he:m.d x z≤m.eps
  · refine ⟨z,he,?_,Or.inl ⟨rfl,he⟩⟩
    rw [m.self_dist];exact m.nonneg_dist x y
  · have hfar:m.eps<m.d x z:=by grind
    obtain ⟨w,hw,hxw,hwz⟩:=m.project x z hx hfar
    exact ⟨w,by grind,by grind,Or.inr ⟨hw,hxw,hwz,hfar⟩⟩
theorem sp_envelope (x y:X)(hx:m.inside x=true)(hy:m.inside y=true)(hxy:m.d x y≤h)
    (hv:a.v x=m.u y-m.Kbound*m.d x y):m.sp y≤a.p x:=by
  have hL:=m.Kbound_nonneg
  have hsy0:=m.sp_nonneg y hy
  have hsy:=m.slope_plus_bound y hy
  have hp:=a.p_nonneg x hx
  have heps:=m.eps_pos
  by_cases hsp:0<m.sp y
  · obtain ⟨z,hyz,hz⟩:=m.sp_attain y hy hsp
    obtain ⟨w,hxw,hwz,hcase⟩:=project_near m x y z hx hyz
    have hwn:m.d w z≤h:=by grind
    have hnear:=a.near_estimate m w z hwn
    have hpbound:=a.p_upper x w hx hxw
    have hprod:=OrderedRing.mul_le_mul_of_nonneg_left hwz hL
    have htri:=m.tri x y z
    by_cases hzi:m.inside z=true
    · have hwi:m.inside w=true:=by
        rcases hcase with ⟨he,_⟩|⟨hw,_,_,_⟩
        · rw [he];exact hzi
        · exact hw
      simp [hzi] at hz
      simp [hwi] at hpbound
      by_cases hle:m.sp y≤a.p x
      · exact hle
      · have hlt:=OrderedRing.mul_lt_mul_of_pos_right (show a.p x<m.sp y by grind) heps
        grind
    · have hz0:=Bool.eq_false_iff.mpr hzi
      simp [hz0] at hz
      rcases hcase with ⟨he,hnear'⟩|⟨hwi,hwe,hwze,hfar⟩
      · subst w
        have hzself:=m.self_dist z
        rw [hzself] at hnear
        have hh:m.d x z≠0:=by
          intro he
          have heq:=m.zero_dist x z he
          rw [heq,hz0] at hx;grind
        have hdist:0<m.d x z:=by have:=m.nonneg_dist x z;grind
        simp [hz0] at hpbound
        have hmul:=OrderedRing.mul_le_mul_of_nonneg_left htri hsy0
        have hk:=OrderedRing.mul_le_mul_of_nonneg_right hsy (m.nonneg_dist x y)
        by_cases hle:m.sp y≤a.p x
        · exact hle
        · have hlt:=OrderedRing.mul_lt_mul_of_pos_right (show a.p x<m.sp y by grind) hdist
          grind
      · simp [hwi] at hpbound
        have hmul:=OrderedRing.mul_le_mul_of_nonneg_left (show m.d w z≤m.d x y+m.d y z-m.eps by grind) hL
        have hk:=OrderedRing.mul_le_mul_of_nonneg_right hsy (show 0≤m.eps-m.d y z by grind)
        by_cases hle:m.sp y≤a.p x
        · exact hle
        · have hlt:=OrderedRing.mul_lt_mul_of_pos_right (show a.p x<m.sp y by grind) heps
          grind
  · grind
theorem sm_envelope (x y:X)(hx:m.inside x=true)(hy:m.inside y=true)(hxy:m.d x y≤h)
    (hv:a.v x=m.u y-m.Kbound*m.d x y):a.q x≤m.sm y:=by
  have hL:=m.Kbound_nonneg
  have hsy0:=m.sm_nonneg y hy
  have hsy:=m.slope_minus_bound y hy
  have heps:=m.eps_pos
  apply a.q_least x hx (m.sm y) hsy0
  intro z hxz
  have hyx:m.d y x=m.d x y:=m.symm_dist y x
  obtain ⟨w,hyw,hwz,hcase⟩:=project_near m y x z hy hxz
  rw [hyx] at hwz
  have hzw:m.d z w≤h:=by rw [m.symm_dist z w];grind
  have hnear:=a.near_estimate m z w hzw
  have hybound:=m.sm_upper y w hy hyw
  have hprod:=OrderedRing.mul_le_mul_of_nonneg_left hwz hL
  have htri:=m.tri y x z
  rw [hyx] at htri
  by_cases hzi:m.inside z=true
  · have hwi:m.inside w=true:=by
      rcases hcase with ⟨he,_⟩|⟨hw,_,_,_⟩
      · rw [he];exact hzi
      · exact hw
    simp [hwi] at hybound
    simp [hzi]
    have he:=m.symm_dist z w
    grind
  · have hz0:=Bool.eq_false_iff.mpr hzi
    simp [hz0]
    rcases hcase with ⟨he,hnear'⟩|⟨hwi,hwe,hwze,hfar⟩
    · subst w
      simp [hz0] at hybound
      rw [m.self_dist] at hnear
      have hmul:=OrderedRing.mul_le_mul_of_nonneg_left htri hsy0
      have hk:=OrderedRing.mul_le_mul_of_nonneg_right hsy (m.nonneg_dist x y)
      grind
    · simp [hwi] at hybound
      have hmul:=OrderedRing.mul_le_mul_of_nonneg_left (show m.d z w≤m.d x y+m.d x z-m.eps by rw [m.symm_dist z w];grind) hL
      have hk:=OrderedRing.mul_le_mul_of_nonneg_right hsy (show 0≤m.eps-m.d x z by grind)
      grind
theorem envelope_subsolution (hh:0<h)(hL:0<m.Kbound)(eta:K)
    (hmod:∀x y,m.d x y≤h→m.f x-m.f y≤eta)(x:X)(hx:m.inside x=true):
    a.q x-a.p x≤m.eps*(m.f x+eta):=by
  obtain ⟨y,hy,hxy,hv⟩:=a.nearby_max m hh hL x hx
  have hp:=a.sp_envelope m x y hx hy hxy hv
  have hq:=a.sm_envelope m x y hx hy hxy hv
  have hpy:=m.pde y hy
  have hm:=hmod y x (by rw [m.symm_dist y x];exact hxy)
  have hprod:=OrderedRing.mul_le_mul_of_nonneg_left hm (show 0≤m.eps by have:=m.eps_pos;grind)
  grind
end Envelope
structure Slopes (m:Raw X K)(v p q:X→K):Prop where
 p_nonneg : ∀x,m.inside x=true→0≤p x
 q_nonneg : ∀x,m.inside x=true→0≤q x
 p_upper : ∀x z,m.inside x=true→m.d x z≤m.eps→v z-v x≤p x*(if m.inside z then m.eps else m.d x z)
 q_upper : ∀x z,m.inside x=true→m.d x z≤m.eps→v x-v z≤q x*(if m.inside z then m.eps else m.d x z)
 p_least : ∀x,m.inside x=true→∀c,0≤c→(∀z,m.d x z≤m.eps→v z-v x≤c*(if m.inside z then m.eps else m.d x z))→p x≤c
 q_least : ∀x,m.inside x=true→∀c,0≤c→(∀z,m.d x z≤m.eps→v x-v z≤c*(if m.inside z then m.eps else m.d x z))→q x≤c
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem envelope_slopes {h:K}(a:Envelope m h):Slopes m a.v a.p a.q:=
  ⟨a.p_nonneg,a.q_nonneg,a.p_upper,a.q_upper,a.p_least,a.q_least⟩
def scaled (c G:K)(x:X):K:=c*(m.u x+G)-G
theorem rho_positive (x z:X)(hx:m.inside x=true):0<(if m.inside z then m.eps else m.d x z):=by
  by_cases hz:m.inside z=true
  · simp [hz,m.eps_pos]
  · have hz0:=Bool.eq_false_iff.mpr hz
    have hd0:m.d x z≠0:=by
      intro h
      rw [m.zero_dist x z h,hz0] at hx
      grind
    have hd:0<m.d x z:=by have:=m.nonneg_dist x z;grind
    simp [hz0,hd]
theorem scaled_slopes (c G:K)(hc:0<c):
  Slopes m (scaled m c G) (fun x=>c*m.sp x) (fun x=>c*m.sm x):=by
  have hc0:0≤c:=by grind
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx; exact OrderedRing.mul_nonneg hc0 (m.sp_nonneg x hx)
  · intro x hx; exact OrderedRing.mul_nonneg hc0 (m.sm_nonneg x hx)
  · intro x z hx hnear
    have hu:=m.sp_upper x z hx hnear
    have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hu hc0
    unfold scaled;grind
  · intro x z hx hnear
    have hu:=m.sm_upper x z hx hnear
    have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hu hc0
    unfold scaled;grind
  · intro x hx b hb hbound
    by_cases hsp:0<m.sp x
    · obtain ⟨z,hnear,heq⟩:=m.sp_attain x hx hsp
      have hρ:=rho_positive m x z hx
      have h:=hbound z hnear
      unfold scaled at h
      have hm:=congrArg (c*·) heq
      by_cases hl:c*m.sp x≤b
      · exact hl
      · have hprod:=OrderedRing.mul_lt_mul_of_pos_right (show b<c*m.sp x by grind) hρ
        grind
    · have h0:m.sp x=0:=by have:=m.sp_nonneg x hx;grind
      rw [h0];grind
  · intro x hx b hb hbound
    by_cases hsm:0<m.sm x
    · obtain ⟨z,hnear,heq⟩:=m.sm_attain x hx hsm
      have hρ:=rho_positive m x z hx
      have h:=hbound z hnear
      unfold scaled at h
      have hm:=congrArg (c*·) heq
      by_cases hl:c*m.sm x≤b
      · exact hl
      · have hprod:=OrderedRing.mul_lt_mul_of_pos_right (show b<c*m.sm x by grind) hρ
        grind
    · have h0:m.sm x=0:=by have:=m.sm_nonneg x hx;grind
      rw [h0];grind
/-- Exact positive comparison interface (the cited AS theorem supplies this on the actual domain with semicontinuity). -/
def PositiveComparison (upperOK lowerOK:(X→K)→Prop) : Prop:=
  ∀ (u v p q P Q:X→K),upperOK u→lowerOK v→Slopes m u p q→Slopes m v P Q→
    (∀x,m.inside x=true→0<Q x-P x)→
    (∀x,m.inside x=true→q x-p x≤Q x-P x)→
    (∀x,m.inside x=false→u x≤v x)→∀x,u x≤v x
theorem local_positive_bound {h:K}(a:Envelope m h)
    (hh:0<h)(f0 eta G:K)(hf0:0<f0)(heta:0≤eta)(hG:0≤G)
    (hf:∀x,m.inside x=true→f0≤m.f x)
    (hmod:∀x y,m.d x y≤h→m.f x-m.f y≤eta)
    (hboundary:∀x,m.inside x=false→-G≤m.u x∧m.u x≤G)
    (upperOK lowerOK:(X→K)→Prop)(hupper:upperOK a.v)
    (hlower:∀c:K,0<c→lowerOK (scaled m c G))
    (comparison:PositiveComparison m upperOK lowerOK)
    (x y:X)(hxy:m.d x y≤h):
    m.u y-m.u x≤m.Kbound*m.d x y+(eta/f0)*(2*G+m.K1*m.D):=by
  have hL0:=m.Kbound_nonneg
  have hG0:=OrderedRing.mul_nonneg m.K1_nonneg m.D_nonneg
  have hf0n:f0≠0:=by grind
  have hηeq:(eta/f0)*f0=eta:=Field.div_mul_cancel hf0n
  have hη0:0≤eta/f0:=by
    by_cases h:0≤eta/f0
    · exact h
    · have hp:=OrderedRing.mul_lt_mul_of_pos_right (show eta/f0<0 by grind) hf0
      grind
  by_cases hL:0<m.Kbound
  · let c:=1+eta/f0
    have hc:0<c:=by dsimp [c];grind
    have hsc:=scaled_slopes m c G hc
    have hsq:=a.envelope_subsolution m hh hL eta hmod
    have hsuper:∀z,m.inside z=true→m.eps*(m.f z+eta)≤c*m.sm z-c*m.sp z:=by
      intro z hz
      have hmodf:=OrderedRing.mul_le_mul_of_nonneg_left (hf z hz) hη0
      have hprod:=OrderedRing.mul_le_mul_of_nonneg_left (show m.f z+eta≤c*m.f z by dsimp [c];grind) (show 0≤m.eps by have:=m.eps_pos;grind)
      have hP:=congrArg (c*·) (m.pde z hz)
      grind
    have hsuperpos:∀z,m.inside z=true→0<c*m.sm z-c*m.sp z:=by
      intro z hz
      have hsup:=hsuper z hz
      have hff:=hf z hz
      have hprod:=OrderedRing.mul_pos m.eps_pos (show 0<m.f z+eta by grind)
      grind
    have hbd:∀z,m.inside z=false→a.v z≤scaled m c G z:=by
      intro z hz
      have hv:=a.boundary_equal m hh z hz
      have hg:=(hboundary z hz).1
      have hp:=OrderedRing.mul_nonneg hη0 (show 0≤m.u z+G by grind)
      unfold scaled;dsimp [c];grind
    have hcpr:=comparison a.v (scaled m c G) a.p a.q (fun z=>c*m.sp z) (fun z=>c*m.sm z)
      hupper (hlower c hc) (envelope_slopes m a) hsc hsuperpos (fun z hz=>Std.le_trans (hsq z hz) (hsuper z hz)) hbd x
    have hnear:=a.near_estimate m x y hxy
    obtain ⟨b,hb⟩:=m.boundary_exists
    have hbb:=m.boundary_both x b hb
    have hbG:=(hboundary b hb).2
    have hbdist:=OrderedRing.mul_le_mul_of_nonneg_left (m.diameter x b) m.K1_nonneg
    have hup:m.u x+G≤2*G+m.K1*m.D:=by grind
    have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hup hη0
    unfold scaled at hcpr
    dsimp [c] at hcpr
    grind
  · have hLz:m.Kbound=0:=by grind
    have hcb:=coarse_bound m x y
    rw [hLz] at hcb ⊢
    have hprod:=OrderedRing.mul_nonneg hη0 (show 0≤2*G+m.K1*m.D by grind)
    grind
structure Extrema (m:Raw X K)(x:X) where
 hi : K
 lo : K
 all_inside : ∀z,m.d x z≤m.eps→m.inside z=true
 hi_bound : ∀z,m.d x z≤m.eps→m.u z≤hi
 lo_bound : ∀z,m.d x z≤m.eps→lo≤m.u z
 hi_attain : ∃z,m.d x z≤m.eps∧m.u z=hi
 lo_attain : ∃z,m.d x z≤m.eps∧m.u z=lo
theorem extrema_equation (x:X)(a:Extrema m x):
    m.eps*m.eps*m.f x=2*m.u x-a.hi-a.lo:=by
  have heps:=m.eps_pos
  have he0:0≤m.eps:=by grind
  have hd:m.d x x≤m.eps:=by rw [m.self_dist];grind
  have hx:=a.all_inside x hd
  have hi0:=a.hi_bound x hd
  have lo0:=a.lo_bound x hd
  obtain ⟨z,hz,hzv⟩:=a.hi_attain
  have hp:=m.sp_upper x z hx hz
  simp [a.all_inside z hz] at hp
  rw [hzv] at hp
  have hsp:m.eps*m.sp x=a.hi-m.u x:=by
    by_cases h:0<m.sp x
    · obtain ⟨w,hw,hwv⟩:=m.sp_attain x hx h
      simp [a.all_inside w hw] at hwv
      have hmax:=a.hi_bound w hw
      grind
    · have hh:=m.sp_nonneg x hx
      have hz:m.sp x=0:=by grind
      rw [hz] at hp ⊢
      grind
  obtain ⟨z,hz,hzv⟩:=a.lo_attain
  have hp:=m.sm_upper x z hx hz
  simp [a.all_inside z hz] at hp
  rw [hzv] at hp
  have hsm:m.eps*m.sm x=m.u x-a.lo:=by
    by_cases h:0<m.sm x
    · obtain ⟨w,hw,hwv⟩:=m.sm_attain x hx h
      simp [a.all_inside w hw] at hwv
      have hmin:=a.lo_bound w hw
      grind
    · have hh:=m.sm_nonneg x hx
      have hz:m.sm x=0:=by grind
      rw [hz] at hp ⊢
      grind
  have hP:=congrArg (m.eps*·) (m.pde x hx)
  grind
theorem extrema_compare (x y:X)(a:Extrema m x)(b:Extrema m y)(eta:K)
    (htr:∀z,m.d x z≤m.eps→∃w,m.d y w≤m.eps∧m.u z-m.u w≤eta∧m.u w-m.u z≤eta):
    a.hi-b.hi≤eta ∧ b.lo-a.lo≤eta:=by
  obtain ⟨z,hz,hzv⟩:=a.hi_attain
  obtain ⟨w,hw,h1,h2⟩:=htr z hz
  have hmax:=b.hi_bound w hw
  have hhi:a.hi-b.hi≤eta:=by grind
  obtain ⟨z,hz,hzv⟩:=a.lo_attain
  obtain ⟨w,hw,h1,h2⟩:=htr z hz
  have hmin:=b.lo_bound w hw
  exact ⟨hhi,by grind⟩
/-- The necessity estimate with the actual opposite-ball transport hypotheses. -/
theorem oscillation_necessity (x y:X)(a:Extrema m x)(b:Extrema m y)(eta:K)
    (hxy:m.u x-m.u y≤eta)(hyx:m.u y-m.u x≤eta)
    (htr:∀z,m.d x z≤m.eps→∃w,m.d y w≤m.eps∧m.u z-m.u w≤eta∧m.u w-m.u z≤eta)
    (hrt:∀z,m.d y z≤m.eps→∃w,m.d x w≤m.eps∧m.u z-m.u w≤eta∧m.u w-m.u z≤eta):
    m.eps*m.eps*(m.f x-m.f y)≤4*eta∧m.eps*m.eps*(m.f y-m.f x)≤4*eta:=by
  have hx:=extrema_equation m x a
  have hy:=extrema_equation m y b
  have h1:=extrema_compare m x y a b eta htr
  have h2:=extrema_compare m y x b a eta hrt
  constructor <;> grind
end SmartQ4Positive

#print axioms SmartQ4Positive.Envelope.envelope_subsolution
#print axioms SmartQ4Positive.scaled_slopes
#print axioms SmartQ4Positive.local_positive_bound
#print axioms SmartQ4Positive.oscillation_necessity

