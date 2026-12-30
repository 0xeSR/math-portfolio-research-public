import Std
namespace SmartQ4
open Lean.Grind
variable {K X:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
structure Model (X K:Type) [Field K] [LE K] [LT K] where
 d : X→X→K
 inside : X→Bool
 u : X→K
 f : X→K
 sp : X→K
 sm : X→K
 D : K
 eps : K
 L : K
 h : K
 omega : K
 M : K
 B : K
 self_dist : ∀x,d x x=0
 nonneg_dist : ∀x y,0≤d x y
 symm_dist : ∀x y,d x y=d y x
 zero_dist : ∀x y,d x y=0→x=y
 tri : ∀x y z,d x z≤d x y+d y z
 eps_pos : 0<eps
 h_pos : 0<h
 h_lt : h<eps
 eps_le_D : eps≤D
 L_pos : 0≤L
 omega_pos : 0≤omega
 M_pos : 0≤M
 B_pos : 0≤B
 boundary : ∀x y,inside y=false→(u x-u y≤L*d x y∧u y-u x≤L*d x y)
 sp_bound : ∀x,inside x=true→0≤sp x∧sp x≤L
 sm_bound : ∀x,inside x=true→0≤sm x∧sm x≤L
 sp_upper : ∀x y,inside x=true→d x y≤eps→u y-u x≤sp x*(if inside y then eps else d x y)
 sm_upper : ∀x y,inside x=true→d x y≤eps→u x-u y≤sm x*(if inside y then eps else d x y)
 sp_attain : ∀x,inside x=true→0<sp x→∃y,d x y≤eps∧u y-u x=sp x*(if inside y then eps else d x y)
 sm_attain : ∀x,inside x=true→0<sm x→∃y,d x y≤eps∧u x-u y=sm x*(if inside y then eps else d x y)
 pde : ∀x,inside x=true→sm x-sp x=eps*f x
 f_mod : ∀x y,d x y≤h→f x-f y≤omega
 maxgap : ∀x y,d x y≤h→u x-u y≤M
 maxattain : ∃x y,d x y≤h∧u x-u y=M
 osc : ∀x y,u x-u y≤B
 project : ∀y z,inside y=true→eps<d y z→
    ∃w,inside w=true∧d y w=eps∧d w z=d y z-eps
namespace Model
variable (m:Model X K)
def E : K:=m.L*m.h+m.D*m.D*m.omega
theorem E_ge_Lh : m.L*m.h≤m.E:=by
  have hD:0≤m.D:=by have:=m.eps_pos;have:=m.eps_le_D;grind
  have hp:=OrderedRing.mul_nonneg hD hD
  have hq:=OrderedRing.mul_nonneg hp m.omega_pos
  unfold E;grind
theorem E_nonneg : 0≤m.E:=by
  have hp:=OrderedRing.mul_nonneg m.L_pos (show 0≤m.h by have:=m.h_pos;grind)
  have hq:=E_ge_Lh m
  grind
theorem projection (x y z:X)(hy:m.inside y=true)(hxy:m.d x y≤m.h)(hxz:m.d x z≤m.eps):
    ∃w,m.d y w≤m.eps∧m.d w z≤m.h ∧
      ((w=z∧m.d y z≤m.eps)∨(m.inside w=true∧m.d y w=m.eps∧m.eps<m.d y z)):=by
  have ht:=m.tri y x z
  rw [m.symm_dist y x] at ht
  by_cases h:m.d y z≤m.eps
  · have hz:m.d z z=0:=by
        exact m.self_dist z
    exact ⟨z,h,by rw [hz];have:=m.h_pos;grind,Or.inl ⟨rfl,h⟩⟩
  · have hlt:m.eps<m.d y z:=by grind
    obtain ⟨w,hw,h1,h2⟩:=m.project y z hy hlt
    exact ⟨w,by grind,by grind,Or.inr ⟨hw,h1,hlt⟩⟩
theorem inner_pair (x y:X)(e:K)(he:0≤e)(_hM:8*m.L*m.h<m.M)(hsmall:e+m.E<3*m.M/16)
    (hxy:m.d x y≤m.h)(hgap:m.M-e≤m.u x-m.u y):m.inside x=true∧m.inside y=true:=by
  have hEh:=m.E_ge_Lh
  have hE0:=m.E_nonneg
  have hd:=m.nonneg_dist x y
  have hL:=m.L_pos
  have hprod:=OrderedRing.mul_le_mul_of_nonneg_left hxy hL
  constructor
  · by_cases hx:m.inside x=true
    · exact hx
    · have hx0:=Bool.eq_false_iff.mpr hx
      have hh: m.u x-m.u y≤m.L*m.d y x:=(m.boundary y x hx0).2
      rw [m.symm_dist y x] at hh
      grind
  · by_cases hy:m.inside y=true
    · exact hy
    · have hy0:=Bool.eq_false_iff.mpr hy
      have hh: m.u x-m.u y≤m.L*m.d x y:=(m.boundary x y hy0).1
      grind
theorem sp_transfer (x y:X)(e:K)(he:0≤e)(hM:8*m.L*m.h<m.M)(hsmall:e+m.E<3*m.M/16)
    (hxy:m.d x y≤m.h)(hgap:m.M-e≤m.u x-m.u y):
    m.eps*m.sp x≤m.eps*m.sp y+e+m.L*m.h:=by
  obtain ⟨hx,hy⟩:=m.inner_pair x y e he hM hsmall hxy hgap
  obtain ⟨hsx,hsk⟩:=m.sp_bound x hx
  obtain ⟨hsy,hsyk⟩:=m.sp_bound y hy
  have hEh:=m.E_ge_Lh
  have hE0:=m.E_nonneg
  have hL:=m.L_pos
  have hh:=m.h_pos
  have heps:=m.eps_pos
  have hLh:=OrderedRing.mul_nonneg hL (show 0≤m.h by grind)
  by_cases hsp:0<m.sp x
  · obtain ⟨z,hxz,hz⟩:=m.sp_attain x hx hsp
    obtain ⟨w,hyw,hwz,hcase⟩:=m.projection x y z hy hxy hxz
    have hzw:m.d z w≤m.h:=by rw [m.symm_dist z w];exact hwz
    have hmax:=m.maxgap z w hzw
    have hgain:m.u z-m.u x-e≤m.u w-m.u y:=by grind
    have hybound:=m.sp_upper y w hy hyw
    have hst:=OrderedRing.mul_le_mul_of_nonneg_right hsk (show 0≤m.h by grind)
    have htri:=m.tri y x z
    rw [m.symm_dist y x] at htri
    by_cases hzi:m.inside z=true
    · have hwi:m.inside w=true:=by
        rcases hcase with ⟨rfl,_⟩|⟨hw,_,_⟩
        · exact hzi
        · exact hw
      simp [hzi] at hz
      simp [hwi] at hybound
      grind
    · have hz0:=Bool.eq_false_iff.mpr hzi
      rw [hz0] at hz
      simp at hz
      rcases hcase with ⟨hw_eq,hnear⟩|⟨hwi,hwe,hfar⟩
      · subst w
        -- direct step to boundary
        have hd0:m.d y z≠0:=by
          intro hd
          have heq:=m.zero_dist y z hd
          rw [heq,hz0] at hy
          grind
        have hd:0<m.d y z:=by have:=m.nonneg_dist y z;grind
        have hmul:=OrderedRing.mul_le_mul_of_nonneg_left (show m.d y z≤m.d x z+m.h by grind) hsx
        rw [hz0] at hybound
        simp at hybound
        have hcmp:m.sp x≤m.sp y:=by
          by_cases hle:m.sp x≤m.sp y
          · exact hle
          · have hlt:m.sp y<m.sp x:=by grind
            have hprod:=OrderedRing.mul_lt_mul_of_pos_right hlt hd
            grind
        have hprod:=OrderedRing.mul_le_mul_of_nonneg_left hcmp (show 0≤m.eps by grind)
        grind
      · have ht:m.eps<m.d x z+m.h:=by grind
        have hprod:=OrderedRing.mul_le_mul_of_nonneg_left (show m.eps≤m.d x z+m.h by grind) hsx
        simp [hwi] at hybound
        grind
  · have h0:m.sp x=0:=by grind
    have hp:=OrderedRing.mul_nonneg (show 0≤m.eps by grind) hsy
    rw [h0];grind
theorem sm_transfer (x y:X)(e:K)(he:0≤e)(hM:8*m.L*m.h<m.M)(hsmall:e+m.E<3*m.M/16)
    (hxy:m.d x y≤m.h)(hgap:m.M-e≤m.u x-m.u y):
    m.eps*m.sm x≤m.eps*m.sm y+e+m.E:=by
  obtain ⟨hx,hy⟩:=m.inner_pair x y e he hM hsmall hxy hgap
  have hsp:=m.sp_transfer x y e he hM hsmall hxy hgap
  have hpx:=m.pde x hx
  have hpy:=m.pde y hy
  have hmod:=m.f_mod x y hxy
  have heps:=m.eps_pos
  have hD:=m.eps_le_D
  have hw:=m.omega_pos
  have he0:0≤m.eps:=by grind
  have hD0:0≤m.D:=by grind
  have hsq1:=OrderedRing.mul_le_mul_of_nonneg_right hD he0
  have hsq2:=OrderedRing.mul_le_mul_of_nonneg_left hD hD0
  have hsq:m.eps*m.eps≤m.D*m.D:=by grind
  have hsω:=OrderedRing.mul_le_mul_of_nonneg_right hsq hw
  have hf:=OrderedRing.mul_le_mul_of_nonneg_left hmod (OrderedRing.mul_nonneg he0 he0)
  have heq:m.eps*(m.sm x-m.sp x)=m.eps*(m.eps*m.f x):=congrArg (m.eps*·) hpx
  have heq2:m.eps*(m.sm y-m.sp y)=m.eps*(m.eps*m.f y):=congrArg (m.eps*·) hpy
  unfold E
  grind
theorem bounded_product (a t eps b:K)(ht0:0≤t)(ht:t≤eps)(hb:0≤b)(h:a*eps≤b):a*t≤b:=by
  by_cases ha:0≤a
  · have h1:=OrderedRing.mul_le_mul_of_nonneg_left ht ha;grind
  · have hn:0≤-a:=by grind
    have hh:=OrderedRing.mul_nonneg hn ht0
    grind
theorem descent_step (x y:X)(e:K)(he:0≤e)(hM:8*m.L*m.h<m.M)(hsmall:e+m.E<3*m.M/16)
    (hxy:m.d x y≤m.h)(hgap:m.M-e≤m.u x-m.u y):
    ∃w z,m.inside w=true∧m.inside z=true∧m.d w z≤m.h ∧
       m.M-(2*e+m.E)≤m.u w-m.u z ∧ m.u z≤m.u y-m.M/2:=by
  obtain ⟨hx,hy⟩:=m.inner_pair x y e he hM hsmall hxy hgap
  have hE:=m.E_nonneg
  have hEh:=m.E_ge_Lh
  have hM0:=m.M_pos
  have heps:=m.eps_pos
  have hL:=m.L_pos
  have hh:=m.h_pos
  have hhe:=m.h_lt
  have hLh:=OrderedRing.mul_nonneg hL (show 0≤m.h by grind)
  have hsm:=m.sm_transfer x y e he hM hsmall hxy hgap
  have hnear:m.d x y≤m.eps:=by grind
  have hlow:=m.sm_upper x y hx hnear
  simp [hy] at hlow
  have hsy:0<m.sm y:=by
    by_cases h:0<m.sm y
    · exact h
    · have hp:=OrderedRing.mul_nonneg (show 0≤m.eps by grind) (show 0≤-m.sm y by grind)
      grind
  obtain ⟨hsx,hsk⟩:=m.sm_bound x hx
  obtain ⟨hsy0,hsyk⟩:=m.sm_bound y hy
  obtain ⟨z,hyz,hz⟩:=m.sm_attain y hy hsy
  have hyx:m.d y x≤m.h:=by rw [m.symm_dist y x];exact hxy
  obtain ⟨w,hxw,hwz,hcase⟩:=m.projection y x z hx hyx hyz
  have hxbound:=m.sm_upper x w hx hxw
  have htri:=m.tri x y z
  have hsz:=OrderedRing.mul_le_mul_of_nonneg_right hsyk (show 0≤m.h by grind)
  have hsxh:=OrderedRing.mul_le_mul_of_nonneg_right hsk (show 0≤m.h by grind)
  have hzi:m.inside z=true:=by
    by_cases hz':m.inside z=true
    · exact hz'
    · have hz0:=Bool.eq_false_iff.mpr hz'
      simp [hz0] at hz
      rcases hcase with ⟨heq,hnear'⟩|⟨hwi,hwe,hfar⟩
      · subst w
        simp [hz0] at hxbound
        have hp:=OrderedRing.mul_le_mul_of_nonneg_left (show m.d x z≤m.d y z+m.h by grind) hsx
        have hdelta:(m.sm x-m.sm y)*m.eps≤e+m.E:=by grind
        have htime:=bounded_product (m.sm x-m.sm y) (m.d y z) m.eps (e+m.E)
          (m.nonneg_dist y z) hyz (by grind) hdelta
        grind
      · simp [hwi] at hxbound
        have hbd:=m.boundary w z hz0
        have hp:=OrderedRing.mul_le_mul_of_nonneg_left hwz hL
        have ht:m.eps<m.d y z+m.h:=by grind
        have htime:=OrderedRing.mul_le_mul_of_nonneg_left (show m.eps≤m.d y z+m.h by grind) hsy0
        grind
  have hwi:m.inside w=true:=by
    rcases hcase with ⟨heq,_⟩|⟨hw,_,_⟩
    · rw [heq];exact hzi
    · exact hw
  simp [hzi] at hz
  simp [hwi] at hxbound
  exact ⟨w,z,hwi,hzi,hwz,by grind,by grind⟩
local instance : NatCast K := Semiring.natCast
def pow2 : Nat→K
 | 0=>1
 | n+1=>2*pow2 n
theorem pow2_ge_one (n:Nat):1≤(pow2 n:K):=by
  induction n with
  | zero => simp [pow2]
  | succ n ih => rw [pow2];grind
theorem pow2_mono (i j:Nat)(h:i≤j):(pow2 i:K)≤pow2 j:=by
  induction j with
  | zero =>
    have he:i=0:=by omega
    subst i
    grind
  | succ j ih =>
    by_cases he:i=j+1
    · rw [he];grind
    · have hp:=ih (by omega)
      have hq:=pow2_ge_one (K:=K) j
      rw [pow2];grind
theorem cast_nonneg (n:Nat):0≤(n:K):=by
  induction n with
  | zero => rw [Semiring.natCast_zero];grind
  | succ n ih=>rw [Semiring.natCast_succ];grind
theorem descend_N (x0 y0:X)(hx0:m.d x0 y0≤m.h)(hg0:m.u x0-m.u y0=m.M)
    (hM:8*m.L*m.h<m.M)(N:Nat)
    (hN:∀k<N,(pow2 k:K)*m.E<3*m.M/16):
    ∃x y,m.d x y≤m.h ∧ m.M-((pow2 N:K)-1)*m.E≤m.u x-m.u y ∧
        m.u y≤m.u y0-(N:K)*(m.M/2):=by
  induction N with
  | zero =>
    refine ⟨x0,y0,hx0,?_,?_⟩
    · rw [pow2];grind
    · rw [Semiring.natCast_zero];grind
  | succ N ih =>
    obtain ⟨x,y,hxy,hgap,hy⟩:=ih (fun k hk=>hN k (by omega))
    let e:=((pow2 N:K)-1)*m.E
    have hp:=pow2_ge_one (K:=K) N
    have hE:=m.E_nonneg
    have he:0≤e:=OrderedRing.mul_nonneg (by grind) hE
    have hsmall:e+m.E<3*m.M/16:=by
      have h:=hN N (by omega)
      dsimp [e];grind
    obtain ⟨w,z,hw,hz,hwz,hgain,hdrop⟩:=m.descent_step x y e he hM hsmall hxy hgap
    refine ⟨w,z,hwz,?_,?_⟩
    · rw [pow2];dsimp [e] at hgain;grind
    · rw [Semiring.natCast_succ];grind
theorem signed_bound (N:Nat)(hN:0<N)(hlarge:2*m.B<(N:K)*m.M):
    m.M≤8*m.L*m.h∨3*m.M≤16*(pow2 (N-1):K)*m.E:=by
  by_cases hsmall:m.M≤8*m.L*m.h
  · exact Or.inl hsmall
  · apply Or.inr
    by_cases he:3*m.M≤16*(pow2 (N-1):K)*m.E
    · exact he
    · have hM:8*m.L*m.h<m.M:=by grind
      have hE:=m.E_nonneg
      have hn:∀k<N,(pow2 k:K)*m.E<3*m.M/16:=by
        intro k hk
        have hmono:=pow2_mono (K:=K) k (N-1) (by omega)
        have hp:=OrderedRing.mul_le_mul_of_nonneg_right hmono hE
        grind
      obtain ⟨x0,y0,hnear,hgap⟩:=m.maxattain
      obtain ⟨x,y,hxy,hxygap,hy⟩:=m.descend_N x0 y0 hnear hgap hM N hn
      have hosc:=m.osc y0 y
      grind
/-- Exact discrete form of the logarithmic estimate: take N=floor(2B/M)+1 in the nontrivial case. -/
theorem floor_bound (N:Nat)(hN:0<N)(_hlo:((N-1:Nat):K)*m.M≤2*m.B)(hhi:2*m.B<(N:K)*m.M):
    m.M≤8*m.L*m.h∨3*m.M≤16*(pow2 (N-1):K)*m.E:=m.signed_bound N hN hhi
/-- A uniform modulus bound without needing real exponentiation or floor: any fixed N satisfying the diameter-range inequality works. -/
theorem uniform_modulus (delta:K)(N:Nat)(hN:0<N)(_hdelta:0<delta)
    (hlarge:2*m.B<(N:K)*delta)(hsmall:8*m.L*m.h<delta)(hE:16*(pow2 (N-1):K)*m.E<3*delta):
    m.M<delta:=by
  by_cases h:m.M<delta
  · exact h
  · have hge:delta≤m.M:=by grind
    have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hge (cast_nonneg (K:=K) N)
    have hlarge':2*m.B<(N:K)*m.M:=by grind
    have hb:=m.signed_bound N hN hlarge'
    grind
end Model
section Cone
local instance : NatCast K := Semiring.natCast
structure Raw (X K:Type) [Field K] [LE K] [LT K] where
 d : X→X→K
 inside : X→Bool
 u : X→K
 f : X→K
 sp : X→K
 sm : X→K
 D : K
 eps : K
 Kg : K
 F : K
 self_dist : ∀x,d x x=0
 nonneg_dist : ∀x y,0≤d x y
 symm_dist : ∀x y,d x y=d y x
 zero_dist : ∀x y,d x y=0→x=y
 tri : ∀x y z,d x z≤d x y+d y z
 diameter : ∀x y,d x y≤D
 eps_pos : 0<eps
 eps_le_D : eps≤D
 Kg_pos : 0≤Kg
 F_pos : 0≤F
 boundary_exists : ∃b,inside b=false
 boundary_lip : ∀x y,inside x=false→inside y=false→u x-u y≤Kg*d x y
 prior_bound : ∀x y,inside x=true→inside y=false→
    (u x-u y≤2*Kg*d x y+F*(eps*eps/8+(eps+D)*d x y)) ∧
    (u y-u x≤2*Kg*d x y+F*(eps*eps/8+(eps+D)*d x y))
 sp_nonneg : ∀x,inside x=true→0≤sp x
 sm_nonneg : ∀x,inside x=true→0≤sm x
 sp_upper : ∀x y,inside x=true→d x y≤eps→u y-u x≤sp x*(if inside y then eps else d x y)
 sm_upper : ∀x y,inside x=true→d x y≤eps→u x-u y≤sm x*(if inside y then eps else d x y)
 sp_attain : ∀x,inside x=true→0<sp x→∃y,d x y≤eps∧u y-u x=sp x*(if inside y then eps else d x y)
 sm_attain : ∀x,inside x=true→0<sm x→∃y,d x y≤eps∧u x-u y=sm x*(if inside y then eps else d x y)
 pde : ∀x,inside x=true→sm x-sp x=eps*f x
 f_bound : ∀x,-F≤f x∧f x≤F
 project : ∀y z,inside y=true→eps<d y z→
    ∃w,inside w=true∧d y w=eps∧d w z=d y z-eps
 chainN : ∃n:Nat,D≤(n:K)*eps∧(n:K)*eps≤2*D
namespace Raw
variable (m:Raw X K)
def C1 : K:=6*m.Kg+7*m.D*m.F
def K1 : K:=6*m.Kg+8*m.D*m.F
def Kbound : K:=2*m.K1+3*m.D*m.F
theorem D_nonneg:0≤m.D:=by have:=m.eps_le_D;have:=m.eps_pos;grind
theorem DF_nonneg:0≤m.D*m.F:=OrderedRing.mul_nonneg m.D_nonneg m.F_pos
theorem K1_ge_Kg : m.Kg≤m.K1:=by
  have h:=m.DF_nonneg
  have hkg:=m.Kg_pos
  unfold K1;grind
theorem K1_nonneg:0≤m.K1:=by have:=m.K1_ge_Kg;have:=m.Kg_pos;grind
theorem C1_ge_Kg:m.Kg≤m.C1:=by
  have h:=m.DF_nonneg
  have hkg:=m.Kg_pos
  unfold C1;grind
theorem Kbound_ge_K1:m.K1≤m.Kbound:=by
  have h:=m.DF_nonneg
  have hk:=m.K1_nonneg
  unfold Kbound;grind
theorem boundary_far (x b:X)(hx:m.inside x=true)(hb:m.inside b=false)(hr:m.eps≤m.d x b):
  m.u x-m.u b≤m.K1*m.d x b :=by
  have h:= (m.prior_bound x b hx hb).1
  have hd:=m.nonneg_dist x b
  have heps:=m.eps_pos
  have he0:0≤m.eps:=by grind
  have hD:=m.eps_le_D
  have h1:=OrderedRing.mul_le_mul_of_nonneg_left hr he0
  have hsq:=OrderedRing.mul_nonneg he0 he0
  have h2:=OrderedRing.mul_le_mul_of_nonneg_right hD hd
  have h3:=OrderedRing.mul_le_mul_of_nonneg_left (show m.eps*m.eps/8+(m.eps+m.D)*m.d x b≤3*m.D*m.d x b by grind) m.F_pos
  have h4:=OrderedRing.mul_nonneg m.Kg_pos hd
  have h5:=OrderedRing.mul_nonneg m.DF_nonneg hd
  unfold K1;grind
theorem prior_close (x b:X)(hx:m.inside x=true)(hb:m.inside b=false)(hr:m.d x b≤2*m.eps):
    m.u x-m.u b≤(4*m.Kg+(33/8)*m.D*m.F)*m.eps ∧
    m.u b-m.u x≤(4*m.Kg+(33/8)*m.D*m.F)*m.eps:=by
  have hp:=m.prior_bound x b hx hb
  have hD:=m.eps_le_D
  have hD0:=m.D_nonneg
  have heps:=m.eps_pos
  have he0:0≤m.eps:=by grind
  have hde:=OrderedRing.mul_le_mul_of_nonneg_right hD he0
  have hkg:=OrderedRing.mul_le_mul_of_nonneg_left hr m.Kg_pos
  have hd2:=OrderedRing.mul_le_mul_of_nonneg_left hr (show 0≤m.eps+m.D by grind)
  have hF:=OrderedRing.mul_le_mul_of_nonneg_left (show m.eps*m.eps/8+(m.eps+m.D)*m.d x b≤(33/8)*m.D*m.eps by grind) m.F_pos
  constructor <;> grind
theorem prior_very_close (x b:X)(hx:m.inside x=true)(hb:m.inside b=false)(hr:m.d x b≤m.eps):
    m.u x-m.u b≤(2*m.Kg+(17/8)*m.D*m.F)*m.eps ∧
    m.u b-m.u x≤(2*m.Kg+(17/8)*m.D*m.F)*m.eps:=by
  have hp:=m.prior_bound x b hx hb
  have hD:=m.eps_le_D
  have hD0:=m.D_nonneg
  have heps:=m.eps_pos
  have he0:0≤m.eps:=by grind
  have hde:=OrderedRing.mul_le_mul_of_nonneg_right hD he0
  have hkg:=OrderedRing.mul_le_mul_of_nonneg_left hr m.Kg_pos
  have hd2:=OrderedRing.mul_le_mul_of_nonneg_left hr (show 0≤m.eps+m.D by grind)
  have hF:=OrderedRing.mul_le_mul_of_nonneg_left (show m.eps*m.eps/8+(m.eps+m.D)*m.d x b≤(17/8)*m.D*m.eps by grind) m.F_pos
  constructor <;> grind
theorem near_inner_gain (x y b:X)(hx:m.inside x=true)(hy:m.inside y=true)(hb:m.inside b=false)
    (hxb:m.d x b≤m.eps)(hxy:m.d x y≤m.eps):
    m.u y-m.u x≤m.C1*m.eps:=by
  have ht:=m.tri y x b
  rw [m.symm_dist y x] at ht
  have hp:=m.prior_close y b hy hb (by grind)
  have hq:=m.prior_very_close x b hx hb hxb
  have he0:0≤m.eps:=by have:=m.eps_pos;grind
  have hdf:=OrderedRing.mul_nonneg m.DF_nonneg he0
  unfold C1;grind
theorem boundary_upper (x b:X)(hx:m.inside x=true)(hb:m.inside b=false):
    m.u x-m.u b≤m.K1*m.d x b:=by
  by_cases hnear:m.eps≤m.d x b
  · exact m.boundary_far x b hx hb hnear
  · have heps:=m.eps_pos
    have he0:0≤m.eps:=by grind
    have hD:=m.eps_le_D
    have hdf:=OrderedRing.mul_le_mul_of_nonneg_right hD m.F_pos
    have hr0:m.d x b≠0:=by
      intro he
      have heq:=m.zero_dist x b he
      rw [heq,hb] at hx
      grind
    have hr:0<m.d x b:=by have:=m.nonneg_dist x b;grind
    let s:K:=(m.u x-m.u b)/(m.d x b)
    have hse:s*m.d x b=m.u x-m.u b:=Field.div_mul_cancel hr0
    have hkg:=m.K1_ge_Kg
    by_cases hs:s≤m.Kg
    · have hp:=OrderedRing.mul_le_mul_of_nonneg_right (show s≤m.K1 by grind) (show 0≤m.d x b by grind)
      grind
    · have h_s:m.Kg<s:=by grind
      have hbnd:=m.sm_upper x b hx (by grind)
      simp [hb] at hbnd
      have hsm:s≤m.sm x:=by
        by_cases h1:s≤m.sm x
        · exact h1
        · have hp:=OrderedRing.mul_lt_mul_of_pos_right (show m.sm x<s by grind) hr
          grind
      have hpde:=m.pde x hx
      have hf:=(m.f_bound x).2
      have hpf:=OrderedRing.mul_le_mul_of_nonneg_left hf he0
      have hsp:m.sp x≤m.C1:=by
        by_cases h1:0<m.sp x
        · obtain ⟨y,hxy,hy⟩:=m.sp_attain x hx h1
          by_cases hyi:m.inside y=true
          · simp [hyi] at hy
            have hgain:=m.near_inner_gain x y b hx hyi hb (by grind) hxy
            by_cases h2:m.sp x≤m.C1
            · exact h2
            · have hh:=OrderedRing.mul_lt_mul_of_pos_right (show m.C1<m.sp x by grind) heps
              grind
          · have hy0:=Bool.eq_false_iff.mpr hyi
            simp [hy0] at hy
            have hbl:=m.boundary_lip y b hy0 hb
            have ht:=m.tri y x b
            rw [m.symm_dist y x] at ht
            have htri:=OrderedRing.mul_le_mul_of_nonneg_left ht m.Kg_pos
            have hsig:=OrderedRing.mul_lt_mul_of_pos_right h_s hr
            have hdy:m.d x y≠0:=by
              intro he
              have heq:=m.zero_dist x y he
              rw [heq,hy0] at hx
              grind
            have hdt:0<m.d x y:=by have:=m.nonneg_dist x y;grind
            by_cases h2:m.sp x≤m.Kg
            · have:=m.C1_ge_Kg;grind
            · have hh:=OrderedRing.mul_lt_mul_of_pos_right (show m.Kg<m.sp x by grind) hdt
              grind
        · have hnon:=m.sp_nonneg x hx
          have h1:=m.C1_ge_Kg
          have h2:=m.Kg_pos
          grind
      have hS:s≤m.K1:=by unfold K1 C1 at *;grind
      have hP:=OrderedRing.mul_le_mul_of_nonneg_right hS (show 0≤m.d x b by grind)
      grind
def dual : Raw X K := {m with
  u := fun x=>-m.u x
  f := fun x=>-m.f x
  sp := m.sm
  sm := m.sp
  boundary_lip := by
    intro x y hx hy
    have hh:=m.boundary_lip y x hy hx
    rw [m.symm_dist y x] at hh
    grind
  prior_bound := by
    intro x y hx hy
    have hh:=m.prior_bound x y hx hy
    constructor <;> grind
  sp_nonneg := m.sm_nonneg
  sm_nonneg := m.sp_nonneg
  sp_upper := by intro x y hx hxy;have hh:=m.sm_upper x y hx hxy;grind
  sm_upper := by intro x y hx hxy;have hh:=m.sp_upper x y hx hxy;grind
  sp_attain := by
    intro x hx h
    obtain ⟨y,hy,he⟩:=m.sm_attain x hx h
    exact ⟨y,hy,by grind⟩
  sm_attain := by
    intro x hx h
    obtain ⟨y,hy,he⟩:=m.sp_attain x hx h
    exact ⟨y,hy,by grind⟩
  pde := by intro x hx;have h:=m.pde x hx;grind
  f_bound := by intro x;have h:=m.f_bound x;constructor <;> grind }
theorem boundary_both (x b:X)(hb:m.inside b=false):
    m.u x-m.u b≤m.K1*m.d x b∧m.u b-m.u x≤m.K1*m.d x b:=by
  by_cases hx:m.inside x=true
  · have h1:=m.boundary_upper x b hx hb
    have h2:=m.dual.boundary_upper x b hx hb
    change -m.u x - -m.u b≤m.K1*m.d x b at h2
    exact ⟨h1,by grind⟩
  · have hx0:=Bool.eq_false_iff.mpr hx
    have h1:=m.boundary_lip x b hx0 hb
    have h2:=m.boundary_lip b x hb hx0
    rw [m.symm_dist b x] at h2
    have h3:=OrderedRing.mul_le_mul_of_nonneg_right m.K1_ge_Kg (m.nonneg_dist x b)
    exact ⟨by grind,by grind⟩
theorem osc_bound (x y:X):m.u x-m.u y≤2*m.K1*m.D:=by
  obtain ⟨b,hb⟩:=m.boundary_exists
  have hx:=m.boundary_both x b hb
  have hy:=m.boundary_both y b hb
  have hd1:=OrderedRing.mul_le_mul_of_nonneg_left (m.diameter x b) m.K1_nonneg
  have hd2:=OrderedRing.mul_le_mul_of_nonneg_left (m.diameter y b) m.K1_nonneg
  grind
theorem cast_mono (i j:Nat)(h:i≤j):(i:K)≤(j:K):=by
  induction h with
  | refl=>grind
  | step h ih=>rw [Semiring.natCast_succ];grind
theorem slope_plus_bound (x0:X)(hx0:m.inside x0=true):m.sp x0≤m.Kbound:=by
  by_cases hsmall:m.sp x0≤m.Kbound
  · exact hsmall
  · have hbig:m.Kbound<m.sp x0:=by grind
    have hdf:=m.DF_nonneg
    have hk1:=m.K1_nonneg
    have heps:=m.eps_pos
    have he0:0≤m.eps:=by grind
    have hD:m.eps≤m.D:=m.eps_le_D
    have hDpos:0<m.D:=by grind
    let S:=m.sp x0
    let C:=S-2*m.D*m.F
    have hc0:0<C:=by unfold Kbound at hbig;dsimp [C,S];grind
    have hc1:m.K1<C:=by unfold Kbound at hbig;dsimp [C,S];grind
    have hc2:2*m.K1<C:=by unfold Kbound at hbig;dsimp [C,S];grind
    obtain ⟨N,hNlo,hNhi⟩:=m.chainN
    have path : ∀k≤N,∃v,m.inside v=true∧m.d x0 v≤(k:K)*m.eps ∧
        S-(k:K)*m.eps*m.F≤m.sp v ∧ (k:K)*m.eps*C≤m.u v-m.u x0 := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨x0,hx0,?_,?_,?_⟩
        · rw [Semiring.natCast_zero,m.self_dist];grind
        · rw [Semiring.natCast_zero];dsimp [S];grind
        · rw [Semiring.natCast_zero];grind
      | succ k ih =>
        intro hk
        obtain ⟨v,hv,hdv,hsv,hgain⟩:=ih (by omega)
        have hkc:=cast_mono (K:=K) k N (by omega)
        have hkm:=OrderedRing.mul_le_mul_of_nonneg_right hkc he0
        have hkm2:(k:K)*m.eps≤2*m.D:=by grind
        have hkmF:=OrderedRing.mul_le_mul_of_nonneg_right hkm2 m.F_pos
        have hsvC:C≤m.sp v:=by dsimp [C];grind
        have hspv:0<m.sp v:=by grind
        obtain ⟨z,hvz,heq⟩:=m.sp_attain v hv hspv
        have ht:=m.tri x0 v z
        by_cases hzi:m.inside z=true
        · simp [hzi] at heq
          have hdist:m.d x0 z≤((k+1:Nat):K)*m.eps:=by rw [Semiring.natCast_succ];grind
          have hprod:=OrderedRing.mul_le_mul_of_nonneg_right hsvC he0
          have hg:((k+1:Nat):K)*m.eps*C≤m.u z-m.u x0:=by rw [Semiring.natCast_succ];grind
          have hzv:m.d z v≤m.eps:=by rw [m.symm_dist z v];exact hvz
          have hsm:=m.sm_upper z v hzi hzv
          simp [hv] at hsm
          have hsmz:m.sp v≤m.sm z:=by
            by_cases h:m.sp v≤m.sm z
            · exact h
            · have hc:=OrderedRing.mul_lt_mul_of_pos_right (show m.sm z<m.sp v by grind) heps
              grind
          have hpde:=m.pde z hzi
          have hf:=(m.f_bound z).2
          have hpf:=OrderedRing.mul_le_mul_of_nonneg_left hf he0
          have hsz:S-((k+1:Nat):K)*m.eps*m.F≤m.sp z:=by rw [Semiring.natCast_succ];grind
          exact ⟨z,hzi,hdist,hsz,hg⟩
        · exfalso
          have hz0:=Bool.eq_false_iff.mpr hzi
          simp [hz0] at heq
          have hbd: m.u z-m.u x0≤m.K1*m.d x0 z:=(m.boundary_both x0 z hz0).2
          have hr0:m.d v z≠0:=by
            intro he
            have hveq:=m.zero_dist v z he
            rw [hveq,hz0] at hv
            grind
          have hr:0<m.d v z:=by have:=m.nonneg_dist v z;grind
          have hprod:=OrderedRing.mul_le_mul_of_nonneg_right hsvC (show 0≤m.d v z by grind)
          have hbprod:=OrderedRing.mul_le_mul_of_nonneg_left (show m.d x0 z≤(k:K)*m.eps+m.d v z by grind) hk1
          have hn:=Model.cast_nonneg (K:=K) k
          have hnprod:=OrderedRing.mul_nonneg hn he0
          have hpos:0<(k:K)*m.eps+m.d v z:=by grind
          have hcontra:=OrderedRing.mul_lt_mul_of_pos_right hc1 hpos
          grind
    obtain ⟨v,hv,hdv,hsv,hgain⟩:=path N (by omega)
    have hosc:=m.osc_bound v x0
    have hprod:=OrderedRing.mul_le_mul_of_nonneg_right hNlo (show 0≤C by grind)
    have hcontra:=OrderedRing.mul_lt_mul_of_pos_right hc2 hDpos
    grind
theorem slope_minus_bound (x:X)(hx:m.inside x=true):m.sm x≤m.Kbound:=by
  exact m.dual.slope_plus_bound x hx
theorem Kbound_nonneg:0≤m.Kbound:=by have:=m.Kbound_ge_K1;have:=m.K1_nonneg;grind
def toModel (h omega M:K)(hh:0<h)(hhe:h<m.eps)(hω:0≤omega)
    (hmod:∀x y,m.d x y≤h→m.f x-m.f y≤omega)
    (hmax:∀x y,m.d x y≤h→m.u x-m.u y≤M)
    (hatt:∃x y,m.d x y≤h∧m.u x-m.u y=M):Model X K :=
  { d := m.d
    inside := m.inside
    u := m.u
    f := m.f
    sp := m.sp
    sm := m.sm
    D := m.D
    eps := m.eps
    L := m.Kbound
    h := h
    omega := omega
    M := M
    B := 2*m.K1*m.D
    self_dist := m.self_dist
    nonneg_dist := m.nonneg_dist
    symm_dist := m.symm_dist
    zero_dist := m.zero_dist
    tri := m.tri
    eps_pos := m.eps_pos
    h_pos := hh
    h_lt := hhe
    eps_le_D := m.eps_le_D
    L_pos := m.Kbound_nonneg
    omega_pos := hω
    M_pos := by
      obtain ⟨x,y,_,_⟩:=hatt
      have hm:=hmax x x (by rw [m.self_dist];grind)
      grind
    B_pos := by
      have hp:=OrderedRing.mul_nonneg m.K1_nonneg m.D_nonneg
      grind
    boundary := by
      intro x y hy
      have hh:=m.boundary_both x y hy
      have hp:=OrderedRing.mul_le_mul_of_nonneg_right m.Kbound_ge_K1 (m.nonneg_dist x y)
      constructor <;> grind
    sp_bound := fun x hx=>⟨m.sp_nonneg x hx,m.slope_plus_bound x hx⟩
    sm_bound := fun x hx=>⟨m.sm_nonneg x hx,m.slope_minus_bound x hx⟩
    sp_upper := m.sp_upper
    sm_upper := m.sm_upper
    sp_attain := m.sp_attain
    sm_attain := m.sm_attain
    pde := m.pde
    f_mod := hmod
    maxgap := hmax
    maxattain := hatt
    osc := m.osc_bound
    project := m.project }
theorem full_signed_bound (h omega M:K)(hh:0<h)(hhe:h<m.eps)(hω:0≤omega)
    (hmod:∀x y,m.d x y≤h→m.f x-m.f y≤omega)
    (hmax:∀x y,m.d x y≤h→m.u x-m.u y≤M)
    (hatt:∃x y,m.d x y≤h∧m.u x-m.u y=M)
    (N:Nat)(hN:0<N)(hlarge:4*m.K1*m.D<(N:K)*M):
    M≤8*m.Kbound*h∨3*M≤16*(Model.pow2 (N-1):K)*(m.Kbound*h+m.D*m.D*omega):=by
  let a:=m.toModel h omega M hh hhe hω hmod hmax hatt
  have hL:2*a.B<(N:K)*a.M:=by dsimp [a,toModel];grind
  exact a.signed_bound N hN hL
theorem full_uniform_modulus (h omega M delta:K)(hh:0<h)(hhe:h<m.eps)(hω:0≤omega)
    (hmod:∀x y,m.d x y≤h→m.f x-m.f y≤omega)
    (hmax:∀x y,m.d x y≤h→m.u x-m.u y≤M)
    (hatt:∃x y,m.d x y≤h∧m.u x-m.u y=M)
    (N:Nat)(hN:0<N)(hδ:0<delta)(hlarge:4*m.K1*m.D<(N:K)*delta)
    (hsmall:8*m.Kbound*h<delta)(hE:16*(Model.pow2 (N-1):K)*(m.Kbound*h+m.D*m.D*omega)<3*delta):
    M<delta:=by
  let a:=m.toModel h omega M hh hhe hω hmod hmax hatt
  have hL:2*a.B<(N:K)*delta:=by dsimp [a,toModel];grind
  exact a.uniform_modulus delta N hN hδ hL hsmall hE
end Raw
theorem arch_chain (D eps:K)(hp:0<eps)(hD:eps≤D)
    (arch:∀a:K,∃n:Nat,a≤(n:K)):∃n:Nat,D≤(n:K)*eps∧(n:K)*eps≤2*D:=by
  obtain ⟨n,hn⟩:=arch (D/eps)
  have he:eps≠0:=by grind
  have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hn (show 0≤eps by grind)
  rw [Field.div_mul_cancel he] at hmul
  clear hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [Semiring.natCast_zero] at hmul;grind
    | succ n =>
      by_cases h:D≤(n:K)*eps
      · exact ih n (by omega) h
      · refine ⟨n+1,hmul,?_⟩
        rw [Semiring.natCast_succ];grind
end Cone
end SmartQ4

#print axioms SmartQ4.Model.descent_step
#print axioms SmartQ4.Model.signed_bound
#print axioms SmartQ4.Raw.boundary_both
#print axioms SmartQ4.Raw.slope_plus_bound
#print axioms SmartQ4.Raw.full_signed_bound
#print axioms SmartQ4.Raw.full_uniform_modulus

