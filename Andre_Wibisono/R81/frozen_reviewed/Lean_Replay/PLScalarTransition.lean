import Std
namespace PLScalarTransition
open Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def half : K := (2:K)⁻¹
theorem twice_half : (2:K)*half=1 := by
  unfold half
  apply Field.mul_inv_cancel
  grind
theorem half_pos : (0:K)<half := by
  have h := twice_half (K:=K)
  have h2 : (0:K)<2 := by grind
  by_cases hn : half≤(0:K)
  · have hx := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (show (0:K)≤2 by grind) hn
    grind
  · grind

def C (s k : K) : K := (s-half*k*(s-1))*(1-k)
def A (k : K) : K := 2-3*half*k+half*k*k
def p (s k : K) : K := s*s-A k*s-half*k*(1-k)
def old (s k : K) : K := 1-s*k*(3-s-k)
def middle (s k : K) : K := old s k-half*k*(s-1)*(1-k)*(1-k)

theorem coefficient_identity (s k : K) : s*(s-1)-C s k=p s k := by
  unfold C p A
  have hh := twice_half (K:=K)
  grind

theorem middle_identity (s k : K) : C s k-(s-1)+k*p s k=middle s k := by
  unfold middle old C p A
  have hh := twice_half (K:=K)
  grind

theorem large_identity (s k : K) : C s k-(s-1)+p s k=(s-1)*(s-1) := by
  unfold C p A
  have hh := twice_half (K:=K)
  grind

theorem p_at_one (k : K) : p 1 k=k-1 := by
  unfold p A
  have hh := twice_half (K:=K)
  grind

theorem p_at_old (k : K) : p (2-k) k=half*k*(1-k)*(1-k) := by
  unfold p A
  have hh := twice_half (K:=K)
  grind
theorem p_negative_at_one (k : K) (hk : k<1) : p 1 k<0 := by
  rw [p_at_one]
  grind

theorem p_positive_at_old (k : K) (hk : 0<k) (hu : k<1) :
    0<p (2-k) k := by
  rw [p_at_old]
  have h1 : 0 < (1:K)-k := by grind
  exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos half_pos hk) h1) h1

theorem p_increasing (s t k : K) (hs : 1≤s) (ht : s<t)
    (hk : 0<k) (hu : k<1) : p s k<p t k := by
  have h1 : 0 < (3:K)-k := by grind
  have hA : A k<2 := by
    have hpos := OrderedRing.mul_pos (OrderedRing.mul_pos half_pos hk) h1
    unfold A
    grind
  have h2 : 0<t-s := by grind
  have h3 : 0<t+s-A k := by grind
  have h4 := OrderedRing.mul_pos h2 h3
  unfold p
  grind

theorem middle_bound (F G U s k : K) (hG : k*F≤G)
    (hp : p s k≤0) (hU : U≤(C s k-(s-1))*F+p s k*G) :
    U≤middle s k*F := by
  have h1 : 0≤ -(p s k) := by grind
  have hm := OrderedRing.mul_le_mul_of_nonneg_left hG h1
  have he := congrArg (fun z : K => z*F) (middle_identity s k)
  grind

theorem large_bound (F G U s k : K) (hG : G≤F)
    (hp : 0≤p s k) (hU : U≤(C s k-(s-1))*F+p s k*G) :
    U≤(s-1)*(s-1)*F := by
  have hm := OrderedRing.mul_le_mul_of_nonneg_left hG hp
  have he := congrArg (fun z : K => z*F) (large_identity s k)
  grind

theorem strict_middle_gain (s k : K) (hs : 1<s)
    (hk : 0<k) (hu : k<1) : middle s k<old s k := by
  have h1 : 0<s-1 := by grind
  have h2 : 0<1-k := by grind
  have h := OrderedRing.mul_pos (OrderedRing.mul_pos
    (OrderedRing.mul_pos (OrderedRing.mul_pos half_pos hk) h1) h2) h2
  unfold middle
  grind

theorem strict_large_gain (s k : K) (hs : 1<s)
    (ht : s<2-k) (hu : k<1) : (s-1)*(s-1)<old s k := by
  have h1 : 0<s := by grind
  have h2 : 0<1-k := by grind
  have h3 : 0<2-k-s := by grind
  have h := OrderedRing.mul_pos (OrderedRing.mul_pos h1 h2) h3
  unfold old
  grind

def envelope (F G U s k : K) : Prop :=
  k*F≤G ∧ G≤F ∧ U≤(C s k-(s-1))*F+p s k*G

-- A genuine attained maximum of the scalar feasible set, not an
-- assertion that the feasible G is realized by any smooth PL function.
theorem exact_middle (F s k : K) (hF : 0≤F) (hk : k≤1)
    (hp : p s k≤0) :
    envelope F (k*F) (middle s k*F) s k ∧
    ∀ G U, envelope F G U s k → U≤middle s k*F := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hk hF
  constructor
  · unfold envelope
    have he := congrArg (fun z : K => z*F) (middle_identity s k)
    grind
  · intro G U h
    exact middle_bound F G U s k h.1 hp h.2.2

theorem exact_large (F s k : K) (hF : 0≤F) (hk : k≤1)
    (hp : 0≤p s k) :
    envelope F F ((s-1)*(s-1)*F) s k ∧
    ∀ G U, envelope F G U s k → U≤(s-1)*(s-1)*F := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hk hF
  constructor
  · unfold envelope
    have he := congrArg (fun z : K => z*F) (large_identity s k)
    grind
  · intro G U h
    exact large_bound F G U s k h.2.1 hp h.2.2

theorem exact_scalar_envelope (F s k : K) (hF : 0≤F) (hk : 0<k)
    (hu : k<1) (hs : 1≤s) :
    p 1 k<0 ∧ 0<p (2-k) k ∧
    (∀ t, s<t → p s k<p t k) ∧
    (p s k≤0 → envelope F (k*F) (middle s k*F) s k ∧
      ∀ G U, envelope F G U s k → U≤middle s k*F) ∧
    (0≤p s k → envelope F F ((s-1)*(s-1)*F) s k ∧
      ∀ G U, envelope F G U s k → U≤(s-1)*(s-1)*F) := by
  have hkle : k≤1 := by grind
  exact ⟨p_negative_at_one k hu, p_positive_at_old k hk hu,
    fun t ht => p_increasing s t k hs ht hk hu,
    exact_middle F s k hF hkle, exact_large F s k hF hkle⟩

#print axioms twice_half
#print axioms half_pos
#print axioms p_at_one
#print axioms p_at_old
#print axioms exact_scalar_envelope
#print axioms coefficient_identity
#print axioms middle_identity
#print axioms large_identity
#print axioms p_negative_at_one
#print axioms p_positive_at_old
#print axioms p_increasing
#print axioms middle_bound
#print axioms large_bound
#print axioms strict_middle_gain
#print axioms strict_large_gain
#print axioms exact_middle
#print axioms exact_large
end PLScalarTransition
