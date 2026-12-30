import R202Measure
open Lean.Grind GilbertQ7Core R202Ambient R202Measure
set_option linter.unusedSectionVars false
namespace R202Weighted
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast

/-- Exact normalized marked pair and triple expectations. -/
theorem meanM_pair {N:Nat}(f:Vertex N→Vertex N→K):
    meanM (fun x=>meanM (fun y=>f x y))=
      sumIdx (fun i=>sumIdx (fun j=>f (mark i) (mark j)))/(nMark N)^2 := by
  unfold meanM
  rw [sumIdx_scale]
  let m:K:=nMark N
  have hm:0<m:=nMark_pos N
  have hm0:m≠0:=by grind
  have hm2:m^2≠0:=by have h:=GilbertQ7Core.sq_pos m hm;grind
  have hi:=Field.mul_inv_cancel hm0
  have hi2:=Field.mul_inv_cancel hm2
  change m⁻¹*(m⁻¹*sumIdx (fun i=>sumIdx (fun j=>f (mark i) (mark j))))=
      sumIdx (fun i=>sumIdx (fun j=>f (mark i) (mark j)))/m^2
  rw [Field.div_eq_mul_inv]
  have he:(m^2)⁻¹=m⁻¹*m⁻¹ := by grind
  rw [he]
  grind

theorem meanM_triple {N:Nat}(f:Vertex N→Vertex N→Vertex N→K):
    meanM (fun x=>meanM (fun y=>meanM (fun z=>f x y z)))=
      sumIdx (fun i=>sumIdx (fun j=>sumIdx (fun k=>f (mark i) (mark j) (mark k))))/(nMark N)^3 := by
  have h : (fun x=>meanM (fun y=>meanM (fun z=>f x y z)))=
      (fun x=>sumIdx (fun j=>sumIdx (fun k=>f x (mark j) (mark k)))/(nMark N)^2) := by
    funext x;exact meanM_pair (f x)
  rw [h]
  let m:K:=nMark N
  have hm:0<m:=nMark_pos N
  have hm0:m≠0:=by grind
  have hm2:m^2≠0:=by have h:=GilbertQ7Core.sq_pos m hm;grind
  have hm3:m^3≠0:=by
    have h1:=GilbertQ7Core.sq_pos m hm
    have h2:=OrderedRing.mul_pos h1 hm
    grind
  have hi:=Field.mul_inv_cancel hm0
  have hi2:=Field.mul_inv_cancel hm2
  have hi3:=Field.mul_inv_cancel hm3
  unfold meanM
  simp only [Field.div_eq_mul_inv]
  have he : (fun i=>sumIdx (fun j=>sumIdx (fun k=>f (mark i) (mark j) (mark k)))*(m^2)⁻¹)=
      (fun i=>(m^2)⁻¹*sumIdx (fun j=>sumIdx (fun k=>f (mark i) (mark j) (mark k)))) := by
    funext i;grind
  change m⁻¹*sumIdx (fun i=>sumIdx (fun j=>sumIdx (fun k=>f (mark i) (mark j) (mark k)))*(m^2)⁻¹)=_
  rw [he,sumIdx_scale]
  have he2:(m^3)⁻¹=m⁻¹*(m^2)⁻¹ := by grind
  rw [he2]
  grind

theorem meanM_le_const {N:Nat}(f:Vertex N→K)(D:K)(h:∀v,f v≤D):meanM f≤D := by
  have he:=meanM_mono f (fun _=>D) h
  rw [meanM_const] at he
  exact he

theorem meanU_le_const {N:Nat}(f:Vertex N→K)(D:K)(h:∀v,f v≤D):meanU f≤D := by
  have he:=meanU_mono f (fun _=>D) h
  rw [meanU_const] at he
  exact he

theorem meanM_nonneg {N:Nat}(f:Vertex N→K)(h:∀v,0≤f v):0≤meanM f := by
  have he:=meanM_mono (fun _=>0) f h
  rw [meanM_const] at he
  exact he

theorem meanU_nonneg {N:Nat}(f:Vertex N→K)(h:∀v,0≤f v):0≤meanU f := by
  have he:=meanU_mono (fun _=>0) f h
  rw [meanU_const] at he
  exact he

theorem mixMean_nonneg {N:Nat}(eps:K)(he:0≤eps∧eps≤1)(f:Vertex N→K)(h:∀v,0≤f v):0≤mixMean eps f := by
  unfold mixMean
  have h1:=OrderedRing.mul_nonneg (by grind : 0≤1-eps) (meanM_nonneg f h)
  have h2:=OrderedRing.mul_nonneg he.1 (meanU_nonneg f h)
  grind

theorem mixMean_scaled_add {N:Nat}(eps a b:K)(f:Vertex N→K):
    mixMean eps (fun v=>a*f v+b)=a*mixMean eps f+b := by
  have h:=mixMean_add eps (fun v=>a*f v) (fun _=>b)
  rw [mixMean_scale,mixMean_const] at h
  exact h

/-- Exact finite mixture upper for three independent vertices, using the
actual normalized means. No ambient sampling assumption is made. -/
theorem triple_mixture_upper {N:Nat}(eps D:K)(he:0≤eps∧eps≤1)(hD:0≤D)
    (S:Vertex N→Vertex N→Vertex N→K)
    (hS:∀x y z,S x y z≤D)
    (hM:meanM (fun x=>meanM (fun y=>meanM (fun z=>S x y z)))≤12):
    mixMean eps (fun x=>mixMean eps (fun y=>mixMean eps (fun z=>S x y z)))≤12+3*eps*D := by
  let w:=1-eps
  have hw:0≤w ∧ w≤1 := by dsimp [w];grind
  have hz : ∀x y,mixMean eps (fun z=>S x y z)≤w*meanM (fun z=>S x y z)+eps*D := by
    intro x y
    unfold mixMean
    have hh:=meanU_le_const (fun z=>S x y z) D (hS x y)
    have hh2:=mul_le_left hh he.1
    dsimp [w];grind
  have hy : ∀x,mixMean eps (fun y=>meanM (fun z=>S x y z))≤
      w*meanM (fun y=>meanM (fun z=>S x y z))+eps*D := by
    intro x
    unfold mixMean
    have h1:=meanU_le_const (fun y=>meanM (fun z=>S x y z)) D
      (fun y=>meanM_le_const _ D (hS x y))
    have hh:=mul_le_left h1 he.1
    dsimp [w];grind
  have hx : mixMean eps (fun x=>meanM (fun y=>meanM (fun z=>S x y z)))≤
      w*meanM (fun x=>meanM (fun y=>meanM (fun z=>S x y z)))+eps*D := by
    unfold mixMean
    have hh:=meanU_le_const (fun x=>meanM (fun y=>meanM (fun z=>S x y z))) D
      (fun x=>meanM_le_const _ D (fun y=>meanM_le_const _ D (hS x y)))
    have h:=mul_le_left hh he.1
    dsimp [w];grind
  have hy2 : ∀x,mixMean eps (fun y=>mixMean eps (fun z=>S x y z))≤
      w*w*meanM (fun y=>meanM (fun z=>S x y z))+eps*D*(w+1) := by
    intro x
    have h:=mixMean_mono eps he _ _ (hz x)
    rw [mixMean_scaled_add] at h
    have h2:=mul_le_left (hy x) hw.1
    grind
  have hx2:=mixMean_mono eps he _ _ hy2
  rw [mixMean_scaled_add] at hx2
  have hww:=OrderedRing.mul_nonneg hw.1 hw.1
  have h3:=mul_le_left hx hww
  have h4:=mul_le_left hM (OrderedRing.mul_nonneg hww hw.1)
  have hw2:w*w≤1 := by
    have h:=mul_le_left hw.2 hw.1
    grind
  have hw3:w*w*w≤1 := by
    have h:=mul_le_right hw2 hw.1
    grind
  have heD:=OrderedRing.mul_nonneg he.1 hD
  have h5:=mul_le_left (by grind : w*w+w+1≤3) heD
  grind

/-- Exact finite mixture lower for two independent vertices and any
nonnegative additive error. -/
theorem pair_mixture_lower {N:Nat}(eps m:K)(he:0≤eps∧eps≤1)
    (E:Vertex N→Vertex N→K)(hE:∀x y,0≤E x y)
    (hM:m≤meanM (fun x=>meanM (fun y=>E x y))):
    (1-eps)*(1-eps)*m≤mixMean eps (fun x=>mixMean eps (fun y=>E x y)) := by
  let w:=1-eps
  have hw:0≤w:=by dsimp [w];grind
  have hy:∀x,w*meanM (fun y=>E x y)≤mixMean eps (fun y=>E x y) := by
    intro x
    unfold mixMean
    have h:=OrderedRing.mul_nonneg he.1 (meanU_nonneg _ (hE x))
    dsimp [w];grind
  have hx:=mixMean_mono eps he _ _ hy
  rw [mixMean_scale] at hx
  have hh : w*meanM (fun x=>meanM (fun y=>E x y))≤mixMean eps (fun x=>meanM (fun y=>E x y)) := by
    unfold mixMean
    have hn:0≤meanU (fun x=>meanM (fun y=>E x y)) :=
      meanU_nonneg _ (fun x=>meanM_nonneg _ (fun y=>hE x y))
    have h:=OrderedRing.mul_nonneg he.1 hn
    dsimp [w];grind
  have h2:=mul_le_left hh hw
  have h3:=mul_le_left hM (OrderedRing.mul_nonneg hw hw)
  dsimp [w] at *
  grind

/-- Exact epsilon and diameter scaling in the manuscript. -/
def scaledDiameter (N:Nat):K := (nMark N)^2*((2*(N:K))+5)
def epsilon (N:Nat):K := 1/(3*scaledDiameter N)

theorem epsilon_budget (N:Nat)(hn:1≤N):
    0<(epsilon (K:=K) N) ∧ epsilon (K:=K) N<1 ∧
      3*epsilon (K:=K) N*scaledDiameter N=1 := by
  let D:K:=scaledDiameter N
  have hm:0<(nMark (K:=K) N):=nMark_pos N
  have hN:(1:K)≤(N:K):=by simpa only [Semiring.natCast_one] using (natCast_le (K:=K) hn)
  have hm4:(4:K)≤nMark N:=by unfold nMark;grind
  have hm2:0<(nMark (K:=K) N)^2:=GilbertQ7Core.sq_pos _ hm
  have hlen:0<2*(N:K)+5:=by grind
  have hD:0<D:=OrderedRing.mul_pos hm2 hlen
  have h3:0<3*D:=by grind
  have h3nz:3*D≠0:=by grind
  have hcan:=Field.div_mul_cancel (x:=(1:K)) h3nz
  have hD1:1<D := by
    have h1:=mul_le_right hm4 (by grind : 0≤nMark (K:=K) N)
    have h2:(16:K)≤(nMark (K:=K) N)^2:=by grind
    have h3:=mul_le_right h2 (by grind : 0≤2*(N:K)+5)
    dsimp [D,scaledDiameter]
    grind
  change 0<1/(3*D) ∧ 1/(3*D)<1 ∧ 3*(1/(3*D))*D=1
  have hpos:0<1/(3*D) := by
    by_cases h:0<1/(3*D)
    · exact h
    · have hh:=mul_le_right (by grind : 1/(3*D)≤0) (by grind : 0≤3*D)
      grind
  have hlt:1/(3*D)<1 := by
    by_cases h:1/(3*D)<1
    · exact h
    · have hh:=mul_le_right (by grind : 1≤1/(3*D)) (by grind : 0≤3*D)
      grind
  exact ⟨hpos,hlt,by grind⟩

#print axioms meanM_pair
#print axioms meanM_triple
#print axioms triple_mixture_upper
#print axioms pair_mixture_lower
#print axioms epsilon_budget
end R202Weighted
