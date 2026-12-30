import GaussianMetropolis
namespace MetropolisRecurrence
open Lean.Grind GaussianMetropolis
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast
theorem lazy_decrease (lam:K)(h:-1≤lam∧lam≤1):
    (1-lam)/2≤1-((1+lam)/2)*((1+lam)/2):=by
  have hp:=OrderedRing.mul_nonneg (show 0≤1-lam by grind) (show 0≤1+lam by grind)
  grind
theorem acceptance_tail (out inner tau alpha E delta:K)
    (hT:0<tau)(hAlpha:0<alpha)(hE:0<E)
    (ho:out≤delta/2)(hi:inner≤tau*alpha*E)(ht:tau=delta/(2*alpha*E)):
    out+inner≤delta:=by
  have hne:(2*alpha*E)≠0:=by
    have H:=OrderedRing.mul_pos (show 0<(2:K) by grind) hAlpha
    have I:=OrderedRing.mul_pos H hE
    grind
  have H:tau*alpha*E=delta/2:=by rw[ht];grind
  grind
theorem proximal_heat_product (C t U dU grad:K)
    (_hC:0<C)(_ht:0≤t)(hP:U≤(C+t)*grad)(hD:dU= -grad):
    U+(C+t)*dU≤0:=by
  rw [hD]
  have eq:(C+t)*(-grad)=-((C+t)*grad):=by grind
  rw [eq]
  grind
theorem heat_contraction (C h v u:K)(hC:0<C)(hh:0≤h)
    (hDecreasing:(C+h)*u≤C*v):
    u≤(C*v)/(C+h):=by
  have p:0<C+h:=by grind
  apply mul_cancel_pos _ _ (C+h) p
  have eq:(C+h)*(C*v/(C+h))=C*v:=by grind
  rw [eq]
  exact hDecreasing
theorem proximal_gap (C h v u:K)(hC:0<C)(hh:0<h)
    (hDecreasing:(C+h)*u≤C*v):
    h*v/(C+h)≤v-u:=by
  have p:0<C+h:=by grind
  apply mul_cancel_pos _ _ (C+h) p
  have eq:(C+h)*(h*v/(C+h))=h*v:=by grind
  rw [eq]
  grind
theorem recurrence_step (C h M alpha E v vnext A P R delta tau:K)
    (hC:0<C)(hh:0<h)(hM:0<M)(hA:0<alpha)(hE:0<E)(_hv:0<v)
    (hdelta:delta=h*v/((C+h)*M*M))
    (htau:tau=delta/(2*E*alpha))
    (ht:0<tau)
    (hprox:h*v/(C+h)≤P)
    (hcompare:P≤R/tau+M*M*A/2)
    (htail:A≤delta)
    (hDecrease:R/2≤v-vnext):
    vnext≤v-h*h*v*v/(8*E*alpha*(C+h)*(C+h)*M*M):=by
  have hCh:0<C+h:=by grind
  have hMM:0<M*M:=OrderedRing.mul_pos hM hM
  have hCM:0<(C+h)*M*M:=by
    have k:=OrderedRing.mul_pos hCh hM
    exact OrderedRing.mul_pos k hM
  have hD:M*M*delta=h*v/(C+h):=by
    rw [hdelta]
    have z:((C+h)*M*M)≠0:=by grind
    have q:(C+h)≠0:=by grind
    have eq:((C+h)*M*M)*(((C+h)*M*M)⁻¹)=1:=by grind
    have eq2:(C+h)*(C+h)⁻¹=1:=by grind
    grind
  have bound:=OrderedRing.mul_le_mul_of_nonneg_left htail (show 0≤M*M by grind)
  have hHalf:h*v/(C+h)/2≤R/tau:=by grind
  have hh1:=OrderedRing.mul_le_mul_of_nonneg_left hHalf (show 0≤tau by grind)
  have eq:tau*(R/tau)=R:=by grind
  rw [eq] at hh1
  have hcoef:tau*(h*v/(C+h)/2)/2=h*h*v*v/(8*E*alpha*(C+h)*(C+h)*M*M):=by
    let D:=8*E*alpha*(C+h)*(C+h)*M*M
    have hDen:0<D:=by
      have x0:=OrderedRing.mul_pos (show 0<(8:K) by grind) hE
      have x1:=OrderedRing.mul_pos x0 hA
      have x2:=OrderedRing.mul_pos x1 hCh
      have x3:=OrderedRing.mul_pos x2 hCh
      have x4:=OrderedRing.mul_pos x3 hM
      exact OrderedRing.mul_pos x4 hM
    have h2EA:0<2*E*alpha:=by
      have x:=OrderedRing.mul_pos (show 0<(2:K) by grind) hE
      exact OrderedRing.mul_pos x hA
    have d1:(2*E*alpha)*tau=delta:=by rw [htau];grind
    have d2:((C+h)*M*M)*delta=h*v:=by rw [hdelta];grind
    have d3:(C+h)*(h*v/(C+h))=h*v:=by grind
    have F:D*(tau*(h*v/(C+h)/2)/2)=((C+h)*M*M)*((2*E*alpha)*tau)*((C+h)*(h*v/(C+h))):=by
      dsimp [D];grind
    rw [d1,d2,d3] at F
    have dn:D≠0:=by grind
    have di:D*D⁻¹=1:=by grind
    have G:D*(h*h*v*v/D)=h*h*v*v:=by
      have Q:h*h*v*v/D=h*h*v*v*D⁻¹:=by grind
      rw [Q]
      have eq:D*(h*h*v*v*D⁻¹)=(h*h*v*v)*(D*D⁻¹):=by grind
      rw [eq,di]
      grind
    have E1:D*(tau*(h*v/(C+h)/2)/2)=D*(h*h*v*v/D):=by
      rw [F,G]
      grind
    have L:=mul_cancel_pos _ _ D hDen (show D*(tau*(h*v/(C+h)/2)/2)≤D*(h*h*v*v/D) by grind)
    have Rr:=mul_cancel_pos _ _ D hDen (show D*(h*h*v*v/D)≤D*(tau*(h*v/(C+h)/2)/2) by grind)
    change tau*(h*v/(C+h)/2)/2=h*h*v*v/D
    grind
  have hhalf2:tau*(h*v/(C+h)/2)/2≤R/2:=by grind
  rw [hcoef] at hhalf2
  grind
theorem reciprocal_step (v w c:K)(hv:0<v)(hw:0<w)(hc:0≤c)(h:w≤v-c*v*v):
    v⁻¹+c≤w⁻¹:=by
  have v0:0≤v*v:=square_nonneg v
  have cv:=OrderedRing.mul_nonneg hc v0
  have wv:w≤v:=by grind
  have p:0<w*v:=OrderedRing.mul_pos hw hv
  apply mul_cancel_pos _ _ (w*v) p
  have A:(w*v)*(v⁻¹+c)=w+c*w*v:=by grind
  have B:(w*v)*w⁻¹=v:=by grind
  rw [A,B]
  have cvn:0≤c*v:=OrderedRing.mul_nonneg hc (show 0≤v by grind)
  have HH:=OrderedRing.mul_le_mul_of_nonneg_right wv cvn
  grind
theorem reciprocal_telescope (v:Nat→K)(c:K)(T:Nat)
    (hp:∀j,j≤T→0<v j)(hc:0≤c)
    (h:∀j,j<T→v (j+1)≤v j-c*v j*v j):
    (v 0)⁻¹+(T:K)*c≤(v T)⁻¹:=by
  induction T with
  | zero => grind
  | succ T ih =>
    have I:=ih (fun j hj=>hp j (by omega)) (fun j hj=>h j (by omega))
    have R:=reciprocal_step (v T) (v (T+1)) c (hp T (by omega)) (hp (T+1) (by omega)) hc (h T (by omega))
    have cast:((T+1:Nat):K)=(T:K)+1:=by grind
    rw [cast]
    grind
end MetropolisRecurrence
#print axioms MetropolisRecurrence.lazy_decrease
#print axioms MetropolisRecurrence.acceptance_tail
#print axioms MetropolisRecurrence.proximal_heat_product
#print axioms MetropolisRecurrence.proximal_gap
#print axioms MetropolisRecurrence.recurrence_step
#print axioms MetropolisRecurrence.reciprocal_telescope
