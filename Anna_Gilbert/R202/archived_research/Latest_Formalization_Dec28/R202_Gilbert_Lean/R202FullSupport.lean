import R202WeightedBound
open Lean.Grind GilbertQ7Core R202Ambient R202Measure R202Weighted
set_option linter.unusedSectionVars false
namespace R202FullSupport
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast

def AmbientFourPoint {N:Nat}(t:Vertex N→Vertex N→K):Prop:=
  ∀i j k l,t i k+t j l≤t i j+t k l ∨ t i k+t j l≤t i l+t j k

noncomputable def scaledSlim {N:Nat}(T:∀i j k:Vertex N,AmbientTriangle i j k)
    (i j k:Vertex N):K:=(nMark N)^2*(ambientSlim (T i j k):K)
noncomputable def scaledError {N:Nat}(t:Vertex N→Vertex N→K)(i j:Vertex N):K :=
  absK ((nMark N)^2*(ambientDist i j:K)-t i j)

theorem scaledSlim_pointwise {N:Nat}(T:∀i j k:Vertex N,AmbientTriangle i j k)(i j k:Vertex N):
    scaledSlim (K:=K) T i j k≤scaledDiameter N := by
  unfold scaledSlim scaledDiameter
  have hb:=natCast_le (K:=K) (ambientSlim_bound (T i j k))
  have he:((2*N+5:Nat):K)=2*(N:K)+5 := by grind
  rw [he] at hb
  have hm:0≤(nMark (K:=K) N)^2:=by have := GilbertQ7Core.sq_pos _ (nMark_pos (K:=K) N);grind
  exact mul_le_left hb hm

theorem scaledSlim_marked_mean {N:Nat}(hn:1≤N)(T:∀i j k:Vertex N,AmbientTriangle i j k):
    meanM (fun x=>meanM (fun y=>meanM (fun z=>scaledSlim (K:=K) T x y z)))≤12 := by
  rw [meanM_triple]
  let Tm:∀i j k:Idx N,Triangle i j k:=fun i j k=>markedTriangle (T (mark i) (mark j) (mark k))
  have h:=bounded_slim_linear_error N hn Tm (fun _ _=>(0:K)) (by unfold FourPoint;intro;grind)
  unfold scaledSlim
  have he : (fun i:Idx N=>sumIdx (fun j=>sumIdx (fun k=>(nMark N)^2*(ambientSlim (T (mark i) (mark j) (mark k)):K))))=
      (fun i:Idx N=>sumIdx (fun j=>sumIdx (fun k=>(nMark N)^2*(slim (Tm i j k):K)))) := by
    funext i
    congr 1
  rw [he]
  exact h.1

theorem scaledError_marked_mean {N:Nat}(hn:1≤N)(t:Vertex N→Vertex N→K)(ht:AmbientFourPoint t):
    nMark N≤meanM (fun x=>meanM (fun y=>scaledError t x y)) := by
  rw [meanM_pair]
  let tm:Idx N→Idx N→K:=fun i j=>t (mark i) (mark j)
  have htm:FourPoint tm:=fun i j k l=>ht (mark i) (mark j) (mark k) (mark l)
  have h:=scaled_total_error N hn tm htm
  unfold scaledError
  have he : (fun i:Idx N=>sumIdx (fun j=>absK ((nMark N)^2*(ambientDist (mark i) (mark j):K)-t (mark i) (mark j))))=
      (fun i:Idx N=>sumIdx (fun j=>absK ((nMark N)^2*d i j-tm i j))) := by
    funext i
    congr 1
    funext j
    rw [ambientDist_marked]
    rfl
  rw [he]
  exact h

/-- Principal full-support weighted-measure corollary on the actual finite
ladder, for all ambient geodesic choices and every ambient four-point fit.
This is the written corollary of R202 now derived from actual finite graph
distances, marked theorem, sampling bijection and exact mixture estimates. -/
theorem full_support_weighted_obstruction (N:Nat)(hn:1≤N):
    let eps:K:=epsilon N
    0<eps ∧ eps<1 ∧
    mixMean eps (fun _:Vertex N=>(1:K))=1 ∧
    (∀v:Vertex N,∃i:Sample N,sampleVertex i=v ∧ 0<sampleWeight eps i ∧
      ∀j:Sample N,sampleVertex j=v→j=i) ∧
    ∀(T:∀i j k:Vertex N,AmbientTriangle i j k)(t:Vertex N→Vertex N→K),
      AmbientFourPoint t→
      mixMean eps (fun x=>mixMean eps (fun y=>mixMean eps (fun z=>scaledSlim (K:=K) T x y z)))≤13 ∧
      (1-eps)*(1-eps)*nMark N≤mixMean eps (fun x=>mixMean eps (fun y=>scaledError t x y)) := by
  dsimp only
  let eps:K:=epsilon N
  have he:=epsilon_budget (K:=K) N hn
  have he' : 0≤eps ∧ eps≤1 := by change 0≤epsilon N ∧ epsilon N≤1;grind
  have hsupport:=actual_full_support (N:=N) eps ⟨he.1,he.2.1⟩
  refine ⟨he.1,he.2.1,hsupport.1,hsupport.2,?_⟩
  intro T t ht
  have hD:0≤(scaledDiameter (K:=K) N) := by
    have hm:0<(nMark (K:=K) N)^2:=GilbertQ7Core.sq_pos _ (nMark_pos N)
    have hn0:(0:K)≤(N:K):=by simpa only [Semiring.natCast_zero] using (natCast_le (K:=K) (Nat.zero_le N))
    exact OrderedRing.mul_nonneg (by grind : (0:K)≤(nMark N)^2) (by grind : 0≤2*(N:K)+5)
  have hS:=triple_mixture_upper eps (scaledDiameter N) he' hD (scaledSlim T)
    (scaledSlim_pointwise T) (scaledSlim_marked_mean hn T)
  have hE:=pair_mixture_lower eps (nMark N) he' (scaledError t)
    (fun i j=>abs_nonneg _) (scaledError_marked_mean hn t ht)
  refine ⟨?_,hE⟩
  have heq:3*eps*scaledDiameter N=1:=he.2.2
  grind

#print axioms scaledSlim_marked_mean
#print axioms scaledError_marked_mean
#print axioms full_support_weighted_obstruction
end R202FullSupport
