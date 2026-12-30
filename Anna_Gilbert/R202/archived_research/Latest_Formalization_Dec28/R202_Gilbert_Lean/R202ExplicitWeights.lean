import R202ParentTree
open Lean.Grind GilbertQ7Core R202Ambient R202Measure R202Weighted R202FullSupport R202Parent R202Tree
set_option linter.unusedSectionVars false
namespace R202Weights
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast

def sumSample {N:Nat}(f:Sample N→K):K :=
  sumIdx (fun i=>f (.inl i))+sumUnmark (fun i=>f (.inr i))

/-- Literal weighted finite vertex sum equals the normalized mixture.
This closes the explicit probability-weight interpretation. -/
theorem explicit_weight_mean {N:Nat}(eps:K)(f:Vertex N→K):
    sumSample (fun i=>sampleWeight eps i*f (sampleVertex i))=mixMean eps f := by
  unfold sumSample sampleWeight sampleVertex mixMean meanM meanU
  rw [sumIdx_scale,sumUnmark_scale]
  simp only [Field.div_eq_mul_inv]
  grind

theorem total_weight_one {N:Nat}(eps:K):
    sumSample (fun i:Sample N=>sampleWeight eps i)=1 := by
  have h:=explicit_weight_mean (N:=N) eps (fun _=>(1:K))
  rw [mixMean_const] at h
  have he : (fun i:Sample N=>sampleWeight eps i*1)=(fun i=>sampleWeight eps i) := by funext i;grind
  rw [he] at h
  exact h

theorem explicit_weight_pair {N:Nat}(eps:K)(f:Vertex N→Vertex N→K):
    sumSample (fun i=>sampleWeight eps i*sumSample (fun j=>sampleWeight eps j*f (sampleVertex i) (sampleVertex j)))=
      mixMean eps (fun x=>mixMean eps (fun y=>f x y)) := by
  have he : (fun i:Sample N=>sampleWeight eps i*sumSample (fun j=>sampleWeight eps j*f (sampleVertex i) (sampleVertex j)))=
      (fun i:Sample N=>sampleWeight eps i*mixMean eps (fun y=>f (sampleVertex i) y)) := by
    funext i;rw [explicit_weight_mean]
  rw [he]
  exact explicit_weight_mean eps (fun x=>mixMean eps (fun y=>f x y))

theorem explicit_weight_triple {N:Nat}(eps:K)(f:Vertex N→Vertex N→Vertex N→K):
    sumSample (fun i=>sampleWeight eps i*sumSample (fun j=>sampleWeight eps j*
      sumSample (fun k=>sampleWeight eps k*f (sampleVertex i) (sampleVertex j) (sampleVertex k))))=
      mixMean eps (fun x=>mixMean eps (fun y=>mixMean eps (fun z=>f x y z))) := by
  have he : (fun i:Sample N=>sampleWeight eps i*sumSample (fun j=>sampleWeight eps j*
      sumSample (fun k=>sampleWeight eps k*f (sampleVertex i) (sampleVertex j) (sampleVertex k))))=
      (fun i:Sample N=>sampleWeight eps i*mixMean eps (fun y=>mixMean eps (fun z=>f (sampleVertex i) y z))) := by
    funext i;rw [explicit_weight_pair]
  rw [he]
  exact explicit_weight_mean eps (fun x=>mixMean eps (fun y=>mixMean eps (fun z=>f x y z)))

/-- Complete finite full-support weighted theorem in literal iid sample
weight sums for parent-tree fits. -/
theorem weighted_parent_tree_actual_sums (N:Nat)(hn:1≤N)
    (Tg:∀i j k:Vertex N,AmbientTriangle i j k)
    {T:Type}[DecidableEq T](P:ParentTree T)(vertices:List T)(weight:T→K)
    (hw:∀e∈vertices,0≤weight e)(embed:Vertex N→T):
    let eps:K:=epsilon N
    (∀i:Sample N,0<sampleWeight eps i) ∧ sumSample (fun i:Sample N=>sampleWeight eps i)=1 ∧
    (∀v:Vertex N,∃i:Sample N,sampleVertex i=v ∧ ∀j:Sample N,sampleVertex j=v→j=i) ∧
    sumSample (fun i=>sampleWeight eps i*sumSample (fun j=>sampleWeight eps j*
      sumSample (fun k=>sampleWeight eps k*scaledSlim (K:=K) Tg (sampleVertex i) (sampleVertex j) (sampleVertex k))))≤13 ∧
    (1-eps)*(1-eps)*nMark N≤sumSample (fun i=>sampleWeight eps i*sumSample (fun j=>sampleWeight eps j*
      scaledError (fun u v=>treeDist (toRootPaths P) vertices weight (embed u) (embed v))
        (sampleVertex i) (sampleVertex j))) := by
  dsimp only
  let eps:K:=epsilon N
  have hE:=epsilon_budget (K:=K) N hn
  have h:=full_support_parent_tree_obstruction N hn Tg P vertices weight hw embed
  refine ⟨sampleWeight_positive eps ⟨hE.1,hE.2.1⟩,total_weight_one eps,?_,?_,?_⟩
  · intro v
    obtain ⟨i,hi⟩:=sampleVertex_surj v
    exact ⟨i,hi,fun j hj=>sampleVertex_inj j i (hj.trans hi.symm)⟩
  · rw [explicit_weight_triple]
    exact h.1
  · rw [explicit_weight_pair]
    exact h.2

#print axioms explicit_weight_mean
#print axioms total_weight_one
#print axioms weighted_parent_tree_actual_sums
end R202Weights
