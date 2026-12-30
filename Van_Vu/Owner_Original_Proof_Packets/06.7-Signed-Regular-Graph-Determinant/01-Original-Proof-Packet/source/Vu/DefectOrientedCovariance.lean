import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/- Exact independent oriented-edge sampling on a finite regular simple
graph. This is an actual finite stochastic component of the determinant
transport, with no graph randomness or limiting claim hidden in it. -/
namespace Vu.DefectOrientedCovariance
open Finset Matrix
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (d : ℕ)

def edgeSum (f : V → V → ℂ) : ℂ :=
  ∑ a, ∑ b ∈ G.neighborFinset a, f a b

def edgeAverage (f : V → V → ℂ) : ℂ :=
  edgeSum G f / (d : ℂ) / (Fintype.card V : ℂ)

def endpoint (i : Bool) (a b : V) : V := if i then b else a

def kernel (i j : Bool) : Matrix V V ℂ := fun a b =>
  if i=j then (if a=b then 1 else 0)
  else (if G.Adj a b then (d : ℂ)⁻¹ else 0)

omit [DecidableEq V] in
lemma edgeSum_swap (f : V → V → ℂ) :
    edgeSum G (fun a b => f b a) = edgeSum G f := by
  unfold edgeSum
  simp_rw [G.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  by_cases h : G.Adj a b
  · have h' : G.Adj b a := G.symm h
    simp [h,h']
  · have h' : ¬G.Adj b a := fun hh => h (G.symm hh)
    simp [h,h']

omit [DecidableEq V] in
lemma edgeSum_const (hregular : ∀ a, G.degree a=d) (f : V→ℂ) :
    edgeSum G (fun a _ => f a) = (d:ℂ)*∑ a, f a := by
  unfold edgeSum
  simp_rw [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree, hregular]
  rw [mul_sum]

omit [DecidableEq V] in
lemma edgeAverage_one (hregular : ∀ a, G.degree a=d) (hd : d>0)
    (hn : Fintype.card V>0) :
    edgeAverage G d (fun _ _ => 1)=1 := by
  have hd' : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have hn' : (Fintype.card V:ℂ)≠0 := by exact_mod_cast hn.ne'
  unfold edgeAverage
  rw [edgeSum_const G d hregular (fun _ => 1)]
  simp only [sum_const,nsmul_eq_mul,card_univ,mul_one]
  field_simp [hd',hn']

omit [DecidableEq V] in
lemma edgeAverage_swap (f : V→V→ℂ) :
    edgeAverage G d (fun a b =>f b a) = edgeAverage G d f := by
  unfold edgeAverage
  rw [edgeSum_swap]

lemma same_endpoint (hregular : ∀ a, G.degree a=d) (hd : d>0)
    (f : V→V→ℂ) :
    edgeAverage G d (fun a _ => f a a) =
       (∑ a, ∑ b, (if a=b then (1:ℂ) else 0)*f a b)/(Fintype.card V:ℂ) := by
  have hd' : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  unfold edgeAverage
  rw [edgeSum_const G d hregular (fun a=>f a a)]
  rw [mul_div_cancel_left₀ _ hd']
  congr 1
  apply sum_congr rfl
  intro a ha
  simp [ite_mul]

omit [DecidableEq V] in
lemma opposite_endpoint (f : V→V→ℂ) :
    edgeAverage G d f =
       (∑ a, ∑ b, (if G.Adj a b then (d:ℂ)⁻¹ else 0)*f a b)/(Fintype.card V:ℂ) := by
  unfold edgeAverage edgeSum
  simp_rw [G.neighborFinset_eq_filter, Finset.sum_filter]
  congr 1
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [sum_mul]
  apply sum_congr rfl
  intro b hb
  by_cases h : G.Adj a b <;> simp [h,mul_comm]

/-- Exact joint kernel of the two selected endpoints of a uniformly sampled
oriented edge, normalized by the actual regular-graph count N*d. -/
theorem endpoint_joint (hregular : ∀ a, G.degree a=d) (hd : d>0)
    (f : V→V→ℂ) (i j : Bool) :
    edgeAverage G d (fun a b => f (endpoint i a b) (endpoint j a b)) =
      (∑ a, ∑ b, kernel G d i j a b * f a b)/(Fintype.card V:ℂ) := by
  cases i <;> cases j
  · simpa [endpoint,kernel] using same_endpoint G d hregular hd f
  · simpa [endpoint,kernel] using opposite_endpoint G d f
  · calc
      _ = edgeAverage G d f := edgeAverage_swap G d f
      _ = _ := by simpa [kernel] using opposite_endpoint G d f
  · calc
      _ = edgeAverage G d (fun a _ => f a a) :=
        edgeAverage_swap G d (fun a _ => f a a)
      _ = _ := by simpa [kernel] using same_endpoint G d hregular hd f

/-- Two independently sampled oriented edges: exact covariance in the
joint endpoint kernels. The right side is a finite matrix contraction. -/
theorem iid_endpoint_covariance (hregular : ∀ a, G.degree a=d) (hd : d>0)
    (K L : Matrix V V ℂ) (i i' j j' : Bool) :
    edgeAverage G d (fun a b =>
      edgeAverage G d (fun c e =>
        K (endpoint i a b) (endpoint j c e) *
        L (endpoint i' a b) (endpoint j' c e))) =
    (∑ a, ∑ b, kernel G d i i' a b *
       ((∑ c, ∑ e, kernel G d j j' c e * (K a c * L b e)) /
            (Fintype.card V:ℂ))) / (Fintype.card V:ℂ) := by
  calc
    _ = edgeAverage G d (fun a b =>
        (∑ c, ∑ e, kernel G d j j' c e *
          (K (endpoint i a b) c * L (endpoint i' a b) e)) /
            (Fintype.card V:ℂ)) := by
      congr 1
      funext a b
      exact endpoint_joint G d hregular hd
        (fun c e => K (endpoint i a b) c * L (endpoint i' a b) e) j j'
    _ = _ := endpoint_joint G d hregular hd
      (fun a b => (∑ c, ∑ e, kernel G d j j' c e * (K a c * L b e)) /
        (Fintype.card V:ℂ)) i i'

omit [DecidableEq V] in
theorem endpoint_mean (hregular : ∀ a, G.degree a=d) (hd : d>0)
    (f : V→ℂ) (i : Bool) :
    edgeAverage G d (fun a b => f (endpoint i a b)) =
      (∑ a, f a)/(Fintype.card V:ℂ) := by
  have hd' : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have hfirst : edgeAverage G d (fun a _ => f a) =
      (∑ a, f a)/(Fintype.card V:ℂ) := by
    unfold edgeAverage
    rw [edgeSum_const G d hregular f, mul_div_cancel_left₀ _ hd']
  cases i
  · exact hfirst
  · calc
      _ = edgeAverage G d (fun a _ => f a) :=
        edgeAverage_swap G d (fun a _ => f a)
      _ = _ := hfirst

/- For a matrix with constant row sums, averaging an entry over independent
oriented-edge endpoints gives the row sum divided by N. Substitution
r=1/(d-z) is the regular-graph resolvent mean. -/
omit [DecidableEq V] in
theorem iid_entry_mean (hregular : ∀ a, G.degree a=d) (hd : d>0)
    (hn : Fintype.card V>0) (K : Matrix V V ℂ) (r : ℂ)
    (hrow : ∀ a, ∑ b, K a b=r) (i j : Bool) :
    edgeAverage G d (fun a b =>
      edgeAverage G d (fun c e => K (endpoint i a b) (endpoint j c e))) =
      r/(Fintype.card V:ℂ) := by
  have hn' : (Fintype.card V:ℂ)≠0 := by exact_mod_cast hn.ne'
  calc
    _ = edgeAverage G d (fun _ _ => r/(Fintype.card V:ℂ)) := by
      congr 1
      funext a b
      rw [endpoint_mean G d hregular hd (fun c=>K (endpoint i a b) c) j, hrow]
    _ = (∑ _a : V, r/(Fintype.card V:ℂ))/(Fintype.card V:ℂ) :=
      endpoint_mean G d hregular hd (fun _=>r/(Fintype.card V:ℂ)) false
    _ = _ := by simp only [sum_const,nsmul_eq_mul,card_univ]; field_simp

/- The kernel contraction equals the trace of the expected four-factor
matrix product. This form uses T-transpose and L-transpose so it holds
without imposing symmetry; for graph endpoint kernels both are symmetric. -/
omit [DecidableEq V] in
theorem kernel_trace (T U K L : Matrix V V ℂ) :
    (∑ a, ∑ b, T a b * ∑ c, ∑ e, U c e * (K a c * L b e)) =
      trace (T.transpose * K * U * L.transpose) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  unfold trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro e he
  ring

omit [Fintype V] in
lemma kernel_symmetric (i j : Bool) : (kernel G d i j).transpose =
    kernel G d i j := by
  ext a b
  rcases eq_or_ne i j with h|h
  · simp only [kernel,h,if_true,Matrix.transpose_apply]
    by_cases h' : a=b
    · simp [h']
    · simp [h',Ne.symm h']
  · simp only [kernel,h,if_false,Matrix.transpose_apply]
    by_cases h' : G.Adj a b
    · have h'' : G.Adj b a := G.symm h'
      simp [h',h'']
    · have h'' : ¬G.Adj b a := fun hh => h' (G.symm hh)
      simp [h',h'']

/-- In the symmetric-resolvent situation the exact iid expectation is
N^{-2} tr(T K T' L), with T chosen by the endpoint indices. -/
theorem iid_covariance_trace (hregular : ∀ a, G.degree a=d) (hd : d>0)
    (K L : Matrix V V ℂ) (hL : L.transpose=L) (i i' j j' : Bool) :
    edgeAverage G d (fun a b =>
       edgeAverage G d (fun c e =>
         K (endpoint i a b) (endpoint j c e) *
         L (endpoint i' a b) (endpoint j' c e))) =
    trace (kernel G d i i' * K * kernel G d j j' * L) /
      (Fintype.card V:ℂ)^2 := by
  rw [iid_endpoint_covariance G d hregular hd K L i i' j j']
  have heq :
      (∑ a, ∑ b, kernel G d i i' a b *
        ((∑ c, ∑ e, kernel G d j j' c e * (K a c * L b e))/(Fintype.card V:ℂ))) =
      (∑ a, ∑ b, kernel G d i i' a b *
        ∑ c, ∑ e, kernel G d j j' c e * (K a c * L b e))/(Fintype.card V:ℂ) := by
    simp only [div_eq_mul_inv,sum_mul,mul_assoc]
  rw [heq, kernel_trace, kernel_symmetric, hL, div_div, pow_two]

def complexAdj : Matrix V V ℂ :=
  fun a b => if G.Adj a b then 1 else 0

omit [DecidableEq V] in
lemma adjacency_row_sum (hregular : ∀ a, G.degree a=d) (a : V) :
    ∑ b, complexAdj G a b = (d:ℂ) := by
  unfold complexAdj
  rw [← Finset.sum_filter]
  rw [← G.neighborFinset_eq_filter]
  simp [hregular]

/-- The row-sum formula of the regular graph resolvent is a consequence
of the actual adjacency row sums and its right-inverse equation. -/
theorem resolvent_row_sum (hregular : ∀ a, G.degree a=d)
    (K : Matrix V V ℂ) (z : ℂ) (hz : (d:ℂ)-z ≠ 0)
    (hinv : K * (complexAdj G - z • (1 : Matrix V V ℂ)) = 1) (a : V) :
    ∑ b, K a b = 1/((d:ℂ)-z) := by
  have hr (c : V) :
      ∑ b, (complexAdj G - z • (1 : Matrix V V ℂ)) c b = (d:ℂ)-z := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, adjacency_row_sum G d hregular]
    simp [Matrix.one_apply]
  have hh : (∑ b, (K * (complexAdj G - z • (1 : Matrix V V ℂ))) a b) =
      (∑ c, K a c)*((d:ℂ)-z) := by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← Finset.mul_sum,hr]
    rw [← Finset.sum_mul]
  rw [hinv] at hh
  have hOne : (∑ b, (1 : Matrix V V ℂ) a b)=1 := by simp [Matrix.one_apply]
  rw [hOne] at hh
  exact (eq_div_iff hz).2 hh.symm

theorem iid_resolvent_mean (hregular : ∀ a, G.degree a=d) (hd : d>0)
    (hn : Fintype.card V>0) (K : Matrix V V ℂ) (z : ℂ) (hz : (d:ℂ)-z ≠ 0)
    (hinv : K * (complexAdj G - z • (1 : Matrix V V ℂ)) = 1) (i j : Bool) :
    edgeAverage G d (fun a b =>
      edgeAverage G d (fun c e => K (endpoint i a b) (endpoint j c e))) =
      1/((Fintype.card V:ℂ)*((d:ℂ)-z)) := by
  rw [iid_entry_mean G d hregular hd hn K (1/((d:ℂ)-z))
    (resolvent_row_sum G d hregular K z hz hinv) i j, div_div, mul_comm]

omit [Fintype V] [DecidableEq V] in
lemma complexAdj_symmetric : (complexAdj G).transpose=complexAdj G := by
  ext a b
  by_cases h : G.Adj a b
  · have h' : G.Adj b a := G.symm h
    simp [complexAdj,Matrix.transpose_apply,h,h']
  · have h' : ¬G.Adj b a := fun hh=>h (G.symm hh)
    simp [complexAdj,Matrix.transpose_apply,h,h']

omit [Fintype V] [DecidableEq V] in
lemma complexAdj_hermitian : Matrix.conjTranspose (complexAdj G)=complexAdj G := by
  ext a b
  by_cases h : G.Adj a b
  · have h' : G.Adj b a := G.symm h
    simp [complexAdj,Matrix.conjTranspose_apply,h,h']
  · have h' : ¬G.Adj b a := fun hh=>h (G.symm hh)
    simp [complexAdj,Matrix.conjTranspose_apply,h,h']

/-- Right inverse to an actual symmetric adjacency shift is symmetric. -/
theorem resolvent_symmetric (K : Matrix V V ℂ) (z : ℂ)
    (hK : K * (complexAdj G - z • (1:Matrix V V ℂ)) = 1) :
    K.transpose=K := by
  have ht := congrArg Matrix.transpose hK
  have hL : (complexAdj G - z • (1:Matrix V V ℂ))*K.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_smul,
      Matrix.transpose_one,complexAdj_symmetric] using ht
  calc
    K.transpose=1*K.transpose := (one_mul _).symm
    _ = (K*(complexAdj G - z • (1:Matrix V V ℂ)))*K.transpose := by rw [hK]
    _ = K := by rw [Matrix.mul_assoc,hL,mul_one]

theorem iid_actual_resolvent_covariance (hregular : ∀ a, G.degree a=d) (hd : d>0)
    (K L : Matrix V V ℂ) (v : ℂ)
    (hL : L*(complexAdj G-v • (1:Matrix V V ℂ))=1) (i i' j j' : Bool) :
    edgeAverage G d (fun a b =>
       edgeAverage G d (fun c e =>
         K (endpoint i a b) (endpoint j c e) *
         L (endpoint i' a b) (endpoint j' c e))) =
    trace (kernel G d i i' * K * kernel G d j j' * L) /
      (Fintype.card V:ℂ)^2 :=
  iid_covariance_trace G d hregular hd K L (resolvent_symmetric G L v hL) i i' j j'

/- Actual second moments of scaled orthonormal graph eigenvector marks:
same endpoint gives c, opposite endpoints gives lambda*c/d. The input
vectors are scaled to inner product N*c and y obeys the neighbor-sum
eigenvalue equation. This covers split-edge fourth moment factors
without a graph-randomness assumption. -/
omit [DecidableEq V] in
theorem wave_second_moment (hregular : ∀ a, G.degree a=d)
    (hd : d>0) (hn : Fintype.card V>0) (x y : V→ℂ) (c lam : ℂ)
    (hxy : ∑ a, x a*y a=(Fintype.card V:ℂ)*c)
    (hy : ∀ a, ∑ b ∈ G.neighborFinset a, y b=lam*y a)
    (i j : Bool) :
    edgeAverage G d (fun a b => x (endpoint i a b)*y (endpoint j a b)) =
        if i=j then c else lam*c/(d:ℂ) := by
  have hd' : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have hn' : (Fintype.card V:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hs (i : Bool) :
      edgeAverage G d (fun a b=>x (endpoint i a b)*y (endpoint i a b))=c := by
    rw [endpoint_mean G d hregular hd (fun a=>x a*y a) i,hxy,
      mul_div_cancel_left₀ _ hn']
  have ho : edgeAverage G d (fun a b=>x a*y b)=lam*c/(d:ℂ) := by
    unfold edgeAverage edgeSum
    have heq : (∑ a,∑ b ∈ G.neighborFinset a, x a*y b) =
        lam*((Fintype.card V:ℂ)*c) := by
      calc
        _ = ∑ a, x a*(∑ b ∈ G.neighborFinset a,y b) := by simp [mul_sum]
        _ = ∑ a, lam*(x a*y a) := by
          apply sum_congr rfl
          intro a ha
          rw [hy]
          ring
        _ = _ := by rw [← mul_sum,hxy]
    rw [heq]
    field_simp [hd',hn']
    ring
  cases i <;> cases j
  · simpa using hs false
  · simpa [endpoint] using ho
  · calc
      _ = edgeAverage G d (fun a b=>x a*y b) :=
        edgeAverage_swap G d (fun a b=>x a*y b)
      _ = _ := by simpa using ho
  · simpa using hs true

omit [DecidableEq V] in
theorem independent_edge_product (f g : V→V→ℂ) :
    edgeAverage G d (fun a b => edgeAverage G d (fun c e=>f a b*g c e)) =
      edgeAverage G d f * edgeAverage G d g := by
  have hmul (r : ℂ) (u : V→V→ℂ) :
      edgeAverage G d (fun a b=>r*u a b) = r*edgeAverage G d u := by
    unfold edgeAverage edgeSum
    have hs : (∑ a,∑ b ∈ G.neighborFinset a,r*u a b) =
        r*(∑ a,∑ b ∈ G.neighborFinset a,u a b) := by
      simp only [mul_sum]
    rw [hs]
    ring
  calc
    _ = edgeAverage G d (fun a b=>f a b*edgeAverage G d g) := by
      congr 1
      funext a b
      exact hmul (f a b) g
    _ = edgeAverage G d (fun a b=>edgeAverage G d g*f a b) := by
      congr 1
      funext a b
      ring
    _ = _ := by rw [hmul,mul_comm]

#print axioms edgeAverage_one
#print axioms endpoint_joint
#print axioms iid_endpoint_covariance
#print axioms iid_entry_mean
#print axioms kernel_trace
#print axioms kernel_symmetric
#print axioms iid_covariance_trace
#print axioms adjacency_row_sum
#print axioms resolvent_row_sum
#print axioms iid_resolvent_mean
#print axioms complexAdj_symmetric
#print axioms complexAdj_hermitian
#print axioms resolvent_symmetric
#print axioms iid_actual_resolvent_covariance
#print axioms wave_second_moment
#print axioms independent_edge_product
end
end Vu.DefectOrientedCovariance
