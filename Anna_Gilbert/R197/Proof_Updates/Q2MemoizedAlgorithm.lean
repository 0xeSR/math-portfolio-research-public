import Q2PrunedAlgorithm
namespace GilbertQ2MemoizedAlgorithm
open GilbertQ2JointReplay Q2ReachTable Q2RetainedActual GilbertQ2PermutationBridge GilbertQ2PrunedAlgorithm
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Table := List (Nat×List P)
def lookup : Table→Nat→List P
  | [],_=>[]
  | (a,b)::t,l=>if a=l then b else lookup t l

def tabulate (labels:List Nat) (f:Nat→List P) : Table := labels.map (fun l=>(l,f l))

theorem lookup_tabulate (labels:List Nat) (f:Nat→List P) (l:Nat) (h:l∈labels) :
    lookup (tabulate labels f) l=f l := by
  induction labels with
  | nil=>simp at h
  | cons a t ih=>
    by_cases ha:a=l
    · subst a; simp [lookup,tabulate]
    · have ht:l∈t:=by rcases List.mem_cons.mp h with he|he; exact False.elim (ha he.symm); exact he
      change (if a=l then f a else lookup (tabulate t f) l)=f l
      rw [if_neg ha,ih ht]

theorem candidates_congr (K:Int) (s:Schedule) (p:Perm) (t l:Nat) (f g:Nat→List P)
    (h:∀ j∈s.labels t,f j=g j) : candidates K s p f t l=candidates K s p g t l := by
  unfold candidates
  let F:=fun lab:Nat=>(s.choices t lab l).flatMap fun a=>((f lab).filter fun r=>decide (legal r (GilbertQ2TraceOpBridge.convert (GilbertQ2PermutationBridge.permOp p a)))).map fun r=>advance K r (GilbertQ2TraceOpBridge.convert (GilbertQ2PermutationBridge.permOp p a))
  let G:=fun lab:Nat=>(s.choices t lab l).flatMap fun a=>((g lab).filter fun r=>decide (legal r (GilbertQ2TraceOpBridge.convert (GilbertQ2PermutationBridge.permOp p a)))).map fun r=>advance K r (GilbertQ2TraceOpBridge.convert (GilbertQ2PermutationBridge.permOp p a))
  have he:∀ j∈s.labels t,F j=G j:=by intro j hj;unfold F G;rw [h j hj]
  have aux:∀ xs:List Nat,(∀ j∈xs,F j=G j)→xs.flatMap F=xs.flatMap G:=by
    intro xs hx
    induction xs with
    | nil=>rfl
    | cons a r ih=>simp only [List.flatMap_cons];rw [hx a (by simp),ih (fun j hj=>hx j (List.mem_cons_of_mem _ hj))]
  exact aux _ he

/- Tabulate once per time and reuse predecessor lists. This is the
   memoized dynamic program, rather than recursive recomputation of
   each predecessor label. -/
def memoized (K:Int) (s:Schedule) (p:Perm) : Nat→Table
  | 0=>tabulate (s.labels 0) (fun l=>prune (reachable K s p 0 l))
  | t+1=>
    let prev:=memoized K s p t
    tabulate (s.labels (t+1)) (fun l=>prune (candidates K s p (lookup prev) t l))

theorem memoized_exact (K:Int) (s:Schedule) (p:Perm) (t l:Nat) (hl:l∈s.labels t) :
    lookup (memoized K s p t) l=optimize K s p t l := by
  induction t generalizing l with
  | zero=>exact lookup_tabulate _ _ _ hl
  | succ t ih=>
    simp only [memoized,optimize]
    rw [lookup_tabulate _ _ _ hl,candidates_congr K s p t l _ _ (fun j hj=>ih j hj)]

theorem memoized_reachable_iff (K:Int) (s:Schedule) (p:Perm) (t l:Nat) (hl:l∈s.labels t) (q:P) :
    q∈lookup (memoized K s p t) l↔maximal (reachable K s p t l) q := by
  rw [memoized_exact K s p t l hl,optimize_exact]

theorem memoized_label_count (K:Int) (s:Schedule) (p:Perm) (t:Nat) : (memoized K s p t).length=(s.labels t).length := by
  cases t <;> simp [memoized,tabulate]

theorem memoized_polynomial_bound (K:Int) (M:Q2Offsets.Motion) (T C L Ccap:Nat)
    (choices:Nat→List Q2TraceBuild.Op) (s:Schedule) (caps:Nat→List Int) (W:Nat→Int) (l:Nat)
    (hK:0<K) (hchoices:∀ t<T,(choices t).length≤C)
    (hlabels:∀ t≤T,(s.labels t).length≤L) (hcaps:∀ t<T,(caps t).length≤Ccap)
    (hl:l∈s.labels T) (hW:∀ k<T,0≤W k) (hTotal:GilbertQ2GeneratedTableCount.boundSum W T<K)
    (hOps:∀ k<T,∀ prev next,∀ o∈s.choices k prev next,
      o∈choices k ∧ (∀ i,M k i=Q2Offsets.motion o i) ∧
      0≤Q2UnboundedNorm.amount o ∧ Q2UnboundedNorm.amount o≤W k ∧ Q2UnboundedNorm.sameK K o ∧
      (∀ c w,o=.upper c w→0<w∧w∈caps k)) :
    (lookup (memoized K s idPerm T) l).length≤Q2UniformCount.countBound (2*(7+T*(C*24)+(T+1)*((T+1)*3))) (T*(L*(6*Ccap))) := by
  rw [memoized_exact K s idPerm T l hl]
  exact optimize_polynomial_bound K M T C L Ccap choices s caps W l hK hchoices hlabels hcaps hl hW hTotal hOps

#print axioms memoized_polynomial_bound
#print axioms memoized_exact
#print axioms memoized_reachable_iff
#print axioms memoized_label_count
end GilbertQ2MemoizedAlgorithm
