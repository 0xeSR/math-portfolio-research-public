import ActualReference
namespace ChoiFlow
open Lean.Grind SyndromeLP
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
variable {H K E S I : Type}

def mSum (L:List E)(M:E→Mat I F):Mat I F:=fun a b=>sumOver L (fun e=>M e a b)

theorem qform_sum (L:List I)(Elist:List E)(M:E→Mat I F)(v:I→F):
    qform L (mSum Elist M) v=sumOver Elist (fun e=>qform L (M e) v):=by
  unfold qform mSum
  have he:sumOver L (fun i=>sumOver L (fun j=>v i*sumOver Elist (fun e=>M e i j)*v j))=
    sumOver L (fun i=>sumOver L (fun j=>sumOver Elist (fun e=>v i*M e i j*v j))):=by
    apply sum_eq_on;intro i _
    apply sum_eq_on;intro j _
    rw [←sum_mul_left,←sum_mul_right]
  rw [he]
  have h:sumOver L (fun i=>sumOver L (fun j=>sumOver Elist (fun e=>v i*M e i j*v j)))=
    sumOver L (fun i=>sumOver Elist (fun e=>sumOver L (fun j=>v i*M e i j*v j))):=by
    apply sum_eq_on;intro i _
    exact finite_fubini L Elist _
  rw [h,finite_fubini]

theorem psd_sum (L:List I)(Elist:List E)(M:E→Mat I F)(h:∀ e∈Elist,PSD L (M e)):
    PSD L (mSum Elist M):=by
  intro v;rw [qform_sum];apply sum_nonneg;intro e he;exact h e he v

theorem partial_sum (L:List H)(Elist:List E)(M:E→Mat (H×K) F):
    pTrace L (mSum Elist M)=mSum Elist (fun e=>pTrace L (M e)):=by
  funext i j;unfold pTrace mSum
  exact finite_fubini L Elist _

def groupMatrix [DecidableEq S](Elist:List E)(label:E→S)(M:E→Mat I F)(s:S):Mat I F:=
  mSum Elist (fun e i j=>if label e=s then M e i j else 0)

theorem group_psd [DecidableEq S](L:List I)(Elist:List E)(label:E→S)(M:E→Mat I F)(s:S)
    (h:∀ e∈Elist,PSD L (M e)):
    PSD L (groupMatrix Elist label M s):=by
  apply psd_sum
  intro e he;by_cases ht:label e=s
  · have heq:(fun i j=>if label e=s then M e i j else 0)=M e:=by simp [ht]
    rw [heq];exact h e he
  · have heq:(fun i j=>if label e=s then M e i j else 0)=(fun _ _=>(0:F)):=by simp [ht]
    rw [heq]
    intro v;unfold qform
    have he:sumOver L (fun i=>sumOver L (fun j=>v i*0*v j))=sumOver L (fun _=>(0:F)):=by
      apply sum_eq_on;intro i _
      have he2:sumOver L (fun j=>v i*0*v j)=sumOver L (fun _=>(0:F)):=by
        apply sum_eq_on;intro j _;grind
      rw [he2,sum_zero]
    rw [he,sum_zero];grind

theorem groups_sum [DecidableEq S](Ss:List S)(hS:Ss.Nodup)(Elist:List E)(label:E→S)(M:E→Mat I F)
    (hLabel:∀ e∈Elist,label e∈Ss):
    mSum Ss (groupMatrix Elist label M)=mSum Elist M:=by
  funext i j;unfold mSum groupMatrix
  change sumOver Ss (fun s=>sumOver Elist (fun e=>if label e=s then M e i j else 0))=sumOver Elist (fun e=>M e i j)
  rw [finite_fubini]
  apply sum_eq_on;intro e he
  have h:sumOver Ss (fun s=>if label e=s then M e i j else 0)=
    sumOver Ss (fun s=>if s=label e then M e i j else 0):=by
    apply sum_eq_on;intro s _;by_cases hs:s=label e
    · simp [hs]
    · simp [hs,Ne.symm hs]
  rw [h,supported_singleton_sum Ss hS (label e) (hLabel e he)]

theorem matrix_telescope (n:Nat)(G:Nat→Mat I F):
    mSum (List.range n) (fun t=>mSub (G (t+1)) (G t))=mSub (G n) (G 0):=by
  induction n with
  | zero=>
    funext i j;unfold mSum mSub
    rw [List.range_zero,sum_nil];grind
  | succ n ih=>
    funext i j;unfold mSum mSub
    rw [List.range_succ]
    have h:sumOver ((List.range n)++[n]) (fun t=>G (t+1) i j-G t i j)=
      sumOver (List.range n) (fun t=>G (t+1) i j-G t i j)+(G (n+1) i j-G n i j):=by
      induction (List.range n) with
      | nil=>rw [List.nil_append,sum_nil,sum_cons,sum_nil];grind
      | cons a L ih=>rw [List.cons_append,sum_cons,sum_cons,ih];grind
    rw [h]
    have he:=congrFun (congrFun ih i) j
    unfold mSum mSub at he
    rw [he];grind

/-- Actual finite aggregation of positive balanced witnesses along a
sequence of Choi matrices, with fixed supports assigned by event. -/
theorem exact_flow_telescope [DecidableEq S](Ss:List S)(hS:Ss.Nodup)(n:Nat)(label:Nat→S)
    (hLabel:∀ e∈List.range n,label e∈Ss)
    (G:Nat→Mat I F)(A B:Nat→Mat I F)(L:List I)
    (hA:∀ e∈List.range n,PSD L (A e))(hB:∀ e∈List.range n,PSD L (B e))
    (hStep:∀ e∈List.range n,mSub (G (e+1)) (G e)=mSub (B e) (A e)):
    (∀ s,PSD L (groupMatrix (List.range n) label A s)∧PSD L (groupMatrix (List.range n) label B s))∧
    mSub (G n) (G 0)=mSub (mSum Ss (groupMatrix (List.range n) label B))
      (mSum Ss (groupMatrix (List.range n) label A)):=by
  refine ⟨fun s=>⟨group_psd L _ label A s hA,group_psd L _ label B s hB⟩,?_⟩
  rw [groups_sum Ss hS _ label B hLabel,groups_sum Ss hS _ label A hLabel,←matrix_telescope n G]
  funext i j
  unfold mSum mSub
  rw [←sum_sub]
  apply sum_eq_on;intro e he
  exact congrFun (congrFun (hStep e he) i) j

#print axioms exact_flow_telescope
end ChoiFlow
