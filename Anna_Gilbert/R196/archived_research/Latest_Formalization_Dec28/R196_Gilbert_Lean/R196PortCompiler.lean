import GilbertSix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R196PortCompiler
open GilbertSix
variable {N M : Nat}

structure BareHost (N M : Nat) where
  left : Fin M → Fin N
  right : Fin M → Fin N
  increasing : ∀ e,(left e).val<(right e).val
  simple : ∀ e f,left e=left f→right e=right f→e=f

def BareHost.atVertex (H : BareHost N M) (e : Fin M) (r : Bool) : Fin N :=
  if r then H.right e else H.left e

abbrev Incidence (M : Nat) := Fin M × Bool

structure OrderedIncidences (H : BareHost N M) where
  order : Fin N → List (Incidence M)
  exact : ∀ v z, z ∈ order v ↔ H.atVertex z.1 z.2=v
  nodup : ∀ v, (order v).Nodup
  degree : ∀ v, (order v).length≤3

def compilePort (H : BareHost N M) (R : OrderedIncidences H) (e : Fin M) (r : Bool) : Fin 3 :=
  ⟨(R.order (H.atVertex e r)).idxOf (e,r),by
    have hmem := (R.exact (H.atVertex e r) (e,r)).mpr rfl
    have hlt := List.idxOf_lt_length_iff.mpr hmem
    have hdeg := R.degree (H.atVertex e r)
    omega⟩

theorem compilePort_distinct (H : BareHost N M) (R : OrderedIncidences H)
    (e f : Fin M) (r s : Bool)
    (hv : H.atVertex e r=H.atVertex f s)
    (hp : compilePort H R e r=compilePort H R f s) : e=f ∧ r=s := by
  let v := H.atVertex e r
  have he : (e,r) ∈ R.order v := (R.exact v (e,r)).mpr rfl
  have hf : (f,s) ∈ R.order v := (R.exact v (f,s)).mpr hv.symm
  have hi := List.idxOf_lt_length_iff.mpr he
  have hj := List.idxOf_lt_length_iff.mpr hf
  have hidx : (R.order v).idxOf (e,r) = (R.order v).idxOf (f,s) := by
    have hh := congrArg Fin.val hp
    change (R.order (H.atVertex e r)).idxOf (e,r) = (R.order (H.atVertex f s)).idxOf (f,s) at hh
    rw [←hv] at hh
    exact hh
  have h1 := List.getElem_idxOf hi
  have h2 := List.getElem_idxOf hj
  have heq : (e,r)=(f,s) := by
    rw [←h1,←h2]
    congr 1
  exact ⟨congrArg Prod.fst heq,congrArg Prod.snd heq⟩

def compile (H : BareHost N M) (R : OrderedIncidences H) : Host N M :=
  {left := H.left, right := H.right, increasing := H.increasing, simple := H.simple,
   port := compilePort H R,
   port_distinct := fun e r f s hv hp => compilePort_distinct H R e f r s hv hp}

theorem compile_exact_index (H : BareHost N M) (R : OrderedIncidences H)
    (v : Fin N) (i : Nat) (hi : i<(R.order v).length) :
    ((compile H R).port ((R.order v)[i]).1 ((R.order v)[i]).2).val=i := by
  let z := (R.order v)[i]
  have hv : H.atVertex z.1 z.2=v := (R.exact v z).mp (List.getElem_mem hi)
  change ((R.order (H.atVertex z.1 z.2)).idxOf z)=i
  rw [hv]
  exact (R.nodup v).idxOf_getElem i hi

theorem compile_preserves_linear_order (H : BareHost N M) (R : OrderedIncidences H)
    (v : Fin N) (i j : Nat) (hi : i<(R.order v).length) (hj : j<(R.order v).length) (hij : i<j) :
    (compile H R).port ((R.order v)[i]).1 ((R.order v)[i]).2 <
      (compile H R).port ((R.order v)[j]).1 ((R.order v)[j]).2 := by
  have h1 := compile_exact_index H R v i hi
  have h2 := compile_exact_index H R v j hj
  omega

#print axioms compilePort_distinct
#print axioms compile
#print axioms compile_exact_index
#print axioms compile_preserves_linear_order
end R196PortCompiler

