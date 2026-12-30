import R199Scalar
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R199Rational
open GilbertCliqueCut R199Scalar R199Support
variable {I : Inst}

def ratScalar : Scalar Rat :=
  ⟨fun n => (n : Rat),(·+·),(·≤·),
    fun x y => (Rat.natCast_add x y).symm,
    fun _ _ => Rat.natCast_le_natCast,
    Rat.add_assoc,Rat.add_zero⟩

theorem clique_iff_nonnegative_rational_repair (I : Inst) :
    I.Clique ↔ ∃ (F : List (RE I)) (w : RE I → Rat), SRepair ratScalar F w ∧
      (∀ e, rvalid e → 0≤w e) := by
  constructor
  · intro h
    obtain ⟨F,w,hr⟩ := io_of_clique h
    refine ⟨F,fun e => (w e : Rat),cast_integer_repair ratScalar hr.1,?_⟩
    intro e he
    exact Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  · intro ⟨F,w,hr,_⟩
    exact clique_of_cut (cut_of_scalar_repair ratScalar hr)

theorem clique_iff_rational_bounded_io (I : Inst) :
    I.Clique ↔ ∃ (F : List (RE I)) (w : RE I → Rat), SIORepair ratScalar F w ∧
      (∀ e, rvalid e → (2:Rat)≤w e ∧ w e≤((2*I.ell+5 : Nat):Rat)) := by
  constructor
  · intro h
    obtain ⟨F,w,hr,_,_,hb⟩ := clique_integer_repair_exact_support h
    refine ⟨F,fun e => (w e : Rat),cast_integer_io ratScalar hr,?_⟩
    intro e he
    exact ⟨Rat.natCast_le_natCast.mpr (hb e he).1,Rat.natCast_le_natCast.mpr (hb e he).2⟩
  · intro ⟨F,w,hr,_⟩
    exact clique_of_cut (cut_of_scalar_repair ratScalar hr.1)

#print axioms ratScalar
#print axioms clique_iff_nonnegative_rational_repair
#print axioms clique_iff_rational_bounded_io
end R199Rational

