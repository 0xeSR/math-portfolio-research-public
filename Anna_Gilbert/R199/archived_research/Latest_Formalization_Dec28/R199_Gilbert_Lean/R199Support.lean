import R199Repaired
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R199Support
open GilbertCliqueCut R199Repaired
variable {I : Inst}

def clean {α : Type} [DecidableEq α] (ok : α → Bool) : List α → List α
  | [] => []
  | e::F => if ok e && !(decide (e ∈ F)) then e :: clean ok F else clean ok F

theorem clean_mem {α : Type} [DecidableEq α] (ok : α → Bool) (e : α) (F : List α) :
    e ∈ clean ok F ↔ e ∈ F ∧ ok e = true := by
  induction F with
  | nil => simp [clean]
  | cons x F ih =>
    by_cases hx : ok x = true <;> by_cases hm : x ∈ F <;>
      by_cases he : e=x <;> simp_all [clean]

theorem clean_nodup {α : Type} [DecidableEq α] (ok : α → Bool) (F : List α) :
    (clean ok F).Nodup := by
  induction F with
  | nil => simp [clean]
  | cons x F ih =>
    unfold clean
    split
    · rename_i h
      have hn : ¬x ∈ F := by intro hm; simp [hm] at h
      exact List.nodup_cons.mpr ⟨fun hh => hn ((clean_mem ok x F).mp hh).1,ih⟩
    · exact ih

theorem clean_len {α : Type} [DecidableEq α] (ok : α → Bool) (F : List α) :
    (clean ok F).length ≤ F.length := by
  induction F with
  | nil => simp [clean]
  | cons e F ih =>
    unfold clean
    split <;> simp_all <;> omega

theorem cut_clean {F : List (E I)} (h : Cut F) :
    ∃ G : List (E I), Cut G ∧ G.Nodup ∧ (∀ e, e ∈ G ↔ e ∈ F ∧ valid e) := by
  classical
  let ok : E I → Bool := fun e => decide (valid e)
  let G := clean ok F
  have hm : ∀ e, e ∈ G ↔ e ∈ F ∧ valid e := by intro e; simp [G,ok,clean_mem]
  have lift : ∀ u v n, Reach G u v n → Reach F u v n := by
    intro u v n p
    induction p with
    | nil => exact Reach.nil _
    | step e _ hv hn he ih =>
      exact Reach.step e ih hv (fun hh => hn ((hm e).mpr ⟨hh,hv⟩)) he
    | back e _ hv hn he ih =>
      exact Reach.back e ih hv (fun hh => hn ((hm e).mpr ⟨hh,hv⟩)) he
  exact ⟨G,⟨Nat.le_trans (clean_len ok F) h.1,fun n pn => h.2 n (lift _ _ _ pn)⟩,
    clean_nodup ok F,hm⟩

theorem repair_exact_support {F : List (RE I)} {w : RE I → Nat} (h : Repair F w) :
    ∃ G : List (RE I), Repair G w ∧ G.Nodup ∧ (∀ e, e ∈ G ↔ rvalid e ∧ w e ≠ wt e) := by
  classical
  let ok : RE I → Bool := fun e => decide (rvalid e ∧ w e ≠ wt e)
  let G := clean ok F
  have hm : ∀ e, e ∈ G ↔ rvalid e ∧ w e ≠ wt e := by
    intro e
    rw [clean_mem]
    simp only [ok,decide_eq_true_eq]
    constructor
    · exact And.right
    · intro he
      have hh : e ∈ F := by
        by_cases hf : e ∈ F
        · exact hf
        · exact False.elim (he.2 (h.2.1 e he.1 hf))
      exact ⟨hh,he⟩
  refine ⟨G,⟨Nat.le_trans (clean_len ok F) h.1,?_,h.2.2⟩,clean_nodup ok F,hm⟩
  intro e hv hn
  by_cases he : w e=wt e
  · exact he
  · exact False.elim (hn ((hm e).mpr ⟨hv,he⟩))

theorem metric_repair_bound (f : RV I → Int) (e : RE I) (he : rvalid e) :
    2 ≤ metricW f e ∧ metricW f e ≤ 2*I.ell+5 := by
  unfold metricW dist
  rw [if_neg (rvalid_ne he)]
  unfold clip
  omega

theorem clique_integer_repair_exact_support (h : I.Clique) :
    ∃ F : List (RE I), ∃ w : RE I → Nat, IORepair F w ∧ F.Nodup ∧
      (∀ e, e ∈ F ↔ rvalid e ∧ w e ≠ wt e) ∧
      (∀ e, rvalid e → 2≤w e ∧ w e≤2*I.ell+5) := by
  obtain ⟨x,rho,hr,ha,hb⟩ := clique_select h
  let F := (cliqueCuts x rho).map RE.old
  let w := metricW (phi x rho)
  have hR : IORepair F w :=
    ⟨⟨by simp [F,cliqueCuts_len],fun e hv hn => (clique_repair_weights x rho hr ha hb e hv).2 hn,
      metricW_consistent _⟩,fun e hv => (clique_repair_weights x rho hr ha hb e hv).1⟩
  obtain ⟨G,hG,hnd,hmem⟩ := repair_exact_support hR.1
  exact ⟨G,w,⟨hG,hR.2⟩,hnd,hmem,fun e hv => metric_repair_bound _ e hv⟩

#print axioms clean_mem
#print axioms clean_nodup
#print axioms clean_len
#print axioms cut_clean
#print axioms repair_exact_support
#print axioms metric_repair_bound
#print axioms clique_integer_repair_exact_support
end R199Support

