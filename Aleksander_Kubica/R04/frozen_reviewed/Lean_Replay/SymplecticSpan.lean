import Std
namespace SyncPauli

abbrev Vec (n : Nat) := Fin n → Bool
abbrev Label (n : Nat) := Vec n × Vec n

def vxor (u v : Vec n) : Vec n := fun i=> u i != v i

def add (u v : Label n) : Label n := (vxor u.1 v.1,vxor u.2 v.2)
def zero : Label n := (fun _=>false,fun _=>false)
def parityOn (ls : List α) (f : α → Bool) : Bool :=
  match ls with
  | []=>false
  | i::is=>f i != parityOn is f

def pairingOn (ls : List (Fin n)) (u v : Label n) : Bool :=
  parityOn ls (fun i => ((u.1 i && v.2 i) != (u.2 i && v.1 i)))

def pairing (u v : Label n) : Bool := pairingOn (List.finRange n) u v

theorem parity_xor (ls : List α) (f g : α → Bool) :
    parityOn ls (fun i=>f i != g i)=(parityOn ls f != parityOn ls g) := by
  induction ls with
  | nil=>rfl
  | cons i is ih=>
    simp only [parityOn,ih]
    cases f i <;> cases g i <;> cases parityOn is f <;> cases parityOn is g <;> decide +kernel

theorem local_bilinear (a b c d x y : Bool) :
    (((a != c) && y) != ((b != d) && x)) =
      (((a && y) != (b && x)) != ((c && y) != (d && x))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;> decide +kernel

theorem pairing_add_left (u v w : Label n) :
    pairing (add u v) w = (pairing u w != pairing v w) := by
  unfold pairing pairingOn
  simp only [add,vxor,local_bilinear]
  exact parity_xor _ _ _

theorem pairing_zero (v : Label n) : pairing zero v=false := by
  unfold pairing pairingOn
  have aux : ∀ ls : List (Fin n),parityOn ls (fun i=>((zero : Label n).1 i && v.2 i) != ((zero : Label n).2 i && v.1 i))=false := by
    intro ls;induction ls with
    | nil=>rfl
    | cons i is ih=>
      change parityOn is (fun _=>false)=false at ih
      change (false != parityOn is (fun _=>false))=false
      rw [ih];rfl
  exact aux _

def linCombination (basis : List (Label n)) (bits : List Bool) : Label n :=
  match basis,bits with
  | u::us,b::bs=>if b then add u (linCombination us bs) else linCombination us bs
  | _,_=>zero

theorem lin_comb_pairing (basis : List (Label n)) (bits : List Bool) (v : Label n)
    (h : ∀ u∈basis,pairing u v=false) :
    pairing (linCombination basis bits) v=false := by
  induction basis generalizing bits with
  | nil=>simp [linCombination,pairing_zero]
  | cons u us ih=>
    cases bits with
    | nil=>simp [linCombination,pairing_zero]
    | cons b bs=>
      have hu:=h u (by simp)
      have ht:=ih bs (fun w hw=>h w (by simp [hw]))
      cases b <;> simp [linCombination,pairing_add_left,ht,hu]

theorem basis_detects (basis : List (Label n)) (u v : Label n)
    (hs : ∃ bits, u=linCombination basis bits) (h : pairing u v=true) :
    ∃ b∈basis,pairing b v=true := by
  obtain ⟨bits,rfl⟩:=hs
  by_cases all : ∀ b∈basis,pairing b v=false
  · have h0:=lin_comb_pairing basis bits v all;grind
  · classical
    by_cases ex : ∃ b∈basis,pairing b v=true
    · exact ex
    · exfalso; apply all
      intro b hb
      cases he:pairing b v
      · rfl
      · exact False.elim (ex ⟨b,hb,he⟩)


theorem pairing_symm (u v : Label n) : pairing u v=pairing v u := by
  unfold pairing pairingOn
  have eq : (fun i : Fin n => ((u.1 i && v.2 i) != (u.2 i && v.1 i))) =
            (fun i : Fin n => ((v.1 i && u.2 i) != (v.2 i && u.1 i))) := by
    funext i
    cases u.1 i <;> cases u.2 i <;> cases v.1 i <;> cases v.2 i <;> decide +kernel
  rw [eq]

theorem orthocomplement_closed_add (W : Label n→Prop) (u v : Label n)
    (hu : ∀ x,W x→pairing x u=false)
    (hv : ∀ x,W x→pairing x v=false) :
    ∀ x,W x→pairing x (add u v)=false := by
  intro x hx
  rw [pairing_symm x (add u v),pairing_add_left,pairing_symm u x,pairing_symm v x,hu x hx,hv x hx]
  rfl

theorem span_qualification_iff (basis : List (Label n)) (v : Label n) :
    (∀ u, (∃ bits,u=linCombination basis bits)→pairing u v=false) ↔
    (∀ b∈basis,pairing b v=false) := by
  constructor
  · intro h b hb
    have aux : ∀ bs : List (Label n), b∈bs→∃ bits,b=linCombination bs bits := by
      intro bs hh
      induction bs with
      | nil=>simp at hh
      | cons a as ih=>
        rcases List.mem_cons.mp hh with e|ht
        · subst a
          refine ⟨[true],?_⟩
          unfold linCombination
          simp only [if_true]
          have he0 : linCombination as []=zero := by cases as <;> rfl
          rw [he0]
          rcases b with ⟨b1,b2⟩
          simp only [add,zero,Prod.mk.injEq]
          constructor
          · funext i; change b1 i=(b1 i != false); cases b1 i <;> rfl
          · funext i; change b2 i=(b2 i != false); cases b2 i <;> rfl
        · obtain ⟨bits,e⟩:=ih ht
          exact ⟨false::bits,by simpa [linCombination] using e⟩
    exact h b (aux basis hb)
  · intro h u hu
    obtain ⟨bits,rfl⟩:=hu
    exact lin_comb_pairing basis bits v h

end SyncPauli

