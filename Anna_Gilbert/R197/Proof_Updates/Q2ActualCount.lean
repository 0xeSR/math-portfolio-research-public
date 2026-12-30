import Q2Centers
import Q2GlobalCount
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2ActualCount
open Q2TraceBuild Q2ChosenTrace Q2Offsets Q2History Q2Disjoint Q2Tails Q2Centers
open GilbertQ2Repair GilbertQ2LongDictionary GilbertQ2SignedDictionary GilbertQ2GlobalCount

def genuine (K : Int) (st : State) (n : Node) : Prop :=
  if n.1 then st n<0 else st n<K
instance (K : Int) (st : State) (n : Node) : Decidable (genuine K st n) := by unfold genuine; infer_instance

def clip (K : Int) (st : State) (n : Node) : Int :=
  if n.1 then st n else min K (st n)

theorem clip_genuine (K : Int) (st : State) (n : Node) (h : genuine K st n) :
    clip K st n=st n := by
  obtain ⟨s,i⟩ := n
  cases s
  · simp [genuine,clip] at *
    omega
  · rfl

theorem clip_constant (K : Int) (st : State) (n : Node) (hn : Norm st) (h : ¬genuine K st n) :
    clip K st n=(if n.1 then 0 else K) := by
  obtain ⟨s,i⟩ := n
  cases s
  · simp [genuine,clip] at *
    omega
  · have hh := (hn.1 i).1
    unfold R at hh
    simp [genuine,clip] at *
    omega

def nodeOf (i : Fin 6) : Node :=
  (decide (3≤i.val),⟨i.val%3, Nat.mod_lt _ (by decide)⟩)

def CenterOK (ops : Nat→Op) (init : State) (T : Nat) (K : Int) (A : List Int)
    (labels : List Nat) (extreme : Bool→Nat→Int→Int→Int) : Prop :=
  ∀ n m : Node,∀ H : Hist ops init T n,∀ G : Hist ops init T m,∀ lo hi,
    H.start≤lo → G.start≤lo → hi≤T → JointBlock H G lo hi →
    (H.path hi).1=false → (G.path hi).1=true →
    genuine K (numerical ops init T) n → (rows ops init T m).value<0 →
    (rows ops init hi (H.path hi)).value-(rows ops init hi (G.path hi)).value ∈
      centers (words A 50) labels extreme

theorem actual_pair_dictionary (ops : Nat→Op) (init : State) (T : Nat) (K : Int)
    (M : Motion) (A : List Int) (hD : DictionaryOK ops init M T A)
    (labels : List Nat) (extreme : Bool→Nat→Int→Int→Int)
    (hCenter : CenterOK ops init T K A labels extreme)
    (hn : ∀ k≤T,Norm (numerical ops init k))
    (hu : ∀ k<T,∀ c w,ops k=.upper c w→0<w)
    (hk : ∀ k<T,∀ c w,ops k=.keep c w→0≤w)
    (n m : Node) (hN : 20<switches ops init T n) (hM : 20<switches ops init T m)
    (hgN : genuine K (numerical ops init T) n) (hgM : genuine K (numerical ops init T) m) :
    clip K (numerical ops init T) n-clip K (numerical ops init T) m ∈
      tailDifferences (signedCenters (centers (words A 50) labels extreme)) (words A 50) := by
  let H := history ops init T n
  let G := history ops init T m
  obtain ⟨lo,hi,hlo,hhi,hJ,hTailH,hTailG⟩ := two_long_joint ops init T n m hn hu hk hN hM
  have hHa : H.start≤lo := by dsimp [H]; omega
  have hGa : G.start≤lo := by dsimp [G]; omega
  have hLoh : lo≤hi := hJ.1
  let center := (rows ops init hi (H.path hi)).value-(rows ops init hi (G.path hi)).value
  let tailH := (rows ops init T (H.path T)).value-(rows ops init hi (H.path hi)).value
  let tailG := (rows ops init T (G.path T)).value-(rows ops init hi (G.path hi)).value
  have hWordH : WordRep A 29 tailH := by
    obtain ⟨L,hlen,hmem,hs⟩ := tail_rep H M A hD hi T (by omega) hhi (Nat.le_refl _) hTailH
    exact ⟨L,hlen,hs,hmem⟩
  have hWordG : WordRep A 29 tailG := by
    obtain ⟨L,hlen,hmem,hs⟩ := tail_rep G M A hD hi T (by omega) hhi (Nat.le_refl _) hTailG
    exact ⟨L,hlen,hs,hmem⟩
  have hPair := hJ.2.1 hi hLoh (Nat.le_refl _)
  have hC : center∈centers (words A 50) labels extreme ∨ -center∈centers (words A 50) labels extreme := by
    by_cases hs : (H.path hi).1=(G.path hi).1
    · left
      have hEq : H.path hi=G.path hi := Prod.ext hs hPair
      have he : center=0 := by unfold center; rw [hEq]; omega
      rw [he]
      apply center_simple_mem
      exact rep_mem_words A 0 50 hD.zero (rep_weaken _ 1 50 _ (rep_single _ 0 hD.zero) (by omega))
    · cases hHs : (H.path hi).1 <;> cases hGs : (G.path hi).1
      · exact False.elim (hs (hHs.trans hGs.symm))
      · left
        have hGTrue := sign_true_future G hi T (by omega) hhi (Nat.le_refl _) hGs
        rw [G.endpoint] at hGTrue
        have hneg : (rows ops init T m).value<0 := by
          rw [rows_numeric]
          simpa [genuine,hGTrue] using hgM
        exact hCenter n m H G lo hi hHa hGa hhi hJ hHs hGs hgN hneg
      · right
        have hHTrue := sign_true_future H hi T (by omega) hhi (Nat.le_refl _) hHs
        rw [H.endpoint] at hHTrue
        have hneg : (rows ops init T n).value<0 := by
          rw [rows_numeric]
          simpa [genuine,hHTrue] using hgN
        have hJ' : JointBlock G H lo hi :=
          ⟨hJ.1,fun k h1 h2=>(hJ.2.1 k h1 h2).symm,
            fun k h1 h2=>⟨(hJ.2.2.1 k h1 h2).2,(hJ.2.2.1 k h1 h2).1⟩,hJ.2.2.2.2,hJ.2.2.2.1⟩
        have hh := hCenter m n G H lo hi hGa hHa hhi hJ' hGs hHs hgM hneg
        unfold center
        have he : -((rows ops init hi (H.path hi)).value-(rows ops init hi (G.path hi)).value)=
          (rows ops init hi (G.path hi)).value-(rows ops init hi (H.path hi)).value := by omega
        rwa [he]
      · exact False.elim (hs (hHs.trans hGs.symm))
  have hEq : clip K (numerical ops init T) n-clip K (numerical ops init T) m=center+tailH-tailG := by
    rw [clip_genuine K _ n hgN,clip_genuine K _ m hgM]
    unfold center tailH tailG
    rw [H.endpoint,G.endpoint]
    have hn' := rows_numeric ops init T n
    have hm' := rows_numeric ops init T m
    omega
  exact actual_pair_difference A labels extreme _ _ center tailH tailG hD.zero hC hWordH hWordG hEq

def initial (K : Int) (n : Node) : Int := if n.1 then 0 else K

structure Run (K : Int) (T : Nat) (M : Motion) (A : List Int) (labels : List Nat)
    (extreme : Bool→Nat→Int→Int→Int) where
  ops : Nat→Op
  dict : DictionaryOK ops (initial K) M T A
  norm : ∀ k≤T,Norm (numerical ops (initial K) k)
  upper : ∀ k<T,∀ c w,ops k=.upper c w→0<w
  keep : ∀ k<T,∀ c w,ops k=.keep c w→0≤w
  center : CenterOK ops (initial K) T K A labels extreme

def long (K : Int) (T : Nat) (ops : Nat→Op) (i : Fin 6) : Bool :=
  decide (20<switches ops (initial K) T (nodeOf i) ∧
    genuine K (numerical ops (initial K) T) (nodeOf i))

theorem actual_run_short (K : Int) (T : Nat) (M : Motion) (A : List Int)
    (labels : List Nat) (extreme : Bool→Nat→Int→Int→Int) (r : Run K T M A labels extreme)
    (i : Fin 6) (h : long K T r.ops i=false) :
    clip K (numerical r.ops (initial K) T) (nodeOf i)∈words A 50 := by
  have hh : ¬(20<switches r.ops (initial K) T (nodeOf i) ∧
    genuine K (numerical r.ops (initial K) T) (nodeOf i)) := by simpa [long] using h
  by_cases hg : genuine K (numerical r.ops (initial K) T) (nodeOf i)
  · have hs : switches r.ops (initial K) T (nodeOf i)≤20 := by
      apply Nat.le_of_not_gt
      intro ht
      exact hh ⟨ht,hg⟩
    rw [clip_genuine K _ _ hg,←rows_numeric]
    exact short_value_word r.ops (initial K) M T A r.dict T (Nat.le_refl _) (nodeOf i) hs
  · rw [clip_constant K _ _ (r.norm T (Nat.le_refl _)) hg]
    apply rep_mem_words _ _ _ r.dict.zero
    apply rep_weaken _ 1 _ _ _ (by omega)
    apply rep_single
    exact r.dict.initial (nodeOf i)

theorem principal_actual_table_count (K : Int) (T : Nat) (M : Motion) (A : List Int)
    (labels : List Nat) (extreme : Bool→Nat→Int→Int→Int)
    (profiles : List Profile) (runFor : Profile→Run K T M A labels extreme)
    (hrow : ∀ p∈profiles,∀ i,p i=clip K (numerical (runFor p).ops (initial K) T) (nodeOf i))
    (hn : profiles.Nodup)
    (anti : ∀ a,a∈profiles→∀ b,b∈profiles→dominates a b→a=b) :
    profiles.length≤6*(A.length^50+
      (2*(A.length^50+2*labels.length*A.length^50*A.length^50))*A.length^50*A.length^50)^6 := by
  apply principal_table_count A labels extreme profiles (fun p i=>long K T (runFor p).ops i) hn anti
  · intro p hp i h
    rw [hrow p hp i]
    exact actual_run_short K T M A labels extreme (runFor p) i h
  · intro p hp i j hi hj
    rw [hrow p hp i,hrow p hp j]
    have hi' : 20<switches (runFor p).ops (initial K) T (nodeOf i) ∧
      genuine K (numerical (runFor p).ops (initial K) T) (nodeOf i) := by simpa [long] using hi
    have hj' : 20<switches (runFor p).ops (initial K) T (nodeOf j) ∧
      genuine K (numerical (runFor p).ops (initial K) T) (nodeOf j) := by simpa [long] using hj
    exact actual_pair_dictionary (runFor p).ops (initial K) T K M A (runFor p).dict
      labels extreme (runFor p).center (runFor p).norm (runFor p).upper (runFor p).keep
      (nodeOf i) (nodeOf j) hi'.1 hj'.1 hi'.2 hj'.2

#print axioms actual_run_short
#print axioms principal_actual_table_count
#print axioms clip_genuine
#print axioms clip_constant
#print axioms actual_pair_dictionary
end Q2ActualCount
