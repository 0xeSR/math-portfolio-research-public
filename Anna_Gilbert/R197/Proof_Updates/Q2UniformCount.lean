import Q2ActualCount
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2UniformCount
open Q2ActualCount Q2Offsets Q2TraceBuild Q2ChosenTrace Q2Disjoint GilbertQ2Repair
def symmetric (A : List Int) : List Int := A ++ A.map (fun x=>-x)
theorem symmetric_mem (A : List Int) (x : Int) : x∈symmetric A → -x∈symmetric A := by
  intro h
  unfold symmetric at *
  rw [List.mem_append] at *
  rcases h with h|h
  · exact Or.inr (List.mem_map.mpr ⟨x,h,rfl⟩)
  · obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    exact Or.inl (by rw [←he,Int.neg_neg]; exact hy)

theorem dictionary_enlarge (ops : Nat→Op) (init : State) (M : Motion) (T : Nat) (A B : List Int)
    (h : DictionaryOK ops init M T A) (sub : ∀ x∈A,x∈B) :
    DictionaryOK ops init M T B :=
  ⟨sub _ h.zero,fun n=>sub _ (h.initial n),fun t ht n a ha=>sub _ (h.origin t ht n a ha),
    fun i a b hab hb=>sub _ (h.stay i a b hab hb),h.compatible⟩

def atomSet (K : Int) (M : Motion) (T : Nat) (choices : Nat→List Op) : List Int :=
  symmetric (dictionary (initial K) M T choices)

theorem atomSet_valid (K : Int) (M : Motion) (T : Nat) (choices : Nat→List Op)
    (ops : Nat→Op) (hchoices : ∀ t<T,ops t∈choices t)
    (hmotion : ∀ t<T,∀ i,M t i=motion (ops t) i) :
    DictionaryOK ops (initial K) M T (atomSet K M T choices) := by
  apply dictionary_enlarge _ _ _ _ _ _
    (dictionary_valid ops (initial K) M T choices hchoices hmotion)
  intro x h
  exact List.mem_append_left _ h

theorem atomSet_bound (K : Int) (M : Motion) (T : Nat) (choices : Nat→List Op)
    (C : Nat) (hC : ∀ t<T,(choices t).length≤C) :
    (atomSet K M T choices).length≤2*(7+T*(C*24)+(T+1)*((T+1)*3)) := by
  have h:=dictionary_length (initial K) M T choices C hC
  unfold atomSet symmetric
  simp only [List.length_append,List.length_map]
  omega

def countBound (n l : Nat) : Nat :=
  6*(n^50+(2*(n^50+2*l*n^50*n^50))*n^50*n^50)^6

theorem countBound_mono (n m l L : Nat) (hn:n≤m) (hl:l≤L) :
    countBound n l≤countBound m L := by
  have h := Nat.pow_le_pow_left hn 50
  unfold countBound
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add h
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.add_le_add h (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ hl) h) h))) h) h

theorem uniform_principal_count (K : Int) (M : Motion) (T C L : Nat) (choices : Nat→List Op)
    (labels : List Nat) (extreme : Bool→Nat→Int→Int→Int) (profiles : List Profile)
    (opsFor : Profile→Nat→Op)
    (hchoices : ∀ t<T,(choices t).length≤C)
    (hlabel : labels.length≤L)
    (legal : ∀ p,∀ t<T,opsFor p t∈choices t)
    (schedule : ∀ p,∀ t<T,∀ i,M t i=motion (opsFor p t) i)
    (norm : ∀ p,∀ k≤T,Norm (numerical (opsFor p) (initial K) k))
    (upper : ∀ p,∀ k<T,∀ c w,opsFor p k=.upper c w→0<w)
    (keep : ∀ p,∀ k<T,∀ c w,opsFor p k=.keep c w→0≤w)
    (center : ∀ p,CenterOK (opsFor p) (initial K) T K (atomSet K M T choices) labels extreme)
    (hrow : ∀ p∈profiles,∀ i,p i=clip K (numerical (opsFor p) (initial K) T) (nodeOf i))
    (hn : profiles.Nodup)
    (anti : ∀ a,a∈profiles→∀ b,b∈profiles→dominates a b→a=b) :
    profiles.length≤countBound (2*(7+T*(C*24)+(T+1)*((T+1)*3))) L := by
  let A := atomSet K M T choices
  let r : Profile→Run K T M A labels extreme := fun p=>
      ⟨opsFor p,atomSet_valid K M T choices (opsFor p) (legal p) (schedule p),
       norm p,upper p,keep p,center p⟩
  have h : profiles.length≤countBound A.length labels.length :=
    principal_actual_table_count K T M A labels extreme profiles r hrow hn anti
  exact Nat.le_trans h (countBound_mono _ _ _ _ (atomSet_bound K M T choices C hchoices) hlabel)

#print axioms symmetric_mem
#print axioms dictionary_enlarge
#print axioms atomSet_valid
#print axioms atomSet_bound
#print axioms countBound_mono
#print axioms uniform_principal_count
end Q2UniformCount
