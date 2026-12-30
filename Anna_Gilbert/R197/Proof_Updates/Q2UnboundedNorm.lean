import Q2Disjoint
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2UnboundedNorm
open Q2Disjoint Q2Profiles Q2TraceBuild Q2ChosenTrace

def asBounds (p : State) : Bounds := ⟨⟨R p 0,D p 0⟩,⟨R p 1,D p 1⟩,⟨R p 2,D p 2⟩⟩

theorem norm_equiv (p : State) : Norm p ↔ FullNorm (asBounds p) := by
  constructor
  · intro h
    unfold FullNorm asBounds Band.ok
    exact ⟨h.1 0,h.1 1,h.1 2,h.2.1 0 1 2 (by decide) (by decide) (by decide),
    h.2.1 1 0 2 (by decide) (by decide) (by decide),h.2.1 2 0 1 (by decide) (by decide) (by decide),
    h.2.2 0 1 2 (by decide) (by decide) (by decide),h.2.2 0 2 1 (by decide) (by decide) (by decide),
    h.2.2 1 0 2 (by decide) (by decide) (by decide),h.2.2 1 2 0 (by decide) (by decide) (by decide),
    h.2.2 2 0 1 (by decide) (by decide) (by decide),h.2.2 2 1 0 (by decide) (by decide) (by decide)⟩
  · intro h
    unfold FullNorm asBounds Band.ok at h
    dsimp at h
    constructor
    · intro i; rcases fin3_cases i with rfl|rfl|rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
    constructor
    · intro i j k hij hik hjk
      rcases fin3_cases i with rfl|rfl|rfl <;> rcases fin3_cases j with rfl|rfl|rfl <;>
        rcases fin3_cases k with rfl|rfl|rfl <;> simp at hij hik hjk
      all_goals omega
    · intro i j k hij hik hjk
      rcases fin3_cases i with rfl|rfl|rfl <;> rcases fin3_cases j with rfl|rfl|rfl <;>
        rcases fin3_cases k with rfl|rfl|rfl <;> simp at hij hik hjk
      all_goals omega

def allowed (p : State) : Op→Prop
| .upper c w => R p c≤w
| .lower c q => q≤D p c
| _ => True

def amount : Op→Int
| .upper _ w | .lower _ w | .keep _ w | .remove _ w _ _ => w
| .idle => 0

def sameK (K : Int) : Op→Prop
| .remove _ _ k _ => k=K
| _ => True

def Range (K B : Int) (p : State) : Prop :=
  ∀ i, R p i≤B ∧ D p i≤K+B

def rotate (c : Fin 3) : State→State := fun p n =>
  p (n.1, if n.2=2 then c else if n.2=0 then if c=0 then 1 else 0 else if c=2 then 1 else 2)

theorem norm_init (K : Int) (hK : 0≤K) : Norm (fun n=>if n.1 then 0 else K) := by
  apply (norm_equiv _).mpr
  simp [FullNorm,asBounds,Band.ok,D,R]
  omega

theorem norm_upper (p : State) (c : Fin 3) (w : Int) (hp : Norm p) (h : R p c≤w) :
    Norm (update (.upper c w) p) := by
  apply (norm_equiv _).mpr
  have hh:FullNorm (asBounds p):=(norm_equiv _).mp hp
  unfold FullNorm asBounds Band.ok at *
  rcases fin3_cases c with rfl|rfl|rfl <;>
    simp [D,R,update,origins,ordinaryArcs,freshArcs,evalOrigin,other,List.min?_cons] at *
  all_goals omega

theorem norm_lower (p : State) (c : Fin 3) (w : Int) (hp : Norm p) (h : w≤D p c) :
    Norm (update (.lower c w) p) := by
  apply (norm_equiv _).mpr
  have hh:FullNorm (asBounds p):=(norm_equiv _).mp hp
  unfold FullNorm asBounds Band.ok at *
  rcases fin3_cases c with rfl|rfl|rfl <;>
    simp [D,R,update,origins,ordinaryArcs,freshArcs,evalOrigin,other,List.min?_cons] at *
  all_goals omega

theorem norm_keep (p : State) (c : Fin 3) (w : Int) (hp : Norm p) (hw : 0≤w) :
    Norm (update (.keep c w) p) := by
  apply (norm_equiv _).mpr
  have hh:FullNorm (asBounds p):=(norm_equiv _).mp hp
  unfold FullNorm asBounds Band.ok at *
  rcases fin3_cases c with rfl|rfl|rfl <;>
    simp [D,R,update,origins,ordinaryArcs,freshArcs,evalOrigin,List.min?_cons] at *
  all_goals omega

theorem norm_remove (p : State) (c : Fin 3) (q K : Int) (io : Bool) (hp : Norm p)
    (hq : 0≤q) (hqK : q≤K) (hB : Range K K p) :
    Norm (update (.remove c q K io) p) := by
  apply (norm_equiv _).mpr
  have hh:FullNorm (asBounds p):=(norm_equiv _).mp hp
  have h0:=hB 0
  have h1:=hB 1
  have h2:=hB 2
  unfold FullNorm asBounds Band.ok at *
  cases io <;> rcases fin3_cases c with rfl|rfl|rfl <;>
    simp [D,R,update,origins,ordinaryArcs,freshArcs,evalOrigin,List.min?_cons] at *
  all_goals omega

theorem range_step (p : State) (o : Op) (K B : Int) (hp : Norm p) (hB : Range K B p)
    (hNN : 0≤B) (_hK : 0≤K) (hw : 0≤amount o) (hk : sameK K o) :
    Range K (B+amount o) (update o p) := by
  have hh:FullNorm (asBounds p):=(norm_equiv _).mp hp
  have h0:=hB 0
  have h1:=hB 1
  have h2:=hB 2
  unfold FullNorm asBounds Band.ok at hh
  intro i
  cases o with
  | idle =>
    rcases fin3_cases i with rfl|rfl|rfl <;>
      simp [D,R,update,origins,ordinaryArcs,freshArcs,evalOrigin,amount,List.min?_cons] at * <;> omega
  | upper c w =>
    rcases fin3_cases c with rfl|rfl|rfl <;> rcases fin3_cases i with rfl|rfl|rfl <;>
      simp [D,R,update,origins,ordinaryArcs,freshArcs,evalOrigin,amount,other,List.min?_cons] at * <;> omega
  | lower c w =>
    rcases fin3_cases c with rfl|rfl|rfl <;> rcases fin3_cases i with rfl|rfl|rfl <;>
      simp [D,R,update,origins,ordinaryArcs,freshArcs,evalOrigin,amount,other,List.min?_cons] at * <;> omega
  | keep c w =>
    rcases fin3_cases c with rfl|rfl|rfl <;> rcases fin3_cases i with rfl|rfl|rfl <;>
      simp [D,R,update,origins,ordinaryArcs,freshArcs,evalOrigin,amount,List.min?_cons] at * <;> omega
  | remove c q k io =>
    change k=K at hk
    subst k
    cases io <;> rcases fin3_cases c with rfl|rfl|rfl <;> rcases fin3_cases i with rfl|rfl|rfl <;>
      simp [D,R,update,origins,ordinaryArcs,freshArcs,evalOrigin,amount,List.min?_cons] at * <;> omega

theorem norm_step (p : State) (o : Op) (K B : Int) (hp : Norm p) (hr : Range K B p)
    (hB : B≤K) (hw : 0≤amount o) (hwK : amount o≤K) (hk : sameK K o) (hl : allowed p o) :
    Norm (update o p) := by
  cases o with
  | idle =>
    have he : update .idle p=p := by
      funext n; rcases n with ⟨s,i⟩
      simp [update,origins,ordinaryArcs,freshArcs,evalOrigin]
    rwa [he]
  | upper c w => exact norm_upper p c w hp hl
  | lower c w => exact norm_lower p c w hp hl
  | keep c w => exact norm_keep p c w hp hw
  | remove c q k io =>
    change k=K at hk
    subst k
    exact norm_remove p c q K io hp hw hwK (fun i=>⟨by have h:=(hr i).1; omega,by have h:=(hr i).2; omega⟩)

def spent (ops : Nat→Op) : Nat→Int
| 0 => 0
| t+1 => spent ops t+amount (ops t)

theorem run_norm_range (K : Int) (ops : Nat→Op) (T : Nat)
    (hK : 0≤K)
    (hw : ∀ k<T,0≤amount (ops k))
    (hspent : ∀ k≤T,spent ops k≤K)
    (hk : ∀ k<T,sameK K (ops k))
    (hl : ∀ k<T,allowed (numerical ops (fun n=>if n.1 then 0 else K) k) (ops k)) :
    ∀ k≤T,0≤spent ops k ∧ Norm (numerical ops (fun n=>if n.1 then 0 else K) k) ∧
      Range K (spent ops k) (numerical ops (fun n=>if n.1 then 0 else K) k) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Int.le_refl _,norm_init K hK,?_⟩
    intro i; simp [numerical,spent,D,R]
  | succ k ih =>
    intro hT
    obtain ⟨h0,hn,hr⟩:=ih (by omega)
    have hkt:k<T := by omega
    have hw':=hw k hkt
    have hBound:=hspent (k+1) hT
    have hB:=hspent k (by omega)
    simp only [spent] at hBound
    have hwK : amount (ops k)≤K := by omega
    simp only [numerical,spent]
    exact ⟨by omega,norm_step _ _ K _ hn hr hB hw' hwK (hk k hkt) (hl k hkt),
      range_step _ _ K _ hn hr h0 hK hw' (hk k hkt)⟩

#print axioms norm_remove
#print axioms range_step
#print axioms norm_step
#print axioms run_norm_range
#print axioms norm_equiv
#print axioms norm_init
#print axioms norm_upper
#print axioms norm_lower
#print axioms norm_keep
end Q2UnboundedNorm
