import Q2ChosenTrace
import Q2TraceGlobal
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2Priority
open Q2TraceBuild Q2ChosenTrace

def score (B : Int) (a : Label) : Int :=
  (a.value*B-(a.mark:Int))*B-(a.birth:Int)

def Bounded (B : Int) (a : Label) : Prop :=
  0<B ∧ (a.mark:Int)<B ∧ (a.birth:Int)<B

theorem digit_strict (B x y a b : Int) (hB : 0<B) (hxy : x<y)
    (ha : 0≤a) (hb : b<B) : x*B-a<y*B-b := by
  have h := Int.mul_le_mul_of_nonneg_right (show x+1≤y by omega) (show 0≤B by omega)
  rw [Int.add_mul] at h
  omega

theorem score_prefer (B : Int) (a b : Label) (ha : Bounded B a) (hb : Bounded B b)
    (h : a.prefer b) : score B a≤score B b := by
  unfold Label.prefer at h
  rcases h with hv|⟨he,hm|⟨hme,hbirth⟩⟩
  · have h1 := digit_strict B a.value b.value (a.mark:Int) (b.mark:Int) ha.1 hv
      (Int.natCast_nonneg _) hb.2.1
    have h2 := digit_strict B _ _ (a.birth:Int) (b.birth:Int) ha.1 h1
      (Int.natCast_nonneg _) hb.2.2
    unfold score
    omega
  · have hh : a.value*B-(a.mark:Int)<b.value*B-(b.mark:Int) := by rw [he]; omega
    have h2 := digit_strict B _ _ (a.birth:Int) (b.birth:Int) ha.1 hh
      (Int.natCast_nonneg _) hb.2.2
    unfold score
    omega
  · unfold score
    rw [he,hme]
    omega

theorem score_strict (B : Int) (a b : Label) (ha : Bounded B a) (hb : Bounded B b)
    (h : a.prefer b) (hne : a≠b) : score B a<score B b := by
  unfold Label.prefer at h
  rcases h with hv|⟨he,hm|⟨hme,hbirth⟩⟩
  · have h1 := digit_strict B a.value b.value (a.mark:Int) (b.mark:Int) ha.1 hv
      (Int.natCast_nonneg _) hb.2.1
    exact digit_strict B _ _ (a.birth:Int) (b.birth:Int) ha.1 h1 (Int.natCast_nonneg _) hb.2.2
  · have hh : a.value*B-(a.mark:Int)<b.value*B-(b.mark:Int) := by rw [he]; omega
    exact digit_strict B _ _ (a.birth:Int) (b.birth:Int) ha.1 hh (Int.natCast_nonneg _) hb.2.2
  · have hne' : a.birth≠b.birth := by
      intro he'
      apply hne
      cases a;cases b;simp_all
    unfold score
    rw [he,hme]
    omega

theorem score_injective (B : Int) (a b : Label) (ha : Bounded B a) (hb : Bounded B b)
    (h : score B a=score B b) : a=b := by
  by_cases he : a=b
  · exact he
  · rcases prefer_total a b with hab|hba
    · have hh := score_strict B a b ha hb hab he
      omega
    · have hh := score_strict B b a hb ha hba (Ne.symm he)
      omega

theorem score_addOrd (B : Int) (a : Label) (d : Int) :
    score B (addOrd a d)=score B a+d*B*B := by
  unfold score addOrd
  dsimp
  rw [Int.add_mul]
  have he : a.value*B+d*B-(a.mark:Int) = a.value*B-(a.mark:Int)+d*B := by omega
  rw [he,Int.add_mul]
  omega

theorem row_bounded (ops : Nat→Op) (init : State) (t : Nat) (n : Node) (B : Int)
    (h : (t:Int)<B) : Bounded B (rows ops init t n) := by
  obtain ⟨_,hp⟩ := selected_trace ops init t n
  have hh := trace_timestamp_bound hp
  unfold Bounded
  omega

theorem ordinary_bounded (B : Int) (a : Label) (d : Int) (h : Bounded B a) :
    Bounded B (addOrd a d) := h

def enc (ops : Nat→Op) (init : State) (B : Int) (s : Bool) (t : Nat) (i : Fin 3) : Int :=
  score B (rows ops init t (s,i))

theorem bellman (ops : Nat→Op) (init : State) (B : Int) (s : Bool) (t : Nat) (i j : Fin 3)
    (d : Int) (hB : (t+1:Nat)<B) (h : Origin.ordinary i d∈ordinaryArcs (ops t) j) :
    enc ops init B s (t+1) j ≤ enc ops init B s t i+d*B*B := by
  have hh := (ordinary_shared (ops t) j i d s).mpr h
  have hc := cand_label ((chosen_spec (ops t) (rows ops init t) t (s,j)).2 _ hh)
  have h0 := row_bounded ops init t (s,i) B (by omega)
  have h1 := row_bounded ops init (t+1) (s,j) B hB
  have hpre : (rows ops init (t+1) (s,j)).prefer (addOrd (rows ops init t (s,i)) d) := hc
  have hs := score_prefer B _ _ h1 (ordinary_bounded B _ d h0) hpre
  rw [score_addOrd] at hs
  exact hs

theorem chosen_ordinary_eq (ops : Nat→Op) (init : State) (s : Bool) (t : Nat) (i j : Fin 3)
    (d : Int) (h : (chosen (ops t) (rows ops init t) t (s,j)).origin=Origin.ordinary i d) :
    rows ops init (t+1) (s,j)=addOrd (rows ops init t (s,i)) d ∧
    Origin.ordinary i d∈ordinaryArcs (ops t) j := by
  obtain ⟨a,ha,he⟩ := (chosen_spec (ops t) (rows ops init t) t (s,j)).1
  have hh := congrArg Candidate.origin he
  have hh' : (chosen (ops t) (rows ops init t) t (s,j)).origin=a := hh
  rw [h] at hh'
  subst a
  exact ⟨congrArg Candidate.label he,(ordinary_shared (ops t) j i d s).mp ha⟩

theorem chosen_tight (ops : Nat→Op) (init : State) (B : Int) (s : Bool) (t : Nat) (i j : Fin 3)
    (d : Int) (h : (chosen (ops t) (rows ops init t) t (s,j)).origin=Origin.ordinary i d) :
    enc ops init B s (t+1) j = enc ops init B s t i+d*B*B := by
  have hh := (chosen_ordinary_eq ops init s t i j d h).1
  unfold enc
  rw [hh,score_addOrd]

theorem smallest_tight (ops : Nat→Op) (init : State) (B : Int) (s : Bool) (t : Nat)
    (i j q : Fin 3) (a b : Int) (hB : (t+1:Nat)<B)
    (ho : (chosen (ops t) (rows ops init t) t (s,q)).origin=Origin.ordinary i a)
    (hj : Origin.ordinary j b∈ordinaryArcs (ops t) q)
    (he : enc ops init B s (t+1) q=enc ops init B s t j+b*B*B) : i.val≤j.val := by
  have h0 := row_bounded ops init t (s,j) B (by omega)
  have h1 := row_bounded ops init (t+1) (s,q) B hB
  have hh : score B (rows ops init (t+1) (s,q))=score B (addOrd (rows ops init t (s,j)) b) := by
    rw [score_addOrd]
    exact he
  have he' := score_injective B _ _ h1 (ordinary_bounded B _ b h0) hh
  exact chosen_smallest_ordinary ops init t (s,q) i j a b ho ((ordinary_shared _ _ _ _ _).mpr hj) he'

theorem actual_common_route (ops : Nat→Op) (init : State) (s r : Bool)
    (start len : Nat) (x y : Nat→Fin 3) (dx dy : Nat→Int)
    (hs : x 0=y 0) (he : x len=y len)
    (hx : ∀ k,k<len →
      (chosen (ops (start+k)) (rows ops init (start+k)) (start+k) (s,x (k+1))).origin=
      Origin.ordinary (x k) (dx k))
    (hy : ∀ k,k<len →
      (chosen (ops (start+k)) (rows ops init (start+k)) (start+k) (r,y (k+1))).origin=
      Origin.ordinary (y k) (dy k)) :
    ∀ k,k≤len→x k=y k := by
  let B : Int := (start+len+2:Nat)
  let f := fun k i => enc ops init B s (start+k) i
  let g := fun k i => enc ops init B r (start+k) i
  have ex (k : Nat) (hk : k<len) : Origin.ordinary (x k) (dx k)∈ordinaryArcs (ops (start+k)) (x (k+1)) :=
    (chosen_ordinary_eq ops init s (start+k) (x k) (x (k+1)) (dx k) (hx k hk)).2
  have ey (k : Nat) (hk : k<len) : Origin.ordinary (y k) (dy k)∈ordinaryArcs (ops (start+k)) (y (k+1)) :=
    (chosen_ordinary_eq ops init r (start+k) (y k) (y (k+1)) (dy k) (hy k hk)).2
  have hb (k : Nat) (hk : k<len) : ((start+k+1:Nat):Int)<B := by unfold B; omega
  have xf (k : Nat) (hk : k<len) : f (k+1) (x (k+1))=f k (x k)+dx k*B*B := by
    exact chosen_tight ops init B s (start+k) (x k) (x (k+1)) (dx k) (hx k hk)
  have yg (k : Nat) (hk : k<len) : g (k+1) (y (k+1))=g k (y k)+dy k*B*B := by
    exact chosen_tight ops init B r (start+k) (y k) (y (k+1)) (dy k) (hy k hk)
  have xg (k : Nat) (hk : k<len) : g (k+1) (x (k+1))≤g k (x k)+dx k*B*B := by
    exact bellman ops init B r (start+k) (x k) (x (k+1)) (dx k) (hb k hk) (ex k hk)
  have yf (k : Nat) (hk : k<len) : f (k+1) (y (k+1))≤f k (y k)+dy k*B*B := by
    exact bellman ops init B s (start+k) (y k) (y (k+1)) (dy k) (hb k hk) (ey k hk)
  let gx := fun k => g k (x k)-f k (x k)
  let gy := fun k => g k (y k)-f k (y k)
  have down : ∀ k,k<len→gx (k+1)≤gx k := by
    intro k hk
    have h1 := xg k hk
    have h2 := xf k hk
    unfold gx
    omega
  have up : ∀ k,k<len→gy k≤gy (k+1) := by
    intro k hk
    have h1 := yf k hk
    have h2 := yg k hk
    unfold gy
    omega
  have hstart : gx 0=gy 0 := by simp [gx,gy,hs]
  have hend : gx len=gy len := by simp [gx,gy,he]
  have hxend := GilbertQ2TraceGlobal.monotone_ge_segment gx len down 0 len (Nat.zero_le _) (Nat.le_refl _)
  have hyend := GilbertQ2TraceGlobal.monotone_le_segment gy len up 0 len (Nat.zero_le _) (Nat.le_refl _)
  have ex0 : gx 0=gx len := by omega
  have ey0 : gy 0=gy len := by omega
  have xconst (k : Nat) (hk : k≤len) : gx k=gx 0 := by
    have h1 := GilbertQ2TraceGlobal.monotone_ge_segment gx len down 0 k (Nat.zero_le _) hk
    have h2 := GilbertQ2TraceGlobal.monotone_ge_segment gx len down k len hk (Nat.le_refl _)
    omega
  have yconst (k : Nat) (hk : k≤len) : gy k=gy 0 := by
    have h1 := GilbertQ2TraceGlobal.monotone_le_segment gy len up 0 k (Nat.zero_le _) hk
    have h2 := GilbertQ2TraceGlobal.monotone_le_segment gy len up k len hk (Nat.le_refl _)
    omega
  have xgt (k : Nat) (hk : k<len) : g (k+1) (x (k+1))=g k (x k)+dx k*B*B := by
    have h1 := xconst k (by omega)
    have h2 := xconst (k+1) (by omega)
    have h3 := xf k hk
    unfold gx at h1 h2
    omega
  have yft (k : Nat) (hk : k<len) : f (k+1) (y (k+1))=f k (y k)+dy k*B*B := by
    have h1 := yconst k (by omega)
    have h2 := yconst (k+1) (by omega)
    have h3 := yg k hk
    unfold gy at h1 h2
    omega
  have backwards (k : Nat) (hk : k<len) (h : x (k+1)=y (k+1)) : x k=y k := by
    have h1 := ey k hk
    have h2 := yft k hk
    rw [←h] at h1 h2
    have h3 := smallest_tight ops init B s (start+k) (x k) (y k) (x (k+1))
      (dx k) (dy k) (hb k hk) (hx k hk) h1 h2
    have h4 := ex k hk
    have h5 := xgt k hk
    rw [h] at h4 h5
    have h6 := smallest_tight ops init B r (start+k) (y k) (x k) (y (k+1))
      (dy k) (dx k) (hb k hk) (hy k hk) h4 h5
    apply Fin.ext
    omega
  have back (j : Nat) (hj : j≤len) : x (len-j)=y (len-j) := by
    induction j with
    | zero => simpa using he
    | succ j ih =>
      apply backwards (len-(j+1)) (by omega)
      have h : len-(j+1)+1=len-j := by omega
      rw [h]
      exact ih (by omega)
  intro k hk
  have h := back (len-k) (by omega)
  have h' : len-(len-k)=k := by omega
  simpa only [h'] using h

#print axioms actual_common_route
#print axioms score_prefer
#print axioms score_injective
#print axioms bellman
#print axioms chosen_tight
#print axioms smallest_tight
end Q2Priority
