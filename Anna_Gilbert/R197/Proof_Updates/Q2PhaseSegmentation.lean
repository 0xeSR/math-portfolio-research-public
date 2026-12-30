import Q2TraceGlobal
namespace GilbertQ2PhaseSegmentation
set_option autoImplicit false
set_option maxHeartbeats 2000000
abbrev Slot := Fin 3

def meetTimes (x y:Nat→Slot) (lo hi:Nat) : List Nat :=
  (List.range (hi+1)).filter (fun t=>decide (lo≤t ∧ x t=y t))

theorem meetTimes_mem (x y:Nat→Slot) (lo hi t:Nat) :
    t∈meetTimes x y lo hi ↔ lo≤t ∧ t≤hi ∧ x t=y t := by
  simp only [meetTimes,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨ht,hl,hxy⟩
    exact ⟨hl,by omega,hxy⟩
  · rintro ⟨hl,ht,hxy⟩
    exact ⟨by omega,hl,hxy⟩

/- Extract the actual connected common portion from the common-route
convexity theorem; no assumed interval endpoints. -/
theorem meeting_interval (x y:Nat→Slot) (lo hi:Nat)
    (convex:∀ a b c,lo≤a→a≤b→b≤c→c≤hi→x a=y a→x c=y c→x b=y b) :
    (∀ t,lo≤t→t≤hi→x t≠y t) ∨
    ∃ u v, lo≤u ∧ u≤v ∧ v≤hi ∧
      (∀ t,u≤t→t≤v→x t=y t) ∧
      (∀ t,lo≤t→t<u→x t≠y t) ∧
      (∀ t,v<t→t≤hi→x t≠y t) := by
  let L:=meetTimes x y lo hi
  cases hm:L.min? with
  | none =>
    have hnil:L=[]:=List.min?_eq_none_iff.mp hm
    left
    intro t ht hh hxy
    have hmem:t∈L:=(meetTimes_mem x y lo hi t).mpr ⟨ht,hh,hxy⟩
    rw [hnil] at hmem
    simp at hmem
  | some u =>
    have hmin:=List.min?_eq_some_iff.mp hm
    cases hx:L.max? with
    | none =>
      have hnil:L=[]:=List.max?_eq_none_iff.mp hx
      have hmem:=hmin.1
      rw [hnil] at hmem
      simp at hmem
    | some v =>
      have hmax:=List.max?_eq_some_iff.mp hx
      have hu:lo≤u∧u≤hi∧x u=y u:=(meetTimes_mem x y lo hi u).mp hmin.1
      have hv:lo≤v∧v≤hi∧x v=y v:=(meetTimes_mem x y lo hi v).mp hmax.1
      have huv:u≤v:=hmin.2 v hmax.1
      right
      refine ⟨u,v,hu.1,huv,hv.2.1,?_,?_,?_⟩
      · intro t hu' hv'
        exact convex u t v hu.1 hu' hv' hv.2.1 hu.2.2 hv.2.2
      · intro t ht htu he
        have hmem:t∈L:=(meetTimes_mem x y lo hi t).mpr ⟨ht,by omega,he⟩
        have hle:=hmin.2 t hmem
        omega
      · intro t hvt ht he
        have hmem:t∈L:=(meetTimes_mem x y lo hi t).mpr ⟨by omega,ht,he⟩
        have hle:=hmax.2 t hmem
        omega

def switches (x:Nat→Slot) (t:Nat) : Bool := decide (x t≠x (t+1))

def countFrom (s:Nat→Bool) (t:Nat) : Nat→Nat
  | 0=>0
  | n+1=>(if s t then 1 else 0)+countFrom s (t+1) n

theorem count_le_len (s:Nat→Bool) (t n:Nat) : countFrom s t n≤n := by
  induction n generalizing t with
  | zero => simp [countFrom]
  | succ n ih =>
    have h:=ih (t+1)
    simp only [countFrom]
    split <;> omega

theorem count_concat (s:Nat→Bool) (t p q:Nat) :
    countFrom s t p+countFrom s (t+p) q=countFrom s t (p+q) := by
  induction p generalizing t with
  | zero => simp [countFrom]
  | succ p ih =>
    have h:=ih (t+1)
    have he:t+(p+1)=t+1+p := by omega
    have hl:p+1+q=(p+q)+1 := by omega
    rw [he,hl]
    simp only [countFrom]
    omega

theorem count_congr (s r:Nat→Bool) (t n:Nat)
    (h:∀ k,t≤k→k<t+n→s k=r k) :
    countFrom s t n=countFrom r t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have hh:s t=r t:=h t (Nat.le_refl _) (by omega)
    have ht:=ih (t+1) (fun k hk hl=>h k (by omega) (by omega))
    simp only [countFrom,hh,ht]

def DisjointBound (x y:Nat→Slot) (lo hi:Nat) : Prop :=
  ∀ a b,lo≤a→a≤b→b≤hi→(∀ t,a≤t→t≤b→x t≠y t)→
    countFrom (switches x) a (b-a)≤1 ∧
    countFrom (switches y) a (b-a)≤1

/- The prefix before an actual first meeting and the suffix after an
actual last meeting each contain at most one purely disjoint switch
and one connecting step. -/
theorem beforeMeeting_bound (x y:Nat→Slot) (lo hi u:Nat)
    (hlo:lo≤u) (hhi:u≤hi)
    (hd:∀ t,lo≤t→t<u→x t≠y t) (hb:DisjointBound x y lo hi) :
    countFrom (switches x) lo (u-lo)≤2 ∧ countFrom (switches y) lo (u-lo)≤2 := by
  by_cases he:u=lo
  · subst u
    simp [countFrom]
  · have hh:lo≤u-1:=by omega
    have hdis:=hb lo (u-1) (Nat.le_refl _) hh (by omega)
      (fun t ht ht'=>hd t ht (by omega))
    have hlen:u-lo=(u-1-lo)+1:=by omega
    have hx:=count_concat (switches x) lo (u-1-lo) 1
    have hy:=count_concat (switches y) lo (u-1-lo) 1
    have hbx:=count_le_len (switches x) (lo+(u-1-lo)) 1
    have hby:=count_le_len (switches y) (lo+(u-1-lo)) 1
    rw [hlen]
    omega

theorem afterMeeting_bound (x y:Nat→Slot) (lo hi v:Nat)
    (hlo:lo≤v) (hhi:v≤hi)
    (hd:∀ t,v<t→t≤hi→x t≠y t) (hb:DisjointBound x y lo hi) :
    countFrom (switches x) v (hi-v)≤2 ∧ countFrom (switches y) v (hi-v)≤2 := by
  by_cases he:v=hi
  · subst v
    simp [countFrom]
  · have hh:v+1≤hi:=by omega
    have hdis:=hb (v+1) hi (by omega) hh (Nat.le_refl _)
      (fun t ht ht'=>hd t (by omega) ht')
    have hlen:hi-v=1+(hi-(v+1)):=by omega
    have hx:=count_concat (switches x) v 1 (hi-(v+1))
    have hy:=count_concat (switches y) v 1 (hi-(v+1))
    have hbx:=count_le_len (switches x) v 1
    have hby:=count_le_len (switches y) v 1
    rw [hlen]
    omega

theorem shared_counts (x y:Nat→Slot) (u v:Nat)
    (huv:u≤v) (h:∀ t,u≤t→t≤v→x t=y t) :
    countFrom (switches x) u (v-u)=countFrom (switches y) u (v-u) := by
  apply count_congr
  intro t ht hlt
  have h0:=h t ht (by omega)
  have h1:=h (t+1) (by omega) (by omega)
  simp [switches,h0,h1]

/- Every actual mark-free overlap yields bounded disjoint tails and
a single shared switch count. The two histories' common counts agree. -/
theorem phase_decomposition (x y:Nat→Slot) (lo hi:Nat) (hlo:lo≤hi)
    (convex:∀ a b c,lo≤a→a≤b→b≤c→c≤hi→x a=y a→x c=y c→x b=y b)
    (hb:DisjointBound x y lo hi) :
    ∃ pa pb c qa qb,
      pa≤2 ∧ pb≤2 ∧ qa≤2 ∧ qb≤2 ∧
      countFrom (switches x) lo (hi-lo)=pa+c+qa ∧
      countFrom (switches y) lo (hi-lo)=pb+c+qb := by
  rcases meeting_interval x y lo hi convex with h|h
  · have hd:=hb lo hi (Nat.le_refl _) hlo (Nat.le_refl _) h
    refine ⟨countFrom (switches x) lo (hi-lo),countFrom (switches y) lo (hi-lo),0,0,0,?_,?_,?_,?_,?_,?_⟩
    all_goals omega
  · obtain ⟨u,v,hu,huv,hv,hm,hpre,hpost⟩:=h
    have hp:=beforeMeeting_bound x y lo hi u hu (by omega) hpre hb
    have hq:=afterMeeting_bound x y lo hi v (by omega) hv hpost hb
    have hshared:=shared_counts x y u v huv hm
    refine ⟨countFrom (switches x) lo (u-lo),countFrom (switches y) lo (u-lo),
      countFrom (switches x) u (v-u),countFrom (switches x) v (hi-v),
      countFrom (switches y) v (hi-v),hp.1,hp.2,hq.1,hq.2,?_,?_⟩
    · have h1:=count_concat (switches x) lo (u-lo) (v-u)
      have h2:=count_concat (switches x) lo (v-lo) (hi-v)
      have he:lo+(u-lo)=u:=by omega
      have hf:(u-lo)+(v-u)=v-lo:=by omega
      have hg:lo+(v-lo)=v:=by omega
      have hh:(v-lo)+(hi-v)=hi-lo:=by omega
      rw [he,hf] at h1
      rw [hg,hh] at h2
      omega
    · have h1:=count_concat (switches y) lo (u-lo) (v-u)
      have h2:=count_concat (switches y) lo (v-lo) (hi-v)
      have he:lo+(u-lo)=u:=by omega
      have hf:(u-lo)+(v-u)=v-lo:=by omega
      have hg:lo+(v-lo)=v:=by omega
      have hh:(v-lo)+(hi-v)=hi-lo:=by omega
      rw [he,hf] at h1
      rw [hg,hh] at h2
      omega

#print axioms meeting_interval
#print axioms beforeMeeting_bound
#print axioms afterMeeting_bound
#print axioms shared_counts
#print axioms phase_decomposition
end GilbertQ2PhaseSegmentation
