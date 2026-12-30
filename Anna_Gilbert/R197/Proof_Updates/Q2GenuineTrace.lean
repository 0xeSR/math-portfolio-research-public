import Q2ActualAtomsBridge
namespace GilbertQ2GenuineTrace
open Q2Disjoint Q2TraceBuild Q2ChosenTrace Q2Offsets Q2History Q2Tails Q2Centers
set_option autoImplicit false
set_option maxHeartbeats 4000000

def nongenuine (K:Int) (n:Node) (v:Int) : Prop := if n.1 then 0≤v else K≤v

/- A sentinel-origin distance can never become a genuine finite
   coordinate: ordinary increments are nonnegative, and a mark of
   magnitude less than K leaves a nonnegative demand. -/
theorem nongenuine_future {ops:Nat→Op} {init:State} {T:Nat} {n:Node}
    (H:Hist ops init T n) (K:Int) (a b:Nat) (ha:H.start≤a) (hab:a≤b) (hb:b≤T)
    (hUpper:∀ k<T,∀ c w,ops k=.upper c w→0<w)
    (hKeep:∀ k<T,∀ c w,ops k=.keep c w→0≤w)
    (hMark:∀ k<T,∀ j d i,Origin.mark j d∈origins (ops k) (true,i)→-K≤d)
    (h0:nongenuine K (H.path a) (rows ops init a (H.path a)).value) :
    nongenuine K (H.path b) (rows ops init b (H.path b)).value := by
  have aux (len:Nat) (hl:a+len≤T) : nongenuine K (H.path (a+len)) (rows ops init (a+len) (H.path (a+len))).value := by
    induction len with
    | zero=>simpa using h0
    | succ len ih=>
      let k:=a+len
      have hk:k<T:=by unfold k;omega
      have hka:H.start≤k:=by unfold k;omega
      have hOld:=ih (by omega)
      change nongenuine K (H.path k) (rows ops init k (H.path k)).value at hOld
      have hStep:=H.steps k hka hk
      have hv:=history_value_step H k hka hk
      change nongenuine K (H.path (k+1)) (rows ops init (k+1) (H.path (k+1))).value
      rw [hv]
      rcases hStep with h|h
      · have hd:=ordinary_nonnegative (ops k) (H.path k).2 (H.path (k+1)).2 (H.delta k)
          (ordinary_available h.2) (hUpper k hk) (hKeep k hk)
        unfold nongenuine at *
        rw [←h.1]
        cases hs:(H.path k).1 <;> simp [hs] at * <;> omega
      · have hmem:Origin.mark (H.path k).2 (H.delta k)∈origins (ops k) (true,(H.path (k+1)).2):=by
          have hs: H.path (k+1)=(true,(H.path (k+1)).2):=Prod.ext h.1.2 rfl
          have hh: selectedOrigin ops init k (H.path (k+1))=Origin.mark (H.path k).2 (H.delta k):=h.2
          have hm:=(selected_origin_spec ops init k (H.path (k+1))).1
          rwa [hh,hs] at hm
        have hd:=hMark k hk _ _ _ hmem
        simp [nongenuine,h.1.1,h.1.2] at hOld ⊢
        omega
  have hh:=aux (b-a) (by omega)
  rwa [show a+(b-a)=b by omega] at hh

theorem earlier_distance_finite {ops:Nat→Op} {init:State} {T:Nat} {n:Node}
    (H:Hist ops init T n) (K:Int) (a:Nat) (ha:H.start≤a) (haT:a≤T)
    (hUpper:∀ k<T,∀ c w,ops k=.upper c w→0<w)
    (hKeep:∀ k<T,∀ c w,ops k=.keep c w→0≤w)
    (hMark:∀ k<T,∀ j d i,Origin.mark j d∈origins (ops k) (true,i)→-K≤d)
    (hfinal:¬nongenuine K n (rows ops init T n).value) (hD:(H.path a).1=false) :
    (rows ops init a (H.path a)).value<K := by
  by_cases h:(rows ops init a (H.path a)).value<K
  · exact h
  · exfalso
    have h0:nongenuine K (H.path a) (rows ops init a (H.path a)).value:=by simp [nongenuine,hD];omega
    have h1:=nongenuine_future H K a T ha haT (Nat.le_refl _) hUpper hKeep hMark h0
    rw [H.endpoint] at h1
    exact hfinal h1

#print axioms earlier_distance_finite
end GilbertQ2GenuineTrace
