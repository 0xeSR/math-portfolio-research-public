import ACSKVMass
import ACSKFinal
namespace ACSKGraph
open ACSK
noncomputable section

def rg {A B : Type*} (f : A → B) (g : ACSK.Group A) : ACSK.Group B := ⟨f g.vertex,g.weight,g.multiplicity⟩
def rr {A B : Type*} (f : A → B) (t : ACSK.Group A × List A) := (rg f t.1,t.2.map f)

lemma bind_map {A B C : Type*} (D : Law A) (f : A → B) (F : B → Law C) :
    bindL (mapL D f) F = bindL D (fun a => F (f a)) := by simp [bindL,mapL,List.flatMap_map,Function.comp_def]

lemma draws_map {A B : Type*} (D : Law A) (f : A → B) (k : ℕ) :
    draws (mapL D f) k = mapL (draws D k) (List.map f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [draws,draws,ih,bind_map,mapL_bindL];congr 1;funext a
    rw [mapL_mapL,mapL_mapL];rfl

lemma groupDraw_map {A B : Type*} (k : ℕ) (f : A → B) (g : ACSK.Group A) (gs : List (ACSK.Group A)) :
    groupDraw k (rg f g) (gs.map (rg f)) = mapL (groupDraw k g gs) (List.map f) := by
  have he : recipientLaw (gs.map (rg f)) = mapL (recipientLaw gs) f := by
    simp [recipientLaw,rg,total,mapL,List.map_map,Function.comp_def]
  unfold groupDraw
  rw [he,draws_map]
  rfl

theorem record_map {A B : Type*} (f : A → B) (k : ℕ) (gs : List (ACSK.Group A)) :
    starRecord k (gs.map (rg f)) = mapL (starRecord k gs) (List.map (rr f)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases gs with
    | nil => rfl
    | cons h hs =>
      simp only [List.map_cons,starRecord] at ⊢
      rw [mapL_bindL,←List.map_cons,groupDraw_map,bind_map]
      congr 1;funext ys
      rw [ih,mapL_mapL,mapL_mapL];rfl

def safeL {N q k P : ℕ} (_hN : q+4*k<N) : UVertex → V N P
| .inl i => if hi:i<N then .h ⟨i,hi⟩ else .u
| .inr none => .v
| .inr (some i) => if hi:q+i<N then .h ⟨q+i,hi⟩ else .u

lemma safe_v {N q k P : ℕ} (hN : q+4*k<N) (y : UVertex) :
    safeL (P:=P) hN y = .v ↔ y = uV := by
  rcases y with a|_|a <;> simp [safeL,uV] <;> split_ifs <;> simp

lemma safe_mark {N q k P : ℕ} (hN : q+4*k<N) (g : ACSK.Group UVertex) :
    realMarked hN (rg (safeL (P:=P) hN) g) → UMarked g := by
  obtain ⟨v,w,c⟩ := g
  rcases v with a|_|a
  · exact fun _ => ⟨_,rfl⟩
  · rintro ⟨i,hi⟩;simp [rg,safeL,excV] at hi
  · rintro ⟨i,hi⟩;simp [rg,safeL,excV] at hi
    split_ifs at hi <;> simp [Fin.ext_iff] at hi
    have := i.isLt;omega

lemma safe_gs {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) :
    uGS N q k P hN M = (uGroups k q 0).map (rg (safeL hN)) := by
  rw [uGS,grouped_u_exact,abstract_prefix_list]
  simp only [Nat.zero_add,wGroups,List.map_append,List.map_map,List.map_cons,Function.comp_def]
  rw [←List.map_coe_finRange_eq_range (n:=q),←List.map_coe_finRange_eq_range (n:=k)]
  simp only [List.map_map,Function.comp_def]
  congr 1
  · apply List.map_congr_left;intro i _;have h : i.val<N := by omega
    simp [rg,safeL,excV,uGroup,h]
  · congr 1;apply List.map_congr_left;intro i _;have h : q+i.val<N := by omega
    simp [rg,safeL,ordV,h]

theorem actual_u_probability {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hk : 2 ≤ k) (hq : q ≤ k) :
    (1/(2*(k:ℝ)^2))^q ≤ prob (starRecord k (uGS N q k P hN M))
      (recordsGood (realMarked hN) (fun _ => firstOnly .v)) := by
  rw [safe_gs hN M,record_map,prob_map]
  apply (u_prefix_probability k q hk hq).trans
  apply prob_mono _ (starRecord_good k _ (u_pos k q 0))
  intro z _ hz b hb hm
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  have hh := hz c hc (safe_mark hN c.1 hm)
  obtain ⟨g,ys⟩ := c
  cases ys with
  | nil => exact False.elim hh
  | cons y ys =>
    obtain ⟨hy,hn⟩ := hh
    refine ⟨(safe_v hN y).mpr hy,?_⟩
    rintro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact fun h => hn a ha ((safe_v hN a).mp h)

theorem actual_pair_probability {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM : 0<M) (hk : 3 ≤ k) (hq : q ≤ k) :
    prefixBound k q ≤ prob
      (bindL (starRecord k (uGS N q k P hN M)) (fun z => mapL (starRecord k (vGS hN M z)) (fun w => (z,w))))
      (fun zw => recordsGood (realMarked hN) (fun _ => firstOnly .v) zw.1 ∧
        recordsGood (realMarked hN) (fun _ => allP (fun x => x=bridgeV hN)) zw.2) := by
  let D := starRecord k (uGS N q k P hN M)
  let Q := recordsGood (realMarked (P:=P) hN) (fun _ => firstOnly .v)
  have hg : good D := starRecord_good k _ (fun g hg => (u_pos_copies hN M (by omega) g hg).1)
  have hh := bind_lower D hg (fun z => mapL (starRecord k (vGS hN M z)) (fun w => (z,w)))
    (fun z _ => good_map _ (starRecord_good _ _ (actual_positive _ _)) _) Q
    (fun zw => Q zw.1 ∧ recordsGood (realMarked hN) (fun _ => allP (fun x => x=bridgeV hN)) zw.2)
    ((1/(7*(k:ℝ)^2))^q) (fun z hz hp => by
      rw [prob_map]
      change _ ≤ prob _ (fun w => Q z.1 ∧ _)
      simpa only [hp,true_and] using actual_v_mark_probability hN M hM hk hq hz hp)
  rw [←prefix_product,mul_comm]
  exact (mul_le_mul_of_nonneg_left (actual_u_probability hN M (by omega) hq) (by positivity)).trans hh

#print axioms actual_u_probability
#print axioms actual_pair_probability
end
end ACSKGraph
