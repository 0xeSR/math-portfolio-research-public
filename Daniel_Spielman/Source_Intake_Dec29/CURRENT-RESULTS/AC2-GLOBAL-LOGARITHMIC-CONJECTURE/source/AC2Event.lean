import AC2Sampler
open Classical
namespace AC2
noncomputable section

lemma prob_map {A B:Type*}(D:Law A)(f:A→B)(P:B→Prop):
    prob (mapL D f) P=prob D (fun a=>P (f a)):=by
  unfold prob;rw [expect_map];rfl
lemma prob_bind {A B:Type*}(D:Law A)(F:A→Law B)(P:B→Prop):
    prob (bindL D F) P=expect D (fun a=>prob (F a) P):=by unfold prob;rw [expect_bind]
lemma prob_pure {A:Type*}(a:A)(P:A→Prop):prob (pureL a) P=if P a then 1 else 0:=by unfold prob;rw [expect_pure]
lemma prob_false {A:Type*}(D:Law A):prob D (fun _=>False)=0:=by unfold prob;simp [expect_const]
lemma prob_all {A:Type*}(D:Law A)(h:good D):prob D (fun _=>True)=1:=by unfold prob;simp;exact h.2

lemma prob_pred_congr {A:Type*}(D:Law A)(P Q:A→Prop)(h:∀a,P a↔Q a):prob D P=prob D Q:=by
  have hp:P=Q:=funext fun a=>propext (h a)
  rw [hp]

lemma prob_bind_lower {A B:Type*}(D:Law A)(hD:good D)(F:A→Law B)
    (hF:∀z∈D,good (F z.1))(P:A→Prop)(Q:B→Prop)(q:ℝ)
    (h:∀z∈D,P z.1→q≤prob (F z.1) Q):
    prob D P*q≤prob (bindL D F) Q:=by
  rw [prob_bind,mul_comm]
  unfold prob
  rw [←expect_scale]
  apply expect_mono D hD.1
  intro z hz
  by_cases hp:P z.1
  · simpa [hp] using h z hz hp
  · simpa [hp] using prob_nonneg _ (hF z hz) Q

lemma prob_draws_all {A:Type*}(D:Law A)(h:good D)(P:A→Prop)(k:ℕ):
    prob (draws D k) (fun es=>∀a∈es,P a)=(prob D P)^k:=by
  induction k with
  |zero=>simp [draws,prob_pure]
  |succ k ih=>
    simp only [draws,prob_bind,prob_map]
    have he (a:A):prob (draws D k) (fun es=>∀b∈a::es,P b)=
        (if P a then prob (draws D k) (fun es=>∀b∈es,P b) else 0):=by
      by_cases ha:P a
      · rw [if_pos ha];apply prob_pred_congr;intro es;simp [ha]
      · rw [if_neg ha,←prob_false (draws D k)]
        apply prob_pred_congr;intro es;simp [ha]
    simp_rw [he,ih]
    have he2:(fun a:A=>if P a then prob D P^k else 0)=fun a=>(prob D P^k)*(if P a then 1 else 0):=by
      funext a;split_ifs <;> ring
    rw [he2,expect_scale]
    change prob D P^k*prob D P=prob D P^(k+1)
    rw [pow_succ]

def bNeighbor {V:Type*}(b:V):Neighbor V:=⟨b,1,2⟩
def aNeighbor {V:Type*}(a:V):Neighbor V:=⟨a,2,2⟩
def spokes {V:Type*}(bs:List V)(a:V):List (Neighbor V):=bs.map bNeighbor++[aNeighbor a]
lemma spokes_valid {V:Type*}(bs:List V)(a:V):validN (spokes bs a):=by
  intro b hb
  rcases List.mem_append.mp hb with hb|hb
  · obtain ⟨v,_,rfl⟩:=List.mem_map.mp hb
    norm_num [bNeighbor]
  · simp only [List.mem_singleton] at hb;subst b;norm_num [aNeighbor]
lemma spokes_ne {V:Type*}(bs:List V)(a:V):spokes bs a≠[]:=by simp [spokes]
lemma spokes_cons {V:Type*}(b:V)(bs:List V)(a:V):spokes (b::bs) a=bNeighbor b::spokes bs a:=rfl
lemma spokes_mass {V:Type*}(bs:List V)(a:V):dmass (spokes bs a)=(bs.length:ℝ)+2:=by
  induction bs with
  |nil=>simp [dmass,sumN,spokes,aNeighbor]
  |cons b bs ih=>change 1+dmass (spokes bs a)=((bs.length+1:ℕ):ℝ)+2;rw [ih];push_cast;ring

lemma spokes_indicator_sum {V:Type*}(bs:List V)(a:V)(x:V→ℝ)
    (hx:x a=1)(hB:∀b∈bs,x b=0):
    sumN (spokes bs a) (fun u=>u.weight*(if x u.vertex=0 then 1 else 0))=(bs.length:ℝ):=by
  induction bs with
  |nil=>simp [spokes,sumN,aNeighbor,hx]
  |cons b bs ih=>
    change 1*(if x b=0 then 1 else 0)+sumN (spokes bs a) _=((bs.length+1:ℕ):ℝ)
    rw [if_pos (hB b (by simp)),ih (fun b hb=>hB b (by simp [hb]))]
    push_cast;ring

lemma avoid_A_one {V:Type*}(d:ℝ)(b a:V)(bs:List V)(x:V→ℝ)(hx:x a=1)(hB:∀v∈bs,x v=0):
    prob (sampleOne d (bNeighbor b) (spokes bs a)) (fun e=>x e.right=0)=
      (bs.length:ℝ)/(bs.length+2):=by
  unfold sampleOne
  rw [prob_map]
  unfold prob
  rw [expect_drawNeighbors]
  change sumN (spokes bs a) (fun u=>u.weight*(if x u.vertex=0 then 1 else 0))/dmass (spokes bs a)=_
  rw [spokes_indicator_sum bs a x hx hB,spokes_mass]

lemma sampleOne_left {V:Type*}(d:ℝ)(a:Neighbor V)(ns:List (Neighbor V))(e:Edge V)(he:e∈(sampleOne d a ns).map Prod.fst):
    e.left=a.vertex:=by
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp he
  unfold sampleOne mapL at hz
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hz
  rfl

lemma draws_support {A:Type*}(D:Law A)(k:ℕ)(P:A→Prop)(h:∀z∈D,P z.1):
    ∀z∈draws D k,∀b∈z.1,P b:=by
  induction k with
  |zero=>intro z hz b hb;simp [draws,pureL] at hz;subst z;simp at hb
  |succ k ih=>
    intro z hz b hb
    simp only [draws,bindL] at hz
    obtain ⟨c,hc,hz⟩:=List.mem_flatMap.mp hz
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hz
    simp only [mapL] at hw
    obtain ⟨es,hes,rfl⟩:=List.mem_map.mp hw
    rcases List.mem_cons.mp hb with hbc|hb
    · subst b;exact h c hc
    · exact ih es hes b hb

lemma avoid_energy_zero {V:Type*}(d:ℝ)(b a:V)(bs:List V)(x:V→ℝ)(hb:x b=0)
    (z:List (Edge V)×ℝ)(hz:z∈draws (sampleOne d (bNeighbor b) (spokes bs a)) 2)
    (h:∀e∈z.1,x e.right=0):energy x z.1=0:=by
  have hleft:=draws_support _ 2 (fun e:Edge V=>e.left=b)
    (fun e he=>sampleOne_left _ _ _ _ (List.mem_map.mpr ⟨e,he,rfl⟩)) z hz
  unfold energy
  have hh:(z.1.map (edgeEnergy x))=z.1.map (fun _=>0):=by
    apply List.map_congr_left
    intro e he
    unfold edgeEnergy
    rw [hleft e he,hb,h e he,sub_self,zero_pow (by decide),mul_zero]
  rw [hh]
  simp

/-- A singleton tail yields two deterministic parallel edges to A. -/
lemma last_B_event {V:Type*}(d:ℝ)(b a:V)(x:V→ℝ)(hb:x b=0)(ha:x a=1):
    prob (sampler d (spokes [b] a)) (fun es=>energy x es=2/d)=1:=by
  have he:sampleOne d (bNeighbor b) (spokes [] a)=pureL (⟨b,a,1/d⟩:Edge V):=by
    simp [sampleOne,drawNeighbors,mapL,pureL,spokes,bNeighbor,aNeighbor,sourceCopies,dmass,sumN]
  change prob (sampler d (bNeighbor b::spokes [] a)) _=1
  rw [sampler,if_neg (spokes_ne [] a),he]
  have htail:sampler d (spokes [] a)=pureL []:=by simp [spokes,sampler]
  rw [htail]
  simp [sourceCopies,bNeighbor,draws,bindL,mapL,pureL,prob,expect,energy,edgeEnergy,hb,ha,two_mul,mul_two]
  ring

/-- Exact polynomially rare A-cut event in the actual finite SM2.3 sampler:
r unit B spokes, unique last spoke of weight 2. -/
theorem actual_bad_star_probability {V:Type*}(d:ℝ)(bs:List V)(a:V)(x:V→ℝ)
    (ha:x a=1)(hB:∀b∈bs,x b=0)(hne:bs≠[]):
    4/((bs.length:ℝ)^2*((bs.length:ℝ)+1)^2) ≤
      prob (sampler d (spokes bs a)) (fun es=>energy x es=2/d):=by
  induction bs with
  |nil=>contradiction
  |cons b bs ih=>
    have hb:x b=0:=hB b (by simp)
    by_cases hnil:bs=[]
    · subst bs;rw [last_B_event d b a x hb ha];norm_num
    · have hbb:∀v∈bs,x v=0:=fun v hv=>hB v (by simp [hv])
      let D:=draws (sampleOne d (bNeighbor b) (spokes bs a)) 2
      let F:List (Edge V)→Law (List (Edge V)):=fun es=>mapL (sampler d (spokes bs a)) (fun rest=>es++rest)
      let P (es:List (Edge V)):Prop:=∀e∈es,x e.right=0
      have hg:good (sampleOne d (bNeighbor b) (spokes bs a)):=sampleOne_good _ _ _ (spokes_valid bs a) (spokes_ne bs a)
      have hD:good D:=draws_good _ hg _
      have hP:prob D P=((bs.length:ℝ)/(bs.length+2))^2:=by
        unfold D P
        rw [prob_draws_all _ hg,avoid_A_one d b a bs x ha hbb]
      have hF:∀z∈D,good (F z.1):=fun _ _=>good_map _ (sampler_good d _ (spokes_valid bs a)) _
      have hL:=prob_bind_lower D hD F hF P (fun es=>energy x es=2/d)
        (4/((bs.length:ℝ)^2*((bs.length:ℝ)+1)^2)) (by
          intro z hz hp
          have hz0:=avoid_energy_zero d b a bs x hb z hz hp
          unfold F
          rw [prob_map]
          have he:(fun rest=>energy x (z.1++rest)=2/d)=(fun rest=>energy x rest=2/d):=by funext rest;rw [energy_append,hz0,zero_add]
          rw [he]
          exact ih hbb hnil)
      rw [hP] at hL
      have hr:0<(bs.length:ℝ):=by exact_mod_cast List.length_pos_iff.mpr hnil
      have hh:4/(((b::bs).length:ℝ)^2*(((b::bs).length:ℝ)+1)^2)=
          ((bs.length:ℝ)/(bs.length+2))^2*(4/((bs.length:ℝ)^2*((bs.length:ℝ)+1)^2)):=by
        simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
        field_simp
        ring
      rw [hh]
      simp only [spokes_cons,sampler,if_neg (spokes_ne bs a),sourceCopies,bNeighbor,min_self]
      exact hL

#print axioms actual_bad_star_probability
end
end AC2
