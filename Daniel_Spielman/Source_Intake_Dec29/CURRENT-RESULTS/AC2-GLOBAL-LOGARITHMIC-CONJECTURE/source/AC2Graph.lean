import Mathlib
open Finset
namespace AC2Graph
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1000000

def R (r : ℕ) : ℕ := (r+1)^4
def N (r : ℕ) : ℕ := 3*(r+1)
abbrev Gadget (r : ℕ) := Fin (R r)
abbrev NC (r : ℕ) := Fin (N r)
abbrev V (r : ℕ) := Gadget r × (Unit ⊕ NC r)

def center {r:ℕ} (g:Gadget r):V r := (g,.inl ())
def leaf {r:ℕ} (g:Gadget r)(j:NC r):V r := (g,.inr j)
def A {r:ℕ}(g:Gadget r):V r := leaf g ⟨0,by unfold N; omega⟩
def B {r:ℕ}(g:Gadget r)(j:Fin r):V r := leaf g ⟨j.val+1,by unfold N; omega⟩
def booster {r:ℕ}(g:Gadget r):V r := leaf g ⟨r+1,by unfold N; omega⟩
def eps (r:ℕ):ℝ := 1/((r:ℝ)+1)^3

def isCenter {r:ℕ}(v:V r):Prop := ∃g:Gadget r,v=center g
def nc {r:ℕ}(v:V r):Prop := ∃g j,v=leaf g j

lemma center_not_nc {r:ℕ}(g:Gadget r):¬nc (center g):=by
  rintro ⟨h,j,hh⟩
  cases hh
lemma leaf_not_center {r:ℕ}(g:Gadget r)(j:NC r):¬isCenter (leaf g j):=by
  rintro ⟨h,hh⟩
  cases hh

def spokeWeight (r:ℕ)(j:NC r):ℝ :=
  if j.val=0 then 2 else if j.val≤r then 1 else 0

def adjWeight (r:ℕ)(u v:V r):ℝ :=
  match u.2,v.2 with
  | .inl _,.inl _=>0
  | .inl _,.inr j=>if u.1=v.1 then spokeWeight r j else 0
  | .inr i,.inl _=>if u.1=v.1 then spokeWeight r i else 0
  | .inr i,.inr j=>if u.1=v.1 then
      if i=j then 0 else eps r
    else if i.val=r+1 ∧ j.val=r+1 ∧ (u.1.val+1=v.1.val ∨ v.1.val+1=u.1.val) then 1 else 0

lemma eps_pos (r:ℕ):0<eps r:=by unfold eps; positivity
lemma weight_nonnegative (r:ℕ)(u v:V r):0≤adjWeight r u v:=by
  rcases u with ⟨g,u⟩; rcases v with ⟨h,v⟩
  cases u <;> cases v <;> simp only [adjWeight,spokeWeight] <;> try split_ifs <;> try norm_num
  all_goals first | exact (eps_pos r).le | exact le_rfl
lemma weight_symm (r:ℕ)(u v:V r):adjWeight r u v=adjWeight r v u:=by
  rcases u with ⟨g,u⟩; rcases v with ⟨h,v⟩
  cases u <;> cases v <;> simp [adjWeight,eq_comm,and_comm,or_comm,and_left_comm]
lemma weight_diag (r:ℕ)(u:V r):adjWeight r u u=0:=by
  rcases u with ⟨g,u⟩
  cases u <;> simp [adjWeight]

lemma spokeWeight_pos (r:ℕ)(j:NC r):0<spokeWeight r j↔j.val≤r:=by
  unfold spokeWeight;split_ifs <;> norm_num <;> omega
lemma clique_weight {r:ℕ}(g:Gadget r)(i j:NC r)(h:i≠j):
    adjWeight r (leaf g i) (leaf g j)=eps r:=by simp [adjWeight,leaf,h]

def leafEmb {r:ℕ}(g:Gadget r):NC r↪V r :=
  ⟨leaf g,by intro a b h;simpa [leaf] using h⟩
def spokeEmb {r:ℕ}(g:Gadget r):Fin (r+1)↪V r :=
  ⟨fun j=>leaf g ⟨j.val,by unfold N; omega⟩,
    by intro a b h; apply Fin.ext; have hh:=congrArg Prod.snd h; simp [leaf] at hh; simpa using hh⟩
def spokes {r:ℕ}(g:Gadget r):Finset (V r):=univ.map (spokeEmb g)
lemma spokes_card {r:ℕ}(g:Gadget r):(spokes g).card=r+1:=by simp [spokes]
lemma spokes_nc {r:ℕ}(g:Gadget r)(u:V r)(hu:u∈spokes g):nc u:=by
  obtain ⟨j,_,rfl⟩:=mem_map.mp hu
  exact ⟨g,_,rfl⟩
lemma center_adj_iff {r:ℕ}(g:Gadget r)(u:V r):
    0<adjWeight r (center g) u↔u∈spokes g:=by
  rcases u with ⟨h,u⟩
  cases u with
  |inl a=>
    constructor
    · simp [adjWeight,center]
    · intro hu
      obtain ⟨j,_,hj⟩:=mem_map.mp hu
      cases hj
  |inr j=>
    constructor
    · intro hw
      have hg:g=h:=by
        by_contra hh
        simp [adjWeight,center,hh] at hw
      subst h
      have hval:j.val≤r:=(spokeWeight_pos r j).mp (by simpa [adjWeight,center] using hw)
      exact mem_map.mpr ⟨⟨j.val,by omega⟩,mem_univ _,by rfl⟩
    · intro hu
      obtain ⟨k,_,hk⟩:=mem_map.mp hu
      have h1:g=h:=by exact congrArg Prod.fst hk
      subst h
      have h2:k.val=j.val:=by
        have h:=congrArg Prod.snd hk
        simp [spokeEmb,leaf] at h
        exact congrArg Fin.val h
      simp [adjWeight,center,spokeWeight_pos,←h2]
      omega

def cliqueNbrs {r:ℕ}(g:Gadget r)(i:NC r):Finset (V r) :=
  (univ.erase i).map (leafEmb g)
lemma cliqueNbrs_card {r:ℕ}(g:Gadget r)(i:NC r):(cliqueNbrs g i).card=N r-1:=by
  simp [cliqueNbrs]
lemma cliqueNbrs_nc {r:ℕ}(g:Gadget r)(i:NC r)(u:V r)(h:u∈cliqueNbrs g i):nc u:=by
  obtain ⟨j,_,rfl⟩:=mem_map.mp h
  exact ⟨g,j,rfl⟩
lemma cliqueNbrs_pos {r:ℕ}(g:Gadget r)(i:NC r)(u:V r)(h:u∈cliqueNbrs g i):
    0<adjWeight r (leaf g i) u:=by
  obtain ⟨j,hj,rfl⟩:=mem_map.mp h
  change 0<adjWeight r (leaf g i) (leaf g j)
  rw [clique_weight g i j (Ne.symm (ne_of_mem_erase hj))]
  exact eps_pos r

/-- The active state has uneliminated original stars and persistent original tiny clique edges.
    c=1 is simple unweighted degree; c=2 counts the initially split copies. -/
def firstPhase {r:ℕ}(c:ℕ)(S:Finset (V r))(m:V r→V r→ℕ):Prop :=
  (∀u,nc u→u∈S) ∧
  (∀g:Gadget r,center g∈S→∀u∈S,m (center g) u=if u∈spokes g then c else 0) ∧
  (∀g:Gadget r,∀i:NC r,∀u∈cliqueNbrs g i,c ≤ m (leaf g i) u)
def degree {r:ℕ}(S:Finset (V r))(m:V r→V r→ℕ)(u:V r):ℕ :=
  ∑ v∈S,m u v

theorem center_degree {r c:ℕ}(S:Finset (V r))(m:V r→V r→ℕ)
    (h:firstPhase c S m)(g:Gadget r)(hg:center g∈S):
    degree S m (center g)=c*(r+1):=by
  unfold degree
  have hsub:spokes g⊆S:=fun u hu=>h.1 u (spokes_nc g u hu)
  rw [←Finset.sum_subset hsub (f:=fun v=>m (center g) v)]
  · have he:(∑v∈spokes g,m (center g) v)=∑v∈spokes g,c:=by
      apply sum_congr rfl;intro v hv
      simp [h.2.1 g hg v (hsub hv),hv]
    rw [he]; simp [spokes_card,mul_comm]
  · intro v hv hnot
    simp [h.2.1 g hg v hv,hnot]

theorem noncenter_degree {r c:ℕ}(S:Finset (V r))(m:V r→V r→ℕ)
    (h:firstPhase c S m)(g:Gadget r)(i:NC r):
    c*(N r-1)≤degree S m (leaf g i):=by
  have hsub:cliqueNbrs g i⊆S:=fun u hu=>h.1 u (cliqueNbrs_nc g i u hu)
  calc
    _=∑ v∈cliqueNbrs g i,c:=by simp [cliqueNbrs_card,mul_comm]
    _≤∑ v∈cliqueNbrs g i,m (leaf g i) v:=sum_le_sum (fun u hu=>h.2.2 g i u hu)
    _≤degree S m (leaf g i):=sum_le_sum_of_subset hsub

/-- Every factor-two minimum-degree-legal pivot is a center while any active center remains. -/
theorem forced_center {r c:ℕ}(hr:1≤r)(hc:0<c)(S:Finset (V r))(m:V r→V r→ℕ)
    (h:firstPhase c S m)(g:Gadget r)(hg:center g∈S)(u:V r)(hu:u∈S)
    (hlegal:∀v∈S,degree S m u≤2*degree S m v):isCenter u:=by
  rcases u with ⟨j,u⟩
  cases u with
  |inl a=>exact ⟨j,by cases a;rfl⟩
  |inr a=>
    have hmin:=hlegal _ hg
    rw [center_degree S m h g hg] at hmin
    have hn:=noncenter_degree S m h j a
    have hgap:2*(r+1)<N r-1:=by unfold N; omega
    have hlt:=Nat.mul_lt_mul_of_pos_left hgap hc
    change degree S m (leaf j a)≤2*(c*(r+1)) at hmin
    have hh:=hn.trans hmin
    rw [show 2*(c*(r+1))=c*(2*(r+1)) by ring] at hh
    exact (not_le_of_gt hlt hh).elim

def initialMultiplicity (r c:ℕ)(u v:V r):ℕ:=if 0<adjWeight r u v then c else 0

theorem initial_firstPhase (r c:ℕ):firstPhase c univ (initialMultiplicity r c):=by
  refine ⟨fun _ _=>mem_univ _,?_,?_⟩
  · intro g hg u hu
    simp only [initialMultiplicity,center_adj_iff]
  · intro g i u hu
    simp [initialMultiplicity,cliqueNbrs_pos g i u hu]

/-- Center removal, arbitrary nonnegative fill among noncenters, and c-copy
    cap (c=2 for the split-two rule). No other original edge is deleted. -/
def nextMultiplicity {r:ℕ}(c:ℕ)(g:Gadget r)(m fill:V r→V r→ℕ)(u v:V r):ℕ :=
  if u=center g∨v=center g then 0 else min c (m u v+fill u v)

theorem firstPhase_preserved {r c:ℕ}(S:Finset (V r))(m fill:V r→V r→ℕ)
    (h:firstPhase c S m)(g:Gadget r)
    (hf:∀v u,isCenter v→fill v u=0) :
    firstPhase c (S.erase (center g)) (nextMultiplicity c g m fill):=by
  refine ⟨?_,?_,?_⟩
  · intro u hu
    have hne:u≠center g:=by intro he;subst u;exact center_not_nc g hu
    exact mem_erase.mpr ⟨hne,h.1 u hu⟩
  · intro j hj u hu
    have hjne:=ne_of_mem_erase hj
    have hune:=ne_of_mem_erase hu
    have hjS:=mem_of_mem_erase hj
    have huS:=mem_of_mem_erase hu
    rw [nextMultiplicity,if_neg (not_or.mpr ⟨hjne,hune⟩),hf _ _ ⟨j,rfl⟩,add_zero,
      h.2.1 j hjS u huS]
    split_ifs <;> simp
  · intro j k u hu
    have hne₁:leaf j k≠center g:=by intro he;cases he
    have hne₂:u≠center g:=by
      intro he;subst u;exact center_not_nc g (cliqueNbrs_nc j k _ hu)
    rw [nextMultiplicity,if_neg (not_or.mpr ⟨hne₁,hne₂⟩)]
    exact le_min le_rfl (le_trans (h.2.2 j k u hu) (Nat.le_add_right _ _))

#print axioms initial_firstPhase
#print axioms firstPhase_preserved

/-- Exact edge-label counts for the original simple graph. The ordered-pair
    clique labels include only i<j; bridge labels index successive gadgets. -/
abbrev StarLabels (r:ℕ):=Gadget r×(Unit⊕Fin r)
abbrev CliqueLabels (r:ℕ):=Gadget r×{q:NC r×NC r // q.1<q.2}
abbrev BridgeLabels (r:ℕ):=Fin (R r-1)
abbrev EdgeLabels (r:ℕ):=StarLabels r⊕(CliqueLabels r⊕BridgeLabels r)

def edgeCount (r:ℕ):ℕ:=Fintype.card (EdgeLabels r)
theorem edge_count_bound (r:ℕ)(hr:1≤r):edgeCount r≤640*r^6:=by
  have hc:Fintype.card {q:NC r×NC r // q.1<q.2}≤N r*N r:=by
    have h:=Fintype.card_le_of_injective (fun q:{q:NC r×NC r // q.1<q.2}=>q.val) Subtype.val_injective
    simpa using h
  unfold edgeCount
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
  have hR:R r≤16*r^4:=by unfold R; nlinarith [pow_le_pow_left' (show r+1≤2*r by omega) 4]
  have hN:N r≤6*r:=by unfold N; omega
  have h0:R r*(1+r)+R r*Fintype.card {q:NC r×NC r // q.1<q.2}+(R r-1)
    ≤16*r^4*(1+r)+16*r^4*(6*r*(6*r))+16*r^4:=by
      gcongr
      · exact hc.trans (Nat.mul_le_mul hN hN)
      · omega
  rw [←add_assoc]
  apply h0.trans
  have hrr:r≤r^2:=by nlinarith
  have h4:r^4≤r^6:=by calc
    _=r^4*1:=by simp
    _≤r^4*r^2:=Nat.mul_le_mul_left _ (by nlinarith)
    _=_:=by ring
  have h5:r^5≤r^6:=by calc
    _=r^5*1:=by simp
    _≤r^5*r:=Nat.mul_le_mul_left _ hr
    _=_:=by ring
  nlinarith

/-- Bad-gadget test vector: harmonic at its center and zero elsewhere. -/
def test {r:ℕ}(g:Gadget r)(u:V r):ℝ :=
  if u=A g then 1 else if u=center g then 2/((r:ℝ)+2) else 0
lemma test_A {r:ℕ}(g:Gadget r):test g (A g)=1:=by simp [test]
lemma test_center {r:ℕ}(g:Gadget r):test g (center g)=2/((r:ℝ)+2):=by simp [test,A,leaf,center]
lemma test_B {r:ℕ}(g:Gadget r)(j:Fin r):test g (B g j)=0:=by
  have h:B g j≠A g:=by intro hh;have h:=congrArg Prod.snd hh;simp [B,A,leaf] at h
  have hn:B g j≠center g:=by intro he;cases he
  simp [test,h,hn]
lemma test_booster {r:ℕ}(g h:Gadget r):test g (booster h)=0:=by
  have he:booster h≠A g:=by intro hh;have h:=congrArg Prod.snd hh;simp [booster,A,leaf] at h
  have hn:booster h≠center g:=by intro he;cases he
  simp [test,he,hn]
lemma test_leaf {r:ℕ}(g h:Gadget r)(i:NC r):
    test g (leaf h i)=if h=g∧i.val=0 then 1 else 0:=by
  have he:leaf h i=A g↔h=g∧i.val=0:=by
    constructor
    · intro hh
      have h1:=congrArg Prod.fst hh
      have h2:=congrArg Prod.snd hh
      simp [leaf,A] at h2 h1
      exact ⟨h1,congrArg Fin.val h2⟩
    · rintro ⟨rfl,hi⟩
      have hi':i=⟨0,by unfold N; omega⟩:=Fin.ext hi
      simp [A,hi']
  have hn:leaf h i≠center g:=by intro he;cases he
  simp [test,he,hn]

def starEnergy {r:ℕ}(x:V r→ℝ)(g:Gadget r):ℝ :=
  2*(x (center g)-x (A g))^2+∑ j:Fin r,(x (center g)-x (B g j))^2
def tinyEnergy {r:ℕ}(x:V r→ℝ):ℝ :=
  ∑ g:Gadget r,∑ i:NC r,∑ j:NC r,if i<j then eps r*(x (leaf g i)-x (leaf g j))^2 else 0
def bridgeStart {r:ℕ}(i:BridgeLabels r):Gadget r:=⟨i.val,by have h:=i.isLt;omega⟩
def bridgeEnd {r:ℕ}(i:BridgeLabels r):Gadget r:=⟨i.val+1,by have h:=i.isLt;omega⟩
def bridgeEnergy {r:ℕ}(x:V r→ℝ):ℝ :=
  ∑ i:BridgeLabels r,(x (booster (bridgeStart i))-x (booster (bridgeEnd i)))^2
/-- The sum over every actual graph edge, each unoriented edge once. -/
def originalEnergy {r:ℕ}(x:V r→ℝ):ℝ :=
  (∑ g:Gadget r,starEnergy x g)+tinyEnergy x+bridgeEnergy x

lemma starEnergy_nonneg {r:ℕ}(x:V r→ℝ)(g:Gadget r):0≤starEnergy x g:=by unfold starEnergy;positivity
lemma tinyEnergy_nonneg {r:ℕ}(x:V r→ℝ):0≤tinyEnergy x:=by
  unfold tinyEnergy;apply sum_nonneg;intro g _;apply sum_nonneg;intro i _;apply sum_nonneg;intro j _
  split_ifs
  · exact mul_nonneg (eps_pos r).le (sq_nonneg _)
  · exact le_rfl
lemma bridgeEnergy_nonneg {r:ℕ}(x:V r→ℝ):0≤bridgeEnergy x:=by unfold bridgeEnergy;positivity

theorem bad_star_exact {r:ℕ}(g:Gadget r):starEnergy (test g) g=2*(r:ℝ)/((r:ℝ)+2):=by
  simp [starEnergy,test_A,test_B,test_center]
  have hd:((r:ℝ)+2)≠0:=by positivity
  field_simp
  ring

theorem original_test_energy_ge_one {r:ℕ}(hr:2≤r)(g:Gadget r):1≤originalEnergy (test g):=by
  have hsum := single_le_sum (f:=fun h:Gadget r=>starEnergy (test g) h)
    (fun h _=>starEnergy_nonneg _ h) (mem_univ g)
  have h1:1≤starEnergy (test g) g:=by
    rw [bad_star_exact]
    have hd:0<(r:ℝ)+2:=by positivity
    apply (le_div_iff₀ hd).mpr
    have hrR:(2:ℝ)≤r:=by exact_mod_cast hr
    linarith
  unfold originalEnergy
  linarith [hsum,h1,tinyEnergy_nonneg (test g),bridgeEnergy_nonneg (test g)]

def pivotEnergy {r:ℕ}(x:V r→ℝ)(g:Gadget r):ℝ :=
  (((r:ℝ)+2)*x (center g)-(2*x (A g)+∑j:Fin r,x (B g j)))^2/((r:ℝ)+2)
theorem bad_pivot_zero {r:ℕ}(g:Gadget r):pivotEnergy (test g) g=0:=by
  simp only [pivotEnergy,test_A,test_B,test_center,Finset.sum_const_zero,add_zero,mul_one]
  have hd:((r:ℝ)+2)≠0:=by positivity
  field_simp
  ring

theorem test_bridge_zero {r:ℕ}(g:Gadget r):bridgeEnergy (test g)=0:=by simp [bridgeEnergy,test_booster]
theorem test_tiny_upper {r:ℕ}(g:Gadget r):tinyEnergy (test g)≤(N r:ℝ)*eps r:=by
  have hp (h:Gadget r)(i j:NC r):
      (if i<j then eps r*(test g (leaf h i)-test g (leaf h j))^2 else 0)≤
      if h=g∧i.val=0 then eps r else 0:=by
    rw [test_leaf,test_leaf]
    by_cases hh:h=g <;> by_cases hi:i.val=0 <;> by_cases hj:j.val=0 <;> by_cases hij:i<j <;>
      simp [hh,hi,hj,hij,(eps_pos r).le]
    · exact False.elim (by change i.val<j.val at hij; omega)
  unfold tinyEnergy
  calc
    _≤∑ h:Gadget r,∑ i:NC r,∑ j:NC r,if h=g∧i.val=0 then eps r else 0:=
      sum_le_sum (fun h _=>sum_le_sum (fun i _=>sum_le_sum (fun j _=>hp h i j)))
    _= _:=by
      let z:NC r:=⟨0,by unfold N;omega⟩
      have h0 (i:NC r):i.val=0↔i=z:=by
        constructor
        · intro hi;apply Fin.ext;exact hi
        · rintro rfl;rfl
      simp_rw [h0]
      simp_rw [ite_and]
      simp [Finset.sum_ite_eq',nsmul_eq_mul,mul_comm]

theorem residual_small {r:ℕ}(hr:1≤r)(g:Gadget r):
    2/((r:ℝ)+2)+tinyEnergy (test g)+bridgeEnergy (test g)≤3/(r:ℝ):=by
  rw [test_bridge_zero,add_zero]
  have ht:=test_tiny_upper g
  have hrr:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hε:(N r:ℝ)*eps r≤1/(r:ℝ):=by
    unfold eps N
    push_cast
    apply (le_div_iff₀ hrr).mpr
    have hd3:0<((r:ℝ)+1)^3:=by positivity
    field_simp
    nlinarith [sq_nonneg ((r:ℝ)-1),pow_nonneg hrr.le 3]
  have hd:0<(r:ℝ)+2:=by positivity
  have h2:2/((r:ℝ)+2)≤2/(r:ℝ):=by
    apply (div_le_div_iff₀ hd hrr).mpr
    linarith
  linarith [ht,hε,h2,show 2/(r:ℝ)+1/(r:ℝ)=3/(r:ℝ) by ring]

/-- For the anchor e_center, the pivot is exact and all residual edge forms vanish. -/
def anchor {r:ℕ}(g:Gadget r)(u:V r):ℝ:=if u=center g then 1 else 0
lemma anchor_leaf {r:ℕ}(g h:Gadget r)(i:NC r):anchor g (leaf h i)=0:=by simp [anchor,leaf,center]
lemma anchor_center {r:ℕ}(g h:Gadget r):anchor g (center h)=if h=g then 1 else 0:=by simp [anchor,center]
theorem anchor_pivot_eq {r:ℕ}(g:Gadget r):pivotEnergy (anchor g) g=(r:ℝ)+2:=by
  simp [pivotEnergy,anchor_center,anchor_leaf,A,B]
  have hd:((r:ℝ)+2)≠0:=by positivity
  field_simp
theorem anchor_original_eq {r:ℕ}(g:Gadget r):originalEnergy (anchor g)=(r:ℝ)+2:=by
  have hstar (h:Gadget r):starEnergy (anchor g) h=if h=g then (r:ℝ)+2 else 0:=by
    by_cases hh:h=g <;> simp [starEnergy,anchor_center,anchor_leaf,A,B,hh,nsmul_eq_mul] <;> ring
  have ht:tinyEnergy (anchor g)=0:=by simp [tinyEnergy,anchor_leaf]
  have hb:bridgeEnergy (anchor g)=0:=by simp [bridgeEnergy,booster,anchor_leaf]
  simp [originalEnergy,hstar,ht,hb]

#print axioms forced_center
#print axioms edge_count_bound
#print axioms original_test_energy_ge_one
#print axioms bad_pivot_zero
#print axioms residual_small
#print axioms anchor_pivot_eq
#print axioms anchor_original_eq
end
end AC2Graph
