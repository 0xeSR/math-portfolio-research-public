import scripts.DefectActualMesoscopicFirstTester
/-! Exact physical acceptance correction: for each graph and every
initial oriented edge, the rejected head/tail proportion is O_d(1/N). -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualMesoscopicCompression
open Vu.DefectActualMesoscopicRemovableTest Vu.DefectMesoscopicQuadraticCenter
open Vu.DefectActualEdgeWard Vu.DefectOrientedCovariance
namespace Vu.DefectActualMesoscopicRejection
variable {N d:ℕ}
def legit(G:Graph N d)(u v:OrientedEdge G):Prop:=LocalLaw.SimpleSwitchingAdmissible G.val u.1 u.2.val v.1 v.2.val
def block(G:Graph N d)(a b:Fin N):Finset (Fin N):=insert a (insert b (G.val.neighborFinset b))
theorem block_card(G:Graph N d)(a b:Fin N):(block G a b).card≤d+2:=by
 have h₁:=Finset.card_insert_le a (insert b (G.val.neighborFinset b));have h₂:=Finset.card_insert_le b (G.val.neighborFinset b)
 rw [SimpleGraph.card_neighborFinset_eq_degree,G.property.degree_eq] at h₂
 unfold block;omega
theorem valid(G:Graph N d)(u v:OrientedEdge G)(hc:v.1∉block G u.1 u.2.val)(he:v.2.val∉block G u.2.val u.1):
 legit G u v:=by
 simp only [block,Finset.mem_insert,SimpleGraph.mem_neighborFinset,not_or] at hc he
 exact ⟨G.val.ne_of_adj u.2.property,Ne.symm hc.1,Ne.symm he.2.1,Ne.symm hc.2.1,Ne.symm he.1,G.val.ne_of_adj v.2.property,u.2.property,v.2.property,he.2.2,hc.2.2⟩
theorem site_set(G:Graph N d)(hd:0<d)(S:Finset (Fin N))(i:Bool):
 (𝔼 p:OrientedEdge G,if endpoint i p.1 p.2.val∈S then (1:ℝ) else 0)=(S.card:ℝ)/N:=by
 have h:=one_endpoint_real G hd (fun a=>if a∈S then (1:ℝ) else 0) i
 simpa using h
theorem one(G:Graph N d)(hd:0<d)(u:OrientedEdge G):
 (𝔼 v:OrientedEdge G,if legit G u v then (0:ℝ) else 1)≤(2*(d:ℝ)+4)/N:=by
 let c:=block G u.1 u.2.val;let e:=block G u.2.val u.1
 have h(v:OrientedEdge G):(if legit G u v then (0:ℝ) else 1)≤(if v.1∈c then 1 else 0)+(if v.2.val∈e then 1 else 0):=by
   by_cases hc:v.1∈c <;> by_cases he:v.2.val∈e <;> simp only [hc,he,if_true,if_false]
   all_goals split_ifs <;> norm_num
   all_goals exfalso;exact (show ¬legit G u v by assumption) (valid G u v hc he)
 have hc:((c.card:ℕ):ℝ)≤d+2:=by exact_mod_cast block_card G u.1 u.2.val
 have he:((e.card:ℕ):ℝ)≤d+2:=by exact_mod_cast block_card G u.2.val u.1
 apply (Finset.expect_le_expect (s:=Finset.univ) (fun v _=>h v)).trans;rw [Finset.expect_add_distrib]
 rw [show (𝔼 v:OrientedEdge G,if v.1∈c then (1:ℝ) else 0)=(c.card:ℝ)/N from site_set G hd c false,
   show (𝔼 v:OrientedEdge G,if v.2.val∈e then (1:ℝ) else 0)=(e.card:ℝ)/N from site_set G hd e true,←add_div]
 exact div_le_div_of_nonneg_right (by linarith only [hc,he]) (Nat.cast_nonneg _)
def prop(G:Graph N d)(s:Pair G):Proposal N d:=(proposalEquiv N d).symm ⟨G,s⟩
def Dtrue(G:Graph N d)(η:ℝ)(s:Pair G):ℂ:=graphRatio (switchEquiv N d (fun _=>True)) graphOf η (prop G s)
theorem actual(G:Graph N d)(η:ℝ)(hN:0<N)(hd:0<d)(hη:0<η):
 ‖(𝔼 s:Pair G,g (Dtrue G η s))-(𝔼 s:Pair G,g (detₛ (X G η s) (Y G η s) (Z G η s)))‖≤2*((2*(d:ℝ)+4)/N):=by
 letI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
 have hpoint(s:Pair G):‖g (Dtrue G η s)-g (detₛ (X G η s) (Y G η s) (Z G η s))‖≤2*(if legit G s.1 s.2 then (0:ℝ) else 1):=by
   by_cases hs:legit G s.1 s.2
   · have h:=ratio (prop G s) (fun _=>True) η hη hs (by trivial)
     have hre:Dtrue G η s=detₛ (X G η s) (Y G η s) (Z G η s):=by simpa only [Dtrue,prop,Equiv.apply_symm_apply] using h
     simp [hs,hre]
   · simp only [hs,if_false,mul_one];apply (norm_sub_le _ _).trans;linarith only [bounded (Dtrue G η s),bounded (detₛ (X G η s) (Y G η s) (Z G η s))]
 rw [←Finset.expect_sub_distrib];apply (RCLike.norm_expect_le (K:=ℝ)).trans;apply (Finset.expect_le_expect (s:=Finset.univ) (fun s _=>hpoint s)).trans
 rw [←Finset.mul_expect];apply mul_le_mul_of_nonneg_left _ (by norm_num)
 rw [show (𝔼 s:Pair G,if legit G s.1 s.2 then (0:ℝ) else 1)=𝔼 u:OrientedEdge G,𝔼 v:OrientedEdge G,if legit G u v then (0:ℝ) else 1 by simpa only [Finset.univ_product_univ] using Finset.expect_product (Finset.univ:Finset (OrientedEdge G)) Finset.univ (fun s=>if legit G s.1 s.2 then (0:ℝ) else 1)]
 exact (Finset.expect_le_expect (s:=Finset.univ) (fun u _=>one G hd u)).trans_eq (Fintype.expect_const _)
#print axioms one
#print axioms actual
end Vu.DefectActualMesoscopicRejection
