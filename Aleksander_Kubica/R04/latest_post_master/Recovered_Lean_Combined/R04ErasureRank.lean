import R04Syndrome
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R04ErasureRank
open SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04ClassicalSecret R04Multiblock R04Syndrome
noncomputable def erasedLogicalRank {n:Nat}(G:Label n→Prop)(E:Mask n):Nat:=
 rank (annihilator G E)-rank (On G E)
theorem on_in_annihilator {n:Nat}(G:Label n→Prop)(E:Mask n)(hIso:Isotropic G)(u:Label n)(hu:On G E u):
 annihilator G E u:=⟨hu.2,fun g hg=>hIso g u hg hu.1⟩
theorem erased_rank_card {n:Nat}(G:Label n→Prop)(E:Mask n)(hG:Subspace G)(hIso:Isotropic G):
 card (Representatives (On G E) (annihilator G E))=2^erasedLogicalRank G E:=by
 have hM:=rank_mono _ _ (on_subspace G E hG) (annihilator_subspace G E) (on_in_annihilator G E hIso)
 have h:=representative_partition (On G E) (annihilator G E) (on_subspace G E hG) (annihilator_subspace G E) (on_in_annihilator G E hIso)
 rw[card_eq_pow_rank _ (on_subspace G E hG),card_eq_pow_rank _ (annihilator_subspace G E)] at h
 have hr:rank (annihilator G E)=erasedLogicalRank G E+rank (On G E):=by unfold erasedLogicalRank;omega
 rw[hr,Nat.pow_add] at h
 exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) h
theorem erasedLogicalRank_formula {n:Nat}(G:Label n→Prop)(E:Mask n)(hG:Subspace G)(hIso:Isotropic G):
 (erasedLogicalRank G E:Int)=(n:Int)-(rank G:Int)+entropyRank G E-entropyRank G (compMask E):=by
 have hM:=rank_mono _ _ (on_subspace G E hG) (annihilator_subspace G E) (on_in_annihilator G E hIso)
 have hI:=image_rank G E hG
 have hA:=annihilator_rank_from_image G E hG
 have hm:=mask_count_comp E
 unfold erasedLogicalRank entropyRank
 rw[Int.ofNat_sub hM]
 omega
theorem erasedLogicalRank_upper {n:Nat}(G:Label n→Prop)(E:Mask n)(hG:Subspace G)(hIso:Isotropic G):
 erasedLogicalRank G E≤2*(n-rank G):=by
 have hGO:∀x,G x→orth G x:=fun x hx=>⟨full_support x,fun y hy=>hIso y x hy hx⟩
 have hI:=image_rank G (compMask E) hG
 have hO:=image_rank (orth G) (compMask E) (orth_subspace G)
 rw[comp_comp] at hI hO
 have he:rank (On (orth G) E)=rank (annihilator G E):=by
   unfold rank
   rw[card_eq _ _ (orth_on_eq_annihilator G E)]
 rw[he] at hO
 have hOrth:=orth_rank G hG
 have hMono:=image_rank_mono G (orth G) (compMask E) hG (orth_subspace G) hGO
 have hSize:=rank_mono G (orth G) hG (orth_subspace G) hGO
 unfold erasedLogicalRank
 omega
theorem logical_fiber_count {n:Nat}(G:Label n→Prop)(E:Mask n)(hG:Subspace G)(hIso:Isotropic G)
 (x:Label n)(hx:annihilator G E x):
 card (fun y=>annihilator G E y∧representative (On G E) y=representative (On G E) x)=2^rank (On G E):=by
 have hS:=on_subspace G E hG
 have hK:=annihilator_subspace G E
 have hSK:=on_in_annihilator G E hIso
 have he:∀y,(annihilator G E y∧representative (On G E) y=representative (On G E) x)↔Coset (On G E) x y:=by
   intro y
   constructor
   · rintro ⟨hy,hr⟩
     have hh:On G E (add y x):=(representative_eq_iff _ hS _ _).mp hr
     exact ⟨add y x,hh,(add_cancel y x).symm⟩
   · rintro ⟨k,hk,rfl⟩
     refine ⟨hK.2 _ _ (hSK _ hk) hx,(representative_eq_iff _ hS _ _).mpr ?_⟩
     unfold cosetEq
     rw[add_cancel]
     exact hk
 rw[card_eq _ _ he,coset_cardinality,card_eq_pow_rank _ hS]
theorem every_class_equal_card {n:Nat}(G:Label n→Prop)(E:Mask n)(hG:Subspace G)(hIso:Isotropic G):
 (∀x,Representatives (On G E) (annihilator G E) x →
 card (fun y=>annihilator G E y∧representative (On G E) y=x)=2^rank (On G E))∧
 card (Representatives (On G E) (annihilator G E))=2^erasedLogicalRank G E:=by
 refine ⟨?_,erased_rank_card G E hG hIso⟩
 intro x hx
 have h:=logical_fiber_count G E hG hIso x hx.1
 rwa[hx.2] at h
#print axioms on_in_annihilator
#print axioms erased_rank_card
#print axioms erasedLogicalRank_formula
#print axioms erasedLogicalRank_upper
#print axioms logical_fiber_count
#print axioms every_class_equal_card
end R04ErasureRank
