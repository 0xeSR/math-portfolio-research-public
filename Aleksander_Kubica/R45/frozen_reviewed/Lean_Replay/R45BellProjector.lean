import R45Bell
namespace R45BellProjector
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04PauliOperator R45NormalForm R45Bell
def pairMask (i j:Fin n):Mask n:=fun k=>decide (k=i∨k=j)
def singletonMask (i:Fin n):Mask n:=fun k=>decide (k=i)
theorem pair_mask_count (i j:Fin n)(h:i≠j):maskCount (pairMask i j)=2:=by
 unfold maskCount
 have hP:((List.finRange n).filter (pairMask i j)).Perm [i,j]:=by
   apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (List.nodup_finRange n)) (by simp[h])).mpr
   intro k
   simp[pairMask,List.mem_filter]
 exact hP.length_eq
theorem singleton_mask_count (i:Fin n):maskCount (singletonMask i)=1:=by
 unfold maskCount
 have hP:((List.finRange n).filter (singletonMask i)).Perm [i]:=by
   apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (List.nodup_finRange n)) (by simp)).mpr
   intro k
   simp[singletonMask,List.mem_filter]
 exact hP.length_eq
theorem pair_support_iff (u:Label n)(i j:Fin n):Supported (pairMask i j) u↔onlyPair u i j:=by
 constructor
 · intro h k hki hkj hs
   have hh:(pairMask i j) k=false:=by simp[pairMask,hki,hkj]
   have hv:=h k hh
   exact hs (Prod.ext hv.1 hv.2)
 · intro h k hk
   have he:¬(k=i∨k=j):=by simpa[pairMask] using hk
   have hv:=no_support_axis u k (h k (fun h=>he (Or.inl h)) (fun h=>he (Or.inr h)))
   exact ⟨congrArg Prod.fst hv,congrArg Prod.snd hv⟩
theorem singleton_support_iff (u:Label n)(i:Fin n):Supported (singletonMask i) u↔onlySingle u i:=by
 constructor
 · intro h k hki hs
   have hh:(singletonMask i) k=false:=by simp[singletonMask,hki]
   have hv:=h k hh
   exact hs (Prod.ext hv.1 hv.2)
 · intro h k hk
   have he:k≠i:=by simpa[singletonMask] using hk
   have hv:=no_support_axis u k (h k he)
   exact ⟨congrArg Prod.fst hv,congrArg Prod.snd hv⟩
theorem label_nonzero_of_support (u:Label n)(i:Fin n)(h:supportAt u i):u≠zero:=fun he=>h (he ▸ rfl)
theorem bell_list_nodup (u v:Label n)(i j:Fin n)(hu:pairAt u i j)(hv:pairAt v i j)(hd:ai u i≠ai v i):
 ([zero,u,v,add u v]:List (Label n)).Nodup:=by
 have h1:=label_nonzero_of_support u i hu.2.1
 have h2:=label_nonzero_of_support v i hv.2.1
 have h3:u≠v:=fun h=>hd (congrArg (fun w=>ai w i) h)
 have h4:add u v≠zero:=fun h=>h3 ((add_eq_zero u v).mp h)
 have h5:add u v≠u:=by
   intro h
   have hh:=congrArg (fun w=>add w u) h
   rw[add_comm u v,add_cancel,add_self] at hh
   exact h2 hh
 have h6:add u v≠v:=by
   intro h
   have hh:=congrArg (fun w=>add w v) h
   rw[add_cancel,add_self] at hh
   exact h1 hh
 simp[h3,Ne.symm h1,Ne.symm h2,Ne.symm h4,Ne.symm h5,Ne.symm h6]
theorem bell_elems_perm (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(u v:Label n)(i j:Fin n)
 (hu:L u)(hv:L v)(hpu:pairAt u i j)(hpv:pairAt v i j)(hd:ai u i≠ai v i):
 (elems (On L (pairMask i j))).Perm [zero,u,v,add u v]:=by
 apply (List.perm_ext_iff_of_nodup (elems_nodup _) (bell_list_nodup u v i j hpu hpv hd)).mpr
 intro w
 rw[mem_elems]
 change (L w∧Supported (pairMask i j) w)↔w∈[zero,u,v,add u v]
 rw[pair_support_iff,bell_local_four L hL hi u v i j hu hv hpu hpv hd w]
 simp
theorem bell_card (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(i j:Fin n)(hb:BellPair L i j):
 card (On L (pairMask i j))=4:=by
 obtain ⟨u,v,hu,hv,hpu,hpv,hd⟩:=hb
 exact (bell_elems_perm L hL hi u v i j hu hv hpu hpv hd).length_eq
theorem bell_ne (L:Label n→Prop)(i j:Fin n)(hb:BellPair L i j):i≠j:=by obtain ⟨u,v,hu,hv,hpu,hpv,hd⟩:=hb;exact hpu.1
theorem bell_single_only_zero (L:Label n→Prop)(hi:Isotropic L)(i j:Fin n)(hb:BellPair L i j)(w:Label n):
 L w∧Supported (singletonMask i) w→w=zero:=by
 rintro ⟨hw,hs⟩
 have hone:onlySingle w i:=(singleton_support_iff w i).mp hs
 have hnot:¬supportAt w i:=fun h=>bell_no_single L hi i j hb w hw ⟨h,hone⟩
 apply label_ext <;> intro k
 · by_cases h:k=i
   · subst k;exact congrArg Prod.fst (no_support_axis w i hnot)
   · exact congrArg Prod.fst (no_support_axis w k (hone k h))
 · by_cases h:k=i
   · subst k;exact congrArg Prod.snd (no_support_axis w i hnot)
   · exact congrArg Prod.snd (no_support_axis w k (hone k h))
theorem bell_single_elems (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(i j:Fin n)(hb:BellPair L i j):
 (elems (On L (singletonMask i))).Perm [zero]:=by
 apply (List.perm_ext_iff_of_nodup (elems_nodup _) (by simp)).mpr
 intro w
 rw[mem_elems,List.mem_singleton]
 constructor
 · exact bell_single_only_zero L hi i j hb w
 · intro h;subst w;exact ⟨hL.1,supported_zero _⟩
section Field
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
theorem bell_pair_projector (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(i j:Fin n)(hb:BellPair L i j)
 (φ:Label n→F)(hφ:PhaseLaw L φ)(h2:(2:F)≠0)(ψ:Vec n→F)(x:Vec n):
 densityAction L (pairMask i j) φ (densityAction L (pairMask i j) φ ψ) x=densityAction L (pairMask i j) φ ψ x:=by
 rw[density_square L _ hL φ hφ,bell_card L hL hi i j hb,pair_mask_count i j (bell_ne L i j hb)]
 have hn:=pow_two_nonzero h2 2
 rw[Semiring.pow_succ,Semiring.pow_one] at hn ⊢
 grind
theorem bell_trace_one (L:Label n→Prop)(hL:Subspace L)(i j:Fin n)(φ:Label n→F)(hφ:PhaseLaw L φ)(h2:(2:F)≠0):
 sumOn (listSupportedVec (pairMask i j)) (fun x=>densityMatrix L (pairMask i j) φ x x)=1:=density_trace_one L _ hL φ hφ h2
theorem bell_single_max_mixed (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(i j:Fin n)(hb:BellPair L i j)
 (φ:Label n→F)(hφ:PhaseLaw L φ)(a b:Vec n):
 densityMatrix L (singletonMask i) φ a b=(1/2)*matrixEntry zero a b:=by
 unfold densityMatrix
 rw[singleton_mask_count,Semiring.pow_one,sumOn_perm _ _ (bell_single_elems L hL hi i j hb)]
 rw[sumOn,sumOn,hφ.1];grind
theorem actual_bell_projector_marginals (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(i j:Fin n)(hb:BellPair L i j)
 (φ:Label n→F)(hφ:PhaseLaw L φ)(h2:(2:F)≠0)(star:F→F)(hstar:StarField star)(hunit:∀u,L u→star (φ u)*φ u=1):
 (∀ψ x,densityAction L (pairMask i j) φ (densityAction L (pairMask i j) φ ψ) x=densityAction L (pairMask i j) φ ψ x)∧
 sumOn (listSupportedVec (pairMask i j)) (fun x=>densityMatrix L (pairMask i j) φ x x)=1∧
 (∀a b,star (densityMatrix L (pairMask i j) φ a b)=densityMatrix L (pairMask i j) φ b a)∧
 (∀a b,densityMatrix L (singletonMask i) φ a b=(1/2)*matrixEntry zero a b)∧
 (∀a b,densityMatrix L (singletonMask j) φ a b=(1/2)*matrixEntry zero a b):=
 ⟨bell_pair_projector L hL hi i j hb φ hφ h2,bell_trace_one L hL i j φ hφ h2,
 density_hermitian L _ φ hφ star hstar hunit,
 bell_single_max_mixed L hL hi i j hb φ hφ,
 bell_single_max_mixed L hL hi j i (bell_swap L hi i j hb) φ hφ⟩
theorem bell_eigenvalues_zero_or_one (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(i j:Fin n)(hb:BellPair L i j)
 (φ:Label n→F)(hφ:PhaseLaw L φ)(h2:(2:F)≠0)(values:List F)(hEig:EigenList L (pairMask i j) φ values):
 ∀lam,lam∈values→lam=0∨lam=1:=by
 intro lam hlam
 obtain ⟨ψ,⟨x,hx,hnz⟩,he⟩:=hEig.2.2 lam hlam
 have hmatrix:=density_matrix_action L (pairMask i j) φ ψ x hx
 have hmatrix2:=density_matrix_action L (pairMask i j) φ (densityAction L (pairMask i j) φ ψ) x hx
 have hs:densityAction L (pairMask i j) φ (densityAction L (pairMask i j) φ ψ) x=lam*(lam*ψ x):=by
   rw[hmatrix2]
   have hh:sumOn (listSupportedVec (pairMask i j)) (fun y=>densityMatrix L (pairMask i j) φ x y*densityAction L (pairMask i j) φ ψ y)=
       sumOn (listSupportedVec (pairMask i j)) (fun y=>densityMatrix L (pairMask i j) φ x y*(lam*ψ y)):=by
      apply sumOn_congr;intro y hy;rw[he y ((listSupportedVec_mem _ _).mp hy)]
   rw[hh]
   have hm:(fun y=>densityMatrix L (pairMask i j) φ x y*(lam*ψ y))=(fun y=>lam*(densityMatrix L (pairMask i j) φ x y*ψ y)):=by funext y;grind
   rw[hm,sumOn_mul_left,←hmatrix,he x hx]
 have hproj:=bell_pair_projector L hL hi i j hb φ hφ h2 ψ x
 rw[hs,he x hx] at hproj
 by_cases h0:lam=0
 · exact Or.inl h0
 · right;grind
theorem bell_eigenlist_rank_one (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(i j:Fin n)(hb:BellPair L i j)
 (φ:Label n→F)(hφ:PhaseLaw L φ)(h2:(2:F)≠0)(hchar:∀k:Nat,(k:F)=1→k=1)(values:List F)(hEig:EigenList L (pairMask i j) φ values):
 values.length=4 ∧ (open Classical in (values.filter (fun x=>decide (x=1))).length=1):=by
 classical
 constructor
 · rw[hEig.1,listSupportedVec_length,pair_mask_count i j (bell_ne L i j hb)]
 · apply hchar
   have hsum:sumOn values (fun x=>x)=1:=hEig.2.1.trans (bell_trace_one L hL i j φ hφ h2)
   have hh:sumOn values (fun x=>x)=sumOn (values.filter (fun x=>decide (x=1))) (fun _=>1):=by
     rw[sumOn_filter]
     apply sumOn_congr
     intro x hx
     rcases bell_eigenvalues_zero_or_one L hL hi i j hb φ hφ h2 values hEig x hx with h|h
     · rw[h,if_neg (by grind)]
     · rw[h];simp
   rw[hh,sumOn_const] at hsum
   grind
#print axioms bell_eigenlist_rank_one
#print axioms bell_eigenvalues_zero_or_one
#print axioms actual_bell_projector_marginals
end Field
end R45BellProjector

