import R141SimplexEvent
namespace R141CapSupport
open Lean.Grind R141Admissible R141L2 R141Polar R141Packing R141HullLocalization
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

-- Actual missed-volume indicator on a bounded physical container.
noncomputable def missed {n:Nat}(S:V (K:=K) n→Prop)(y:V (K:=K) n):K:=indicator (fun p=>¬Hull S p) y
noncomputable def firstGain {n:Nat}(S:V (K:=K) n→Prop)(x y:V (K:=K) n):K:=
 missed S y-missed (insert S x) y
noncomputable def secondChange {n:Nat}(S:V (K:=K) n→Prop)(x z y:V (K:=K) n):K:=
 missed (insert (insert S x) z) y-missed (insert S x) y-missed (insert S z) y+missed S y
theorem first_gain_bounds {n:Nat}(S:V (K:=K) n→Prop)(x y:V (K:=K) n):
 0≤firstGain S x y∧firstGain S x y≤1∧
 (firstGain S x y≠0→¬Hull S y∧Hull (insert S x) y):=by
 classical
 have h:=hull_insert S x y
 unfold firstGain missed indicator
 by_cases h1:Hull S y <;> by_cases h2:Hull (insert S x) y <;> simp[h1,h2] at * <;> grind
theorem second_gain_bounds {n:Nat}(S:V (K:=K) n→Prop)(x z y:V (K:=K) n):
 -(1:K)≤secondChange S x z y∧secondChange S x z y≤1:=by
 classical
 have h1:=hull_insert S x y
 have h2:=hull_insert S z y
 have h3:=hull_insert (insert S x) z y
 have h4:Hull (insert S z) y→Hull (insert (insert S x) z) y:=fun h=>(hull_insert_swap S x z y).2 (hull_insert (insert S z) x y h)
 unfold secondChange missed indicator
 by_cases hb:Hull S y <;> by_cases hx:Hull (insert S x) y <;> by_cases hz:Hull (insert S z) y <;>
 by_cases hboth:Hull (insert (insert S x) z) y <;> simp[hb,hx,hz,hboth] at * <;> grind
theorem one_insert_empty_cap {n:Nat}(S:V (K:=K) n→Prop)(x y:V (K:=K) n)
 (h: firstGain S x y≠0)
 (hsep:¬Hull S y→∃f,Separator S y f):
 ∃f,Separator S y f∧0≤f x:=by
 obtain ⟨_,_,h1⟩:=first_gain_bounds S x y
 obtain ⟨hy,hyx⟩:=h1 h
 obtain ⟨f,hf⟩:=hsep hy
 exact ⟨f,hf,separator_insert S x y f hf hyx⟩
theorem two_insert_empty_cap {n:Nat}(S:V (K:=K) n→Prop)(x z y:V (K:=K) n)
 (h:secondChange S x z y≠0)
 (hsep:∀T:V (K:=K) n→Prop, (T=S∨T=insert S x∨T=insert S z)→¬Hull T y→∃f,Separator T y f):
 ∃f,Separator S y f∧0≤f x∧0≤f z:=by
 apply simultaneous_hull_separator S x z y _ hsep
 exact (second_change_equiv_nonzero S x z y).1 h

theorem nonneg_sum {m:Nat}(a:V (K:=K) m)(h:∀i,0≤a i):0≤sumV a:=by
 have hh:=sum_le (fun _:Fin m=>(0:K)) a h
 rwa[sum_zero] at hh
theorem sum_ge_term {m:Nat}(a:V (K:=K) m)(ha:∀i,0≤a i)(i:Fin m):a i≤sumV a:=by
 induction m with
 | zero=> exact Fin.elim0 i
 | succ m ih=>
   simp only[sumV]
   have hpre:=nonneg_sum (fun j:Fin m=>a j.castSucc) (fun j=>ha j.castSucc)
   by_cases h:i=Fin.last m
   · subst i;grind
   · have hi:i.val<m:=by
       have h1:=i.isLt
       by_cases hn:i.val<m
       · exact hn
       · have he:i.val=m:=by omega
         exfalso
         apply h
         apply Fin.ext
         exact he
     let j:Fin m:=⟨i.val,hi⟩
     have hej:j.castSucc=i:=by apply Fin.ext;rfl
     have hh:=ih (fun j:Fin m=>a j.castSucc) (fun j=>ha j.castSucc) j
     rw[hej] at hh
     have hlast:=ha (Fin.last m)
     grind
-- Abstract finite net data: when y has a separating cap containing all
-- inserts, either the top event happened or one active enlarged cap contains
-- y and the inserts. This is precisely the geometric covering interface.
noncomputable def capBound {X:Type}{m:Nat}(D:Fin m→X→Prop)(active:Fin m→Prop)(top:Prop)(x y:X):K:=
 indicator (fun _ :X=>top) y+sumV (fun i=>indicator (fun p=>active i∧D i x∧D i p) y)
noncomputable def capBound2 {X:Type}{m:Nat}(D:Fin m→X→Prop)(active:Fin m→Prop)(top:Prop)(x z y:X):K:=
 indicator (fun _ :X=>top) y+sumV (fun i=>indicator (fun p=>active i∧D i x∧D i z∧D i p) y)
theorem first_support_bound {n m:Nat}(S:V (K:=K) n→Prop)(x y:V (K:=K) n)
 (D:Fin m→V (K:=K) n→Prop)(active:Fin m→Prop)(top:Prop)
 (hsep:¬Hull S y→∃f,Separator S y f)
 (hnet:∀f,Separator S y f→0≤f x→top∨∃i,active i∧D i x∧D i y):
 firstGain S x y≤capBound D active top x y:=by
 have h0:=first_gain_bounds S x y
 have hsum:=nonneg_sum (fun i=>indicator (K:=K) (fun p=>active i∧D i x∧D i p) y) (fun i=>ind_pos _ _)
 have htop:=ind_pos (K:=K) (fun _ :V (K:=K) n=>top) y
 unfold capBound
 by_cases h:firstGain S x y=0
 · rw[h];grind
 · obtain ⟨f,hf,hx⟩:=one_insert_empty_cap S x y h hsep
   obtain ht|⟨i,hi⟩:=hnet f hf hx
   · rw[ind_eq_one _ _ ht]
     grind
   · have hterm:=sum_ge_term (fun j=>indicator (K:=K) (fun p=>active j∧D j x∧D j p) y) (fun j=>ind_pos _ _) i
     have he:indicator (K:=K) (fun p=>active i∧D i x∧D i p) y=1:=ind_eq_one _ _ hi
     rw[he] at hterm
     grind
theorem second_support_bound {n m:Nat}(S:V (K:=K) n→Prop)(x z y:V (K:=K) n)
 (D:Fin m→V (K:=K) n→Prop)(active:Fin m→Prop)(top:Prop)
 (hsep:∀T:V (K:=K) n→Prop, (T=S∨T=insert S x∨T=insert S z)→¬Hull T y→∃f,Separator T y f)
 (hnet:∀f,Separator S y f→0≤f x→0≤f z→top∨∃i,active i∧D i x∧D i z∧D i y):
 -(capBound2 D active top x z y)≤secondChange S x z y∧secondChange S x z y≤capBound2 D active top x z y:=by
 have h0:=second_gain_bounds S x z y
 have hsum:=nonneg_sum (fun i=>indicator (K:=K) (fun p=>active i∧D i x∧D i z∧D i p) y) (fun i=>ind_pos _ _)
 have htop:=ind_pos (K:=K) (fun _ :V (K:=K) n=>top) y
 unfold capBound2
 by_cases h:secondChange S x z y=0
 · rw[h];grind
 · obtain ⟨f,hf,hx,hz⟩:=two_insert_empty_cap S x z y h hsep
   obtain ht|⟨i,hi⟩:=hnet f hf hx hz
   · rw[ind_eq_one _ _ ht];grind
   · have hterm:=sum_ge_term (fun j=>indicator (K:=K) (fun p=>active j∧D j x∧D j z∧D j p) y) (fun j=>ind_pos _ _) i
     have he:indicator (K:=K) (fun p=>active i∧D i x∧D i z∧D i p) y=1:=ind_eq_one _ _ hi
     rw[he] at hterm
     grind

-- Exact finite cap envelope integral, including overlapping caps.
noncomputable def gated {X:Type}{m:Nat}(P:Volume X K)
 (D:Fin m→X→Prop)(enabled:Fin m→Prop)(top:Prop):K:=
 indicator (fun _ :Unit=>top) ()*P.I (fun _=>1)
 +sumV (fun i=>indicator (fun _ :Unit=>enabled i) ()*vol P (D i))
noncomputable def envelope {X:Type}{m:Nat}(D:Fin m→X→Prop)(enabled:Fin m→Prop)(top:Prop)(y:X):K:=
 indicator (fun _ :X=>top) y+sumV (fun i=>indicator (fun p=>enabled i∧D i p) y)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem envelope_valid_integral {X:Type}{m:Nat}(P:Volume X K)
 (D:Fin m→X→Prop)(enabled:Fin m→Prop)(top:Prop)(hD:∀i,P.valid (indicator (D i))):
 P.valid (envelope D enabled top)∧P.I (envelope D enabled top)=gated P D enabled top:=by
 let t:K:=indicator (fun _ :Unit=>top) ()
 let a:Fin m→K:=fun i=>indicator (fun _ :Unit=>enabled i) ()
 have htop:(fun y:X=>indicator (K:=K) (fun _ :X=>top) y)=(fun _=>t*1):=by
   funext y;unfold t
   by_cases h:top
   · rw[ind_eq_one _ _ h,ind_eq_one _ _ h];grind
   · rw[ind_eq_zero _ _ h,ind_eq_zero _ _ h];grind
 have heach:∀i,(fun y:X=>indicator (K:=K) (fun p=>enabled i∧D i p) y)=(fun y=>a i*indicator (D i) y):=by
   intro i;funext y;unfold a
   by_cases h:enabled i
   · rw[ind_eq_one (fun _ :Unit=>enabled i) () h]
     by_cases hd:D i y
     · rw[ind_eq_one _ _ hd,ind_eq_one _ _ ⟨h,hd⟩];grind
     · rw[ind_eq_zero _ _ hd,ind_eq_zero _ _ (fun h=>hd h.2)];grind
   · rw[ind_eq_zero (fun _ :Unit=>enabled i) () h,ind_eq_zero _ _ (fun hh=>h hh.1)];grind
 let F:Fin m→X→K:=fun i y=>a i*indicator (D i) y
 have hF:∀i,P.valid (F i):=fun i=>P.scale _ _ (hD i)
 have hv:=finite_sum_valid P.toDomain F hF
 have hconst:P.valid (fun _:X=>t*1):=P.scale _ _ (P.const 1)
 have he:envelope (K:=K) D enabled top=(fun y=>t*1+sumV (fun i=>F i y)):=by
   funext y
   unfold envelope
   have hh:=congrFun htop y
   rw[hh]
   congr 2
   funext i
   exact congrFun (heach i) y
 rw[he]
 refine ⟨P.add _ _ hconst hv,?_⟩
 rw[P.linear_add _ _ hconst hv,P.linear_scale _ _ (P.const 1),finite_sum_integral P F hF]
 unfold gated
 congr 1
 congr 1;funext i
 exact P.linear_scale _ _ (hD i)
theorem signed_envelope_integral {X:Type}{m:Nat}(P:Volume X K)
 (D:Fin m→X→Prop)(enabled:Fin m→Prop)(top:Prop)(hD:∀i,P.valid (indicator (D i)))
 (f:X→K)(hf:P.valid f)
 (h:∀y,-envelope D enabled top y≤f y∧f y≤envelope D enabled top y):
 -(gated P D enabled top)≤P.I f∧P.I f≤gated P D enabled top:=by
 obtain ⟨hv,hI⟩:=envelope_valid_integral P D enabled top hD
 have hh:=P.monotone _ _ hf hv (fun y=>(h y).2)
 rw[hI] at hh
 have hn:=P.monotone (fun y=>-1*envelope D enabled top y) f (P.scale (-1) _ hv) hf (fun y=>by have h2:=(h y).1;grind)
 rw[P.linear_scale _ _ hv,hI] at hn
 exact ⟨by grind,hh⟩
noncomputable def Fvol {n:Nat}(P:Volume (V (K:=K) n) K)(S:V (K:=K) n→Prop):K:=P.I (missed S)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem I_sub {X:Type}(P:Volume X K)(f g:X→K)(hf:P.valid f)(hg:P.valid g):P.I (fun y=>f y-g y)=P.I f-P.I g:=by
 have h:=P.linear_add _ _ hf (P.scale (-1) _ hg)
 rw[P.linear_scale _ _ hg] at h
 have he:(fun y=>f y+-1*g y)=(fun y=>f y-g y):=by funext y;grind
 rw[he] at h;grind
theorem integrated_first_gain {n m:Nat}(P:Volume (V (K:=K) n) K)(S:V (K:=K) n→Prop)(x:V (K:=K) n)
 (D:Fin m→V (K:=K) n→Prop)(active:Fin m→Prop)(top:Prop)(hD:∀i,P.valid (indicator (D i)))
 (hS:P.valid (missed S))(hX:P.valid (missed (insert S x)))
 (hsep:∀y,¬Hull S y→∃f,Separator S y f)
 (hnet:∀y f,Separator S y f→0≤f x→top∨∃i,active i∧D i x∧D i y):
 Fvol P S-Fvol P (insert S x)≤gated P D (fun i=>active i∧D i x) top:=by
 have hg:P.valid (firstGain S x):=domain_sub P.toDomain _ _ hS hX
 have hh:=signed_envelope_integral P D (fun i=>active i∧D i x) top hD (firstGain S x) hg
   (fun y=>by
     have h1:=first_support_bound S x y D active top (hsep y) (hnet y)
     have h2:0≤firstGain S x y:=(first_gain_bounds S x y).1
     have h3:capBound (K:=K) D active top x y=envelope D (fun i=>active i∧D i x) top y:=by
       unfold capBound envelope
       congr 2
       funext i
       congr 1
       funext p
       apply propext
       constructor
       · intro h;exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩
       · intro h;exact ⟨h.1.1,h.1.2,h.2⟩
     rw[h3] at h1
     exact ⟨by grind,h1⟩)
 have he:P.I (firstGain S x)=Fvol P S-Fvol P (insert S x):=I_sub P _ _ hS hX
 rw[he] at hh
 exact hh.2
theorem integrated_second_gain {n m:Nat}(P:Volume (V (K:=K) n) K)(S:V (K:=K) n→Prop)(x z:V (K:=K) n)
 (D:Fin m→V (K:=K) n→Prop)(active:Fin m→Prop)(top:Prop)(hD:∀i,P.valid (indicator (D i)))
 (hS:P.valid (missed S))(hX:P.valid (missed (insert S x)))(hZ:P.valid (missed (insert S z)))
 (hXZ:P.valid (missed (insert (insert S x) z)))
 (hsep:∀y T,(T=S∨T=insert S x∨T=insert S z)→¬Hull T y→∃f,Separator T y f)
 (hnet:∀y f,Separator S y f→0≤f x→0≤f z→top∨∃i,active i∧D i x∧D i z∧D i y):
 let q:=Fvol P (insert (insert S x) z)-Fvol P (insert S x)-Fvol P (insert S z)+Fvol P S;
 -(gated P D (fun i=>active i∧D i x∧D i z) top)≤q∧q≤gated P D (fun i=>active i∧D i x∧D i z) top:=by
 have hv1:=domain_sub P.toDomain _ _ hXZ hX
 have hv2:=domain_sub P.toDomain _ _ hv1 hZ
 have hg:P.valid (secondChange S x z):=P.add _ _ hv2 hS
 have hh:=signed_envelope_integral P D (fun i=>active i∧D i x∧D i z) top hD (secondChange S x z) hg
   (fun y=>by
     have h1:=second_support_bound S x z y D active top (hsep y) (hnet y)
     have he:capBound2 (K:=K) D active top x z y=envelope D (fun i=>active i∧D i x∧D i z) top y:=by
       unfold capBound2 envelope
       congr 2
       funext i
       congr 1
       funext p
       apply propext
       constructor
       · intro h;exact ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩
       · intro h;exact ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩
     rwa[he] at h1)
 have he:P.I (secondChange S x z)=Fvol P (insert (insert S x) z)-Fvol P (insert S x)-Fvol P (insert S z)+Fvol P S:=by
   unfold secondChange Fvol
   rw[P.linear_add _ _ hv2 hS,I_sub P _ _ hv1 hZ,I_sub P _ _ hXZ hX]
 rw[he] at hh
 exact hh
end R141CapSupport
#print axioms R141CapSupport.first_gain_bounds
#print axioms R141CapSupport.second_gain_bounds
#print axioms R141CapSupport.one_insert_empty_cap
#print axioms R141CapSupport.two_insert_empty_cap
#print axioms R141CapSupport.nonneg_sum
#print axioms R141CapSupport.sum_ge_term
#print axioms R141CapSupport.first_support_bound
#print axioms R141CapSupport.second_support_bound

#print axioms R141CapSupport.envelope_valid_integral
#print axioms R141CapSupport.signed_envelope_integral
#print axioms R141CapSupport.I_sub
#print axioms R141CapSupport.integrated_first_gain
#print axioms R141CapSupport.integrated_second_gain
