import R45AxisFourier
namespace R45MomentAssembly
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04PauliOperator R45NormalForm R45AxisFourier
def queryMask (u:Label n):Vec n:=fun i=>u.1 i||u.2 i
theorem query_support (u:Label n)(i:Fin n):queryMask u i=true↔supportAt u i:=by
 unfold queryMask supportAt ai idAxis
 cases h:u.1 i <;> cases h':u.2 i <;> simp
def AxisCompatible (a:Fin n→Axis)(u:Label n):Prop:=∀i,supportAt u i→ai u i=a i
theorem axis_mask_eq (a:Fin n→Axis)(u:Label n)(h:AxisCompatible a u):AxisLabel a (queryMask u)=u:=by
 apply label_ext
 · intro i
   by_cases hi:supportAt u i
   · have hm:queryMask u i=true:=(query_support u i).mpr hi
     change (queryMask u i&&(a i).1)=u.1 i
     rw[hm,←h i hi];rfl
   · have hm:queryMask u i=false:=by cases he:queryMask u i <;> simp_all [query_support]
     have hx:=congrArg Prod.fst (no_support_axis u i hi)
     change (queryMask u i&&(a i).1)=u.1 i
     rw[hm];exact hx.symm
 · intro i
   by_cases hi:supportAt u i
   · have hm:queryMask u i=true:=(query_support u i).mpr hi
     change (queryMask u i&&(a i).2)=u.2 i
     rw[hm,←h i hi];rfl
   · have hm:queryMask u i=false:=by cases he:queryMask u i <;> simp_all [query_support]
     have hx:=congrArg Prod.snd (no_support_axis u i hi)
     change (queryMask u i&&(a i).2)=u.2 i
     rw[hm];exact hx.symm
def LowQuery (u:Label n):Prop:=u=zero∨(∃i,singleAt u i)∨∃i j,pairAt u i j
def NoBellSupport (L:Label n→Prop)(u:Label n):Prop:=∀i,supportAt u i→¬BellSite L i
def InternalBell (L:Label n→Prop)(u:Label n):Prop:=∃i j,BellPair L i j∧pairAt u i j
theorem residual_axis_compatible (L:Label n→Prop)(hL:Isotropic L)(u:Label n)(hu:L u)(h:LowQuery u)(hr:NoBellSupport L u):
 AxisCompatible (chosenAxis L) u:=by
 intro i hi
 rcases h with hzero|⟨j,hj⟩|⟨j,k,hjk⟩
 · subst u;exact False.elim (hi rfl)
 · have he:i=j:=by
     apply Classical.byContradiction
     intro hn;exact hj.2 i hn hi
   subst i
   exact (chosen_agrees L hL j (hr j hi) _ ⟨u,hu,Or.inl hj,rfl⟩).symm
 · have he:i=j∨i=k:=by
     apply Classical.byContradiction
     intro hn;exact hjk.2.2.2 i (fun h=>hn (Or.inl h)) (fun h=>hn (Or.inr h)) hi
   rcases he with rfl|rfl
   · exact (chosen_agrees L hL i (hr i hi) _ ⟨u,hu,Or.inr ⟨k,hjk⟩,rfl⟩).symm
   · exact (chosen_agrees L hL i (hr i hi) _ ⟨u,hu,Or.inr ⟨j,pair_at_swap u j i hjk⟩,rfl⟩).symm
theorem every_low_label_classifies (L:Label n→Prop)(hL:Isotropic L)(u:Label n)(hu:L u)(h:LowQuery u):
 NoBellSupport L u∨InternalBell L u:=by
 classical
 by_cases hb:NoBellSupport L u
 · exact Or.inl hb
 · right
   have he:∃i,supportAt u i∧BellSite L i:=by
     apply Classical.byContradiction
     intro hn;apply hb
     intro i hi hBell;exact hn ⟨i,hi,hBell⟩
   obtain ⟨i,hi,⟨j,hBell⟩⟩:=he
   rcases h with h0|⟨k,hk⟩|⟨k,l,hkl⟩
   · subst u;exact False.elim (hi rfl)
   · have hh:i=k:=by apply Classical.byContradiction;intro hn;exact hk.2 i hn hi
     subst k;exact False.elim (bell_no_single L hL i j hBell u hu hk)
   · have hh:i=k∨i=l:=by
       apply Classical.byContradiction
       intro hn;exact hkl.2.2.2 i (fun h=>hn (Or.inl h)) (fun h=>hn (Or.inr h)) hi
     rcases hh with rfl|rfl
     · have hj:j=l:=by
         apply Classical.byContradiction
         intro hn;exact bell_no_external_pair L hL i j l hBell hn u hu hkl
       subst j;exact ⟨i,l,hBell,hkl⟩
     · have hj:j=k:=by
         apply Classical.byContradiction
         intro hn;exact bell_no_external_pair L hL i j k hBell hn u hu (pair_at_swap u k i hkl)
       subst j;exact ⟨i,k,hBell,pair_at_swap u k i hkl⟩
section Ordered
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
noncomputable def StabMoment (L:Label n→Prop)(s:Label n→Bool)(u:Label n):F:=open Classical in if L u then signF (s u) else 0
noncomputable def residualCharacter (L:Label n→Prop)(s:Label n→Bool)(b:Vec n):Bool:=s (AxisLabel (chosenAxis L) b)
noncomputable def blockMoment (L:Label n→Prop)(s:Label n→Bool)(t:Vec n)(u:Label n):F:=open Classical in
 if InternalBell L u then StabMoment L s u else
 if NoBellSupport L u ∧ AxisCompatible (chosenAxis L) u then signF (dotBit t (queryMask u)) else 0
theorem internal_not_residual (L:Label n→Prop)(u:Label n)(h:InternalBell L u):¬NoBellSupport L u:=by
 obtain ⟨i,j,hb,hp⟩:=h
 intro hn;exact hn i hp.2.1 ⟨j,hb⟩
theorem exact_moment_assembly (L:Label n→Prop)(hL:Subspace L)(hi:Isotropic L)(s:Label n→Bool)
 (hc:SignCharacter (axisRestriction L (chosenAxis L)) (residualCharacter L s))(h2:(2:F)≠0):
 ∃p:Vec n→F,(∀t,0≤p t)∧sumOn (allVec n) p=1∧∀u,LowQuery u→
  sumOn (allVec n) (fun t=>p t*blockMoment L s t u)=StabMoment L s u:=by
 classical
 let C:=axisRestriction L (chosenAxis L)
 let χ:=residualCharacter L s
 obtain ⟨p,hp,hn,hm⟩:=axis_probability_convex (F:=F) C (axis_restriction_subspace L hL _) χ hc h2
 refine ⟨p,hp,hn,?_⟩
 intro u hlow
 unfold blockMoment
 by_cases hb:InternalBell L u
 · simp only[if_pos hb];rw[sumOn_mul_right,hn];grind
 · simp only[if_neg hb]
   by_cases hr:NoBellSupport L u∧AxisCompatible (chosenAxis L) u
   · simp only[if_pos hr]
     have he:AxisLabel (chosenAxis L) (queryMask u)=u:=axis_mask_eq _ _ hr.2
     rw[hm]
     unfold C χ axisRestriction residualCharacter StabMoment
     rw[he]
   · simp only[if_neg hr]
     have hz:(fun t:Vec n=>p t*0)=(fun _=>0):=by funext t;grind
     rw[hz,sumOn_zero]
     unfold StabMoment
     have hlu:¬L u:=by
       intro hu
       rcases every_low_label_classifies L hi u hu hlow with hres|hbell
       · exact hr ⟨hres,residual_axis_compatible L hi u hu hlow hres⟩
       · exact hb hbell
     rw[if_neg hlu]
#print axioms exact_moment_assembly
end Ordered
end R45MomentAssembly

