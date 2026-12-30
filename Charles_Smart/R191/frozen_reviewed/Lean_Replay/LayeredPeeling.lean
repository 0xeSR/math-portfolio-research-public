import Std
namespace LayeredPeeling
open Lean.Grind
theorem finite_pigeonhole (k:Nat)(f:Fin (k+1)→Fin k):∃i j,i≠j∧f i=f j:=by
 classical
 induction k with
 | zero => exact Fin.elim0 (f 0)
 | succ k ih =>
   by_cases h:∃i j,i≠j∧f i=f j
   · exact h
   · exfalso
     have hinj:∀i j,f i=f j→i=j:=by
       intro i j he
       by_cases hh:i=j
       · exact hh
       · exact False.elim (h ⟨i,j,hh,he⟩)
     let a:Nat:=(f (Fin.last (k+1))).val
     have ha: a<k+1:=(f _).isLt
     have hne:∀i:Fin (k+1),(f i.castSucc).val≠a:=by
       intro i he
       have heq:f i.castSucc=f (Fin.last (k+1)):=Fin.ext he
       have hh:=congrArg Fin.val (hinj _ _ heq)
       simp [Fin.val_last] at hh
       omega
     let g:Fin (k+1)→Fin k:=fun i=>
       ⟨if (f i.castSucc).val<a then (f i.castSucc).val else (f i.castSucc).val-1,by
         have hh:=(f i.castSucc).isLt
         have hni:=hne i
         split <;> omega⟩
     obtain ⟨i,j,hij,hg⟩:=ih g
     have he:=congrArg Fin.val hg
     have hi:=hne i
     have hj:=hne j
     dsimp [g] at he
     split at he <;> split at he <;>
        have hh:(f i.castSucc).val=(f j.castSucc).val:=by omega
     all_goals
       have heq:=hinj i.castSucc j.castSucc (Fin.ext hh)
       apply hij
       exact Fin.ext (congrArg (fun z : Fin (k+2)=>z.val) heq)

variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
theorem cast_le (a b:Nat)(h:a≤b):(a:K)≤(b:K):=by
 obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le h
 subst b
 have h0:0≤(d:K):=by
   induction d with
   | zero => rw[Semiring.natCast_zero];grind
   | succ d ih => rw[Semiring.natCast_succ];grind
 rw[Semiring.natCast_add]
 grind
theorem cast_step (a b:Nat)(h:a<b):(a:K)+1≤(b:K):=by
 have h1:=cast_le (K:=K) (a+1) b (by omega)
 rwa[Semiring.natCast_succ] at h1

def center (a s:K)(i:Nat):K:=a+s/2+(i:K)*s
def candidate (a s r:K)(i:Nat)(x:K):Prop:=center a s i-r≤x∧x≤center a s i+r
def intervalConvex (P:K→Prop):Prop:=∀x y z,P x→P y→x≤z→z≤y→P z
theorem candidate_separation (a s r:K)(hs:0<s)(_hr:0≤r)(hsize:4*r≤s)
 (i j:Nat)(hij:i<j)(x y:K)(hx:candidate a s r i x)(hy:candidate a s r j y):
 s/2≤y-x:=by
 have hcast:=cast_step (K:=K) i j hij
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hcast (show 0≤s by grind)
 unfold candidate center at hx hy
 grind

theorem cell_pick (k:Nat)(a s r:K)(hs:0<s)(hr:0≤r)(hsize:4*r≤s)
 (H:Fin k→K→Prop)(hConvex:∀i,intervalConvex (H i)):
 (∃i:Fin (k+1),∀x,candidate a s r i.val x→∀j,¬H j x)∨
 (∃x y:K,s/2≤y-x ∧∃j,∀z,x≤z→z≤y→H j z):=by
 classical
 by_cases h:∃i:Fin (k+1),∀x,candidate a s r i.val x→∀j,¬H j x
 · exact Or.inl h
 · right
   have hw:∀i:Fin (k+1),∃x,∃j,candidate a s r i.val x∧H j x:=by
     intro i
     by_cases hex:∃x,∃j,candidate a s r i.val x∧H j x
     · exact hex
     · exfalso
       apply h
       exact ⟨i,fun x hx j hj=>hex ⟨x,j,hx,hj⟩⟩
   let v:=fun i=>Classical.choose (hw i)
   let f:=fun i=>Classical.choose (Classical.choose_spec (hw i))
   have hv:∀i,candidate a s r i.val (v i)∧H (f i) (v i):=by
     intro i
     exact Classical.choose_spec (Classical.choose_spec (hw i))
   obtain ⟨i,j,hij,heq⟩:=finite_pigeonhole k f
   by_cases hi:i.val<j.val
   · have hx:=candidate_separation a s r hs hr hsize i.val j.val hi (v i) (v j) (hv i).1 (hv j).1
     refine ⟨v i,v j,hx,f i,?_⟩
     intro z hz1 hz2
     apply hConvex (f i) (v i) (v j) z (hv i).2 _ hz1 hz2
     rw[heq];exact (hv j).2
   · have hji:j.val<i.val:=by
       have hn:i.val≠j.val:=fun he=>hij (Fin.ext he)
       omega
     have hx:=candidate_separation a s r hs hr hsize j.val i.val hji (v j) (v i) (hv j).1 (hv i).1
     refine ⟨v j,v i,hx,f j,?_⟩
     intro z hz1 hz2
     apply hConvex (f j) (v j) (v i) z (hv j).2 _ hz1 hz2
     rw[←heq];exact (hv i).2

noncomputable def absK (x:K):K:=@ite K (0≤x) (Classical.propDecidable _) x (-x)
theorem abs_nonneg (x:K):0≤absK x:=by unfold absK;split <;> grind
theorem abs_le_iff (x r:K):absK x≤r↔ -r≤x∧x≤r:=by unfold absK;split <;> grind
theorem abs_lt_iff (x r:K):absK x<r↔ -r<x∧x<r:=by unfold absK;split <;> grind
noncomputable def clip (x:K):K:=@ite K (x≤0) (Classical.propDecidable _) 0
 (@ite K (1≤x) (Classical.propDecidable _) 1 x)
theorem clip_bounds (x:K):0≤clip x∧clip x≤1:=by
 unfold clip
 split
 · grind
 · split <;> grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem clip_zero (x:K)(h:x≤0):clip x=0:=by unfold clip;rw[if_pos h]
theorem clip_one (x:K)(h:1≤x):clip x=1:=by unfold clip;rw[if_neg (by grind : ¬x≤0),if_pos h]
theorem clip_high (x t:K)(ht:0<t):t≤clip x↔t≤1∧t≤x:=by
 unfold clip
 split
 · grind
 · split <;> grind
noncomputable def hat (a ell c y:K):K:=a*clip (2-4*(absK (y-c)/ell))
theorem hat_bounds (a ell c y:K)(ha:0≤a):0≤hat a ell c y∧hat a ell c y≤a:=by
 have h:=clip_bounds (2-4*(absK (y-c)/ell))
 have h1:=OrderedRing.mul_nonneg ha h.1
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h.2 ha
 unfold hat;grind
theorem hat_zero (a ell c y:K)(he:0<ell)(h:ell/2≤absK (y-c)):hat a ell c y=0:=by
 have hI:0<ell⁻¹:=Field.IsOrdered.inv_pos_iff.mpr he
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤ell⁻¹ by grind)
 have hcan:ell*ell⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hh:2-4*(absK (y-c)/ell)≤0:=by grind
 unfold hat;rw[clip_zero _ hh];grind
theorem hat_plateau (a ell c y:K)(he:0<ell)(h:absK (y-c)≤ell/4):hat a ell c y=a:=by
 have hI:0<ell⁻¹:=Field.IsOrdered.inv_pos_iff.mpr he
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤ell⁻¹ by grind)
 have hcan:ell*ell⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hh:1≤2-4*(absK (y-c)/ell):=by grind
 unfold hat;rw[clip_one _ hh];grind


theorem clip_mono (x y:K)(h:x≤y):clip x≤clip y:=by
 by_cases hx:x≤0
 · rw[clip_zero _ hx];exact (clip_bounds y).1
 · by_cases hy:1≤y
   · rw[clip_one _ hy];exact (clip_bounds x).2
   · have hx1:¬1≤x:=by grind
     have hy0:¬y≤0:=by grind
     unfold clip
     rw[if_neg hx,if_neg hx1,if_neg hy0,if_neg hy]
     exact h
theorem hat_antitone_abs (a ell c x y:K)(ha:0≤a)(he:0<ell)
 (h:absK (x-c)≤absK (y-c)):hat a ell c y≤hat a ell c x:=by
 have hI:0<ell⁻¹:=Field.IsOrdered.inv_pos_iff.mpr he
 have hm:=OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤ell⁻¹ by grind)
 have h1:2-4*(absK (y-c)/ell)≤2-4*(absK (x-c)/ell):=by grind
 have h2:=clip_mono _ _ h1
 unfold hat
 exact OrderedRing.mul_le_mul_of_nonneg_left h2 ha
theorem hat_high_convex (a ell c t:K)(ha:0≤a)(he:0<ell):
 intervalConvex (fun y=>t≤hat a ell c y):=by
 intro x y z hx hy hxz hzy
 by_cases h:0≤z-c
 · have hz:absK (z-c)=z-c:=by unfold absK;rw[if_pos h]
   have hY:0≤y-c:=by grind
   have hyA:absK (y-c)=y-c:=by unfold absK;rw[if_pos hY]
   have hA:absK (z-c)≤absK (y-c):=by rw[hz,hyA];grind
   exact Std.le_trans hy (hat_antitone_abs a ell c z y ha he hA)
 · have hz:absK (z-c)= -(z-c):=by unfold absK;rw[if_neg h]
   have hX:¬0≤x-c:=by grind
   have hxA:absK (x-c)= -(x-c):=by unfold absK;rw[if_neg hX]
   have hA:absK (z-c)≤absK (x-c):=by rw[hz,hxA];grind
   exact Std.le_trans hx (hat_antitone_abs a ell c z x ha he hA)

structure Stage (K:Type) [Field K] [LE K] [LT K] where
 n:Nat
 w:K
 ell:K
 a:K
 centers:Fin n→Option K
 wpos:0<w
 ellpos:0<ell
 apos:0<a
 inner:∀i c,centers i=some c→(i.val:K)*w+w/4≤c-ell/2∧c+ell/2≤(i.val:K)*w+3*w/4
def hit (S:Stage K)(y c:K):Prop:=∃i,S.centers i=some c∧absK (y-c)<S.ell/2
noncomputable def value (S:Stage K)(y:K):K:=by
 classical
 exact if h:∃c,hit S y c then hat S.a S.ell (Classical.choose h) y else 0
theorem hit_separated (S:Stage K)(x y c c':K)(hx:hit S x c)(hy:hit S y c')
 (hxy:y-x<S.w/2)(hyx:x-y<S.w/2):c=c':=by
 obtain ⟨i,hi,hxx⟩:=hx
 obtain ⟨j,hj,hyy⟩:=hy
 have h1:=S.inner i c hi
 have h2:=S.inner j c' hj
 rw[abs_lt_iff] at hxx hyy
 by_cases he:i=j
 · subst j;rw[hi] at hj;exact Option.some.inj hj
 · have hv:i.val≠j.val:=fun h=>he (Fin.ext h)
   by_cases hlt:i.val<j.val
   · have hC:=cast_step (K:=K) i.val j.val hlt
     have hM:=OrderedRing.mul_le_mul_of_nonneg_right hC (show 0≤S.w by have:=S.wpos;grind)
     grind
   · have hC:=cast_step (K:=K) j.val i.val (by omega)
     have hM:=OrderedRing.mul_le_mul_of_nonneg_right hC (show 0≤S.w by have:=S.wpos;grind)
     grind
theorem value_of_hit (S:Stage K)(y c:K)(h:hit S y c):value S y=hat S.a S.ell c y:=by
 classical
 unfold value
 have h1:∃c',hit S y c':=⟨c,h⟩
 rw[dif_pos h1]
 have hp:0<S.w/2:=by
   have hh:=OrderedRing.mul_pos S.wpos (Field.IsOrdered.inv_pos_iff.mpr (show (0:K)<2 by grind))
   grind
 have he:=hit_separated S y y (Classical.choose h1) c (Classical.choose_spec h1) h (by grind) (by grind)
 rw[he]
theorem value_bounds (S:Stage K)(y:K):0≤value S y∧value S y≤S.a:=by
 classical
 unfold value
 split
 · exact hat_bounds _ _ _ _ (by have:=S.apos;grind)
 · have:=S.apos;grind
theorem value_high_hits (S:Stage K)(y t:K)(ht:0<t)(h:t≤value S y):
 ∃c,hit S y c∧t≤hat S.a S.ell c y:=by
 classical
 unfold value at h
 split at h
 · rename_i h1
   exact ⟨Classical.choose h1,Classical.choose_spec h1,h⟩
 · grind
theorem value_high_convex_cell (S:Stage K)(a w t:K)(ht:0<t)(hw:w<S.w/2):
 intervalConvex (fun y=>a≤y∧y≤a+w∧t≤value S y):=by
 intro x y z hx hy hxz hzy
 obtain ⟨c,hcx,hhatx⟩:=value_high_hits S x t ht hx.2.2
 obtain ⟨c',hcy,hhaty⟩:=value_high_hits S y t ht hy.2.2
 have hc:=hit_separated S x y c c' hcx hcy (by grind) (by have:=S.wpos;grind)
 subst c'
 have hh:=hat_high_convex S.a S.ell c t (by have:=S.apos;grind) S.ellpos x y z hhatx hhaty hxz hzy
 have hcz:hit S z c:=by
   obtain ⟨i,hi,_⟩:=hcx
   refine ⟨i,hi,?_⟩
   by_cases h:absK (z-c)<S.ell/2
   · exact h
   · have he:=hat_zero S.a S.ell c z S.ellpos (by grind)
     change t≤hat S.a S.ell c z at hh
     rw[he] at hh;grind
 rw[value_of_hit S z c hcz]
 exact ⟨by grind,by grind,hh⟩

noncomputable def base (y:K):K:=clip (2-8*y)
theorem base_high_convex (t:K):intervalConvex (fun y=>t≤base y):=by
 intro x y z hx hy hxz hzy
 unfold base at hy ⊢
 exact Std.le_trans hy (clip_mono _ _ (by grind))
theorem base_bounds (y:K):0≤base y∧base y≤1:=clip_bounds _
theorem base_zero (y:K)(hy:1/4≤y):base y=0:=by unfold base;apply clip_zero;grind
theorem base_one (y:K)(hy:y≤1/8):base y=1:=by unfold base;apply clip_one;grind

structure Params (K:Type) [Field K] [LE K] [LT K] where
 n:Nat→Nat
 w:Nat→K
 ell:Nat→K
 a:Nat→K
 eta:Nat→K
 npos:∀k,0<n k
 wpos:∀k,0<w k
 ellpos:∀k,0<ell k
 apos:∀k,0<a k
 etaPos:∀k,0<eta k
 mesh:∀k,(n k:K)*w k=1
 small:∀k,40*((k+2:Nat):K)*ell k≤w k
 ampThreshold:∀k,8*((k+2:Nat):K)*eta k≤a k
 descendW:∀i k,i<k→w k<w i/2
 descendA:∀i k,i<k→a k≤a i
 amp_le:∀k,a k≤1

def threshold (P:Params K)(k:Nat):K:=8*((k+2:Nat):K)*P.eta k
def spacing (P:Params K)(k:Nat):K:=P.w k/(4*((k+2:Nat):K))
def cellLeft (P:Params K)(k j:Nat):K:=(j:K)*P.w k
def anchor (P:Params K)(k j:Nat):K:=cellLeft P k j+P.w k/4

theorem cast_pos (n:Nat)(h:0<n):0<(n:K):=by
 have h1:=cast_le (K:=K) 1 n (by omega)
 have h2:(1:Nat)=0+1:=rfl
 rw[h2,Semiring.natCast_succ,Semiring.natCast_zero] at h1
 grind
theorem spacing_pos (P:Params K)(k:Nat):0<spacing P k:=by
 have hc:=cast_pos (K:=K) (k+2) (by omega)
 have h:=OrderedRing.mul_pos (show (0:K)<4 by grind) hc
 have hi:0<(4*((k+2:Nat):K))⁻¹:=Field.IsOrdered.inv_pos_iff.mpr h
 have hm:=OrderedRing.mul_pos (P.wpos k) hi
 unfold spacing;grind
theorem threshold_pos (P:Params K)(k:Nat):0<threshold P k:=by
 have hc:=cast_pos (K:=K) (k+2) (by omega)
 have hm:=OrderedRing.mul_pos (OrderedRing.mul_pos (show (0:K)<8 by grind) hc) (P.etaPos k)
 exact hm
theorem spacing_eq (P:Params K)(k:Nat):((k+2:Nat):K)*spacing P k=P.w k/4:=by
 have h:=cast_pos (K:=K) (k+2) (by omega)
 unfold spacing
 have h0:(4*((k+2:Nat):K))≠0:=by have:=OrderedRing.mul_pos (show (0:K)<4 by grind) h;grind
 have h1: (P.w k/(4*((k+2:Nat):K)))*(4*((k+2:Nat):K))=P.w k:=Field.div_mul_cancel h0
 grind
theorem candidate_size (P:Params K)(k:Nat):4*(5*P.ell k/2)≤spacing P k:=by
 have h:=P.small k
 have hd:=cast_pos (K:=K) (k+2) (by omega)
 have h0:0<4*((k+2:Nat):K):=OrderedRing.mul_pos (by grind) hd
 have hi:0<(4*((k+2:Nat):K))⁻¹:=Field.IsOrdered.inv_pos_iff.mpr h0
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤(4*((k+2:Nat):K))⁻¹ by grind)
 have h2:(4*((k+2:Nat):K))*(4*((k+2:Nat):K))⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h3:40*((k+2:Nat):K)*P.ell k*(4*((k+2:Nat):K))⁻¹=(10*P.ell k)*(4*((k+2:Nat):K)*(4*((k+2:Nat):K))⁻¹):=by grind
 rw[h3,h2] at h1
 unfold spacing
 grind
theorem candidate_in_middle (P:Params K)(k j:Nat)(i:Fin (k+2))(y:K)
 (hy:candidate (anchor P k j) (spacing P k) (5*P.ell k/2) i.val y):
 anchor P k j≤y∧y≤anchor P k j+P.w k/4:=by
 have h1:=spacing_pos P k
 have h2:=candidate_size P k
 have h3:=spacing_eq P k
 have hi0:=cast_le (K:=K) 0 i.val (by omega)
 rw[Semiring.natCast_zero] at hi0
 have hi1:=cast_step (K:=K) i.val (k+2) i.isLt
 have hm:=OrderedRing.mul_le_mul_of_nonneg_right hi1 (show 0≤spacing P k by grind)
 have hm0:=OrderedRing.mul_nonneg hi0 (show 0≤spacing P k by grind)
 unfold candidate center at hy
 grind
def oldHigh (P:Params K)(k j:Nat)(prev:Fin k→Stage K)(i:Fin (k+1))(y:K):Prop:=
 cellLeft P k j≤y∧y≤cellLeft P k j+P.w k∧
 if h:i.val<k then threshold P k≤value (prev ⟨i.val,h⟩) y else threshold P k≤base y

theorem oldHigh_convex (P:Params K)(k j:Nat)(prev:Fin k→Stage K)
 (hw:∀i,(prev i).w=P.w i.val)(i:Fin (k+1)):intervalConvex (oldHigh P k j prev i):=by
 intro x y z hx hy hxz hzy
 unfold oldHigh at *
 by_cases hi:i.val<k
 · simp only [dif_pos hi] at hx hy ⊢
   have hWidth:=P.descendW i.val k hi
   rw[←hw ⟨i.val,hi⟩] at hWidth
   exact value_high_convex_cell (prev ⟨i.val,hi⟩) _ _ _ (threshold_pos P k) hWidth x y z hx hy hxz hzy
 · simp only [dif_neg hi] at hx hy ⊢
   exact ⟨by grind,by grind,base_high_convex _ x y z hx.2.2 hy.2.2 hxz hzy⟩

def clean (P:Params K)(k j:Nat)(prev:Fin k→Stage K)(c:K):Prop:=
 anchor P k j≤c-5*P.ell k/2 ∧ c+5*P.ell k/2≤anchor P k j+P.w k/4 ∧
 ∀y,c-5*P.ell k/2≤y→y≤c+5*P.ell k/2→
 base y<threshold P k∧∀i,value (prev i) y<threshold P k
def dense (P:Params K)(k j:Nat)(prev:Fin k→Stage K):Prop:=
 ∃x y:K,spacing P k/2≤y-x∧cellLeft P k j≤x∧y≤cellLeft P k j+P.w k∧
 ∀z,x≤z→z≤y→threshold P k≤base z∨∃i,threshold P k≤value (prev i) z

theorem select_cell (P:Params K)(k j:Nat)(prev:Fin k→Stage K)
 (hw:∀i,(prev i).w=P.w i.val):
 (∃c,clean P k j prev c)∨dense P k j prev:=by
 have hs:=spacing_pos P k
 have hr:0≤5*P.ell k/2:=by
   have hp:=OrderedRing.mul_pos (show (0:K)<5 by grind) (P.ellpos k)
   have hi:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have hh:=OrderedRing.mul_pos hp hi
   grind
 have h:=cell_pick (k+1) (anchor P k j) (spacing P k) (5*P.ell k/2) hs hr (candidate_size P k)
    (oldHigh P k j prev) (oldHigh_convex P k j prev hw)
 rcases h with ⟨i,hi⟩|⟨x,y,hxy,q,hq⟩
 · left
   let c:=center (anchor P k j) (spacing P k) i.val
   have h1:=candidate_in_middle P k j i (c-5*P.ell k/2) (by unfold candidate c;grind)
   have h2:=candidate_in_middle P k j i (c+5*P.ell k/2) (by unfold candidate c;grind)
   refine ⟨c,h1.1,h2.2,?_⟩
   intro y hy1 hy2
   have hy:candidate (anchor P k j) (spacing P k) (5*P.ell k/2) i.val y:=⟨hy1,hy2⟩
   have hm:=candidate_in_middle P k j i y hy
   have hw0:=P.wpos k
   have hcl:cellLeft P k j≤y∧y≤cellLeft P k j+P.w k:=by unfold anchor at hm;grind
   constructor
   · by_cases hh:base y<threshold P k
     · exact hh
     · have hn:=hi y hy (Fin.last k)
       apply False.elim
       apply hn
       unfold oldHigh
       simp only [Fin.val_last,dif_neg (show ¬k<k by omega)]
       exact ⟨hcl.1,hcl.2,by grind⟩
   · intro q
     by_cases hh:value (prev q) y<threshold P k
     · exact hh
     · have hn:=hi y hy q.castSucc
       apply False.elim
       apply hn
       unfold oldHigh
       simp only [Fin.val_castSucc,dif_pos q.isLt]
       exact ⟨hcl.1,hcl.2,by grind⟩
 · right
   have hx:=hq x (by grind) (by grind)
   have hy:=hq y (by grind) (by grind)
   refine ⟨x,y,hxy,hx.1,hy.2.1,?_⟩
   intro z hz1 hz2
   have h:=hq z hz1 hz2
   unfold oldHigh at h
   by_cases hh:q.val<k
   · simp only [dif_pos hh] at h
     exact Or.inr ⟨⟨q.val,hh⟩,h.2.2⟩
   · simp only [dif_neg hh] at h
     exact Or.inl h.2.2

noncomputable def chooseCenter (P:Params K)(k:Nat)(prev:Fin k→Stage K)(j:Fin (P.n k)):Option K:=by
 classical
 exact if h:∃c,clean P k j.val prev c then some (Classical.choose h) else none
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem chooseCenter_some (P:Params K)(k:Nat)(prev:Fin k→Stage K)(j:Fin (P.n k))(c:K)
 (h:chooseCenter P k prev j=some c):clean P k j.val prev c:=by
 classical
 unfold chooseCenter at h
 split at h
 · rename_i h1
   have he:=Option.some.inj h
   rw[←he]
   exact Classical.choose_spec h1
 · contradiction
theorem chooseCenter_none (P:Params K)(k:Nat)(prev:Fin k→Stage K)(hw:∀i,(prev i).w=P.w i.val)(j:Fin (P.n k))
 (h:chooseCenter P k prev j=none):dense P k j.val prev:=by
 classical
 unfold chooseCenter at h
 split at h
 · contradiction
 · rename_i h1
   exact (select_cell P k j.val prev hw).resolve_left h1
noncomputable def mkStage (P:Params K)(k:Nat)(prev:Fin k→Stage K):Stage K where
 n:=P.n k
 w:=P.w k
 ell:=P.ell k
 a:=P.a k
 centers:=chooseCenter P k prev
 wpos:=P.wpos k
 ellpos:=P.ellpos k
 apos:=P.apos k
 inner:=by
   intro i c hi
   have h:=chooseCenter_some P k prev i c hi
   have hW:=P.wpos k
   have hE:=P.ellpos k
   unfold clean anchor cellLeft at h
   exact ⟨by grind,by grind⟩

structure StageAt (P:Params K)(k:Nat) where
 S:Stage K
 hn:S.n=P.n k
 hw:S.w=P.w k
 he:S.ell=P.ell k
 ha:S.a=P.a k

noncomputable def build (P:Params K)(k:Nat):StageAt P k:=
 let prev:Fin k→Stage K:=fun i=>(build P i.val).S
 ⟨mkStage P k prev,rfl,rfl,rfl,rfl⟩
termination_by k
decreasing_by exact i.isLt

noncomputable def prior (P:Params K)(k:Nat):Fin k→Stage K:=fun i=>(build P i.val).S

theorem build_eq (P:Params K)(k:Nat):
 (build P k).S=mkStage P k (prior P k):=by rw[build];rfl

theorem prior_width (P:Params K)(k:Nat)(i:Fin k):(prior P k i).w=P.w i.val:=(build P i.val).hw
theorem countable_stages (P:Params K)(k:Nat)(j:Fin (P.n k)):
 (∃c,(mkStage P k (prior P k)).centers j=some c∧clean P k j.val (prior P k) c)∨
 ((mkStage P k (prior P k)).centers j=none∧dense P k j.val (prior P k)):=by
 cases h:chooseCenter P k (prior P k) j with
 | none =>
   exact Or.inr ⟨h,chooseCenter_none P k (prior P k) (prior_width P k) j h⟩
 | some c =>
   exact Or.inl ⟨c,h,chooseCenter_some P k (prior P k) j c h⟩

noncomputable def stageValue (P:Params K)(k:Nat)(y:K):K:=value (build P k).S y
theorem stageValue_bounds (P:Params K)(k:Nat)(y:K):0≤stageValue P k y∧stageValue P k y≤P.a k:=by
 unfold stageValue
 rw[←(build P k).ha]
 exact value_bounds _ _
noncomputable def maxK (x y:K):K:=@ite K (x≤y) (Classical.propDecidable _) y x
theorem max_bounds (x y:K):x≤maxK x y∧y≤maxK x y:=by unfold maxK;split <;> grind
omit [Field K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem max_upper (x y c:K)(hx:x≤c)(hy:y≤c):maxK x y≤c:=by unfold maxK;split <;> grind
theorem max_mono (x y a b:K)(hx:x≤a)(hy:y≤b):maxK x y≤maxK a b:=by
 exact max_upper _ _ _ (Std.le_trans hx (max_bounds a b).1) (Std.le_trans hy (max_bounds a b).2)

noncomputable def partialTheta (P:Params K)(y:K):Nat→K
 | 0=>base y
 | k+1=>maxK (partialTheta P y k) (stageValue P k y)
theorem partialTheta_bounds (P:Params K)(y:K)(k:Nat):
 0≤partialTheta P y k∧partialTheta P y k≤1:=by
 induction k with
 | zero => exact base_bounds y
 | succ k ih =>
   rw[partialTheta]
   have h:=stageValue_bounds P k y
   have h1:=max_bounds (partialTheta P y k) (stageValue P k y)
   exact ⟨Std.le_trans ih.1 h1.1,max_upper _ _ _ ih.2 (Std.le_trans h.2 (P.amp_le k))⟩
theorem partialTheta_mono (P:Params K)(y:K)(i j:Nat)(h:i≤j):partialTheta P y i≤partialTheta P y j:=by
 induction j with
 | zero =>
   have he:i=0:=by omega
   subst i;grind
 | succ j ih =>
   by_cases he:i=j+1
   · subst i;grind
   · have h1:=ih (by omega)
     rw[partialTheta]
     exact Std.le_trans h1 (max_bounds _ _).1
theorem partialTheta_ge_base (P:Params K)(y:K)(k:Nat):base y≤partialTheta P y k:=
 partialTheta_mono P y 0 k (by omega)
theorem partialTheta_ge_stage (P:Params K)(y:K)(i k:Nat)(h:i<k):stageValue P i y≤partialTheta P y k:=by
 exact Std.le_trans (show stageValue P i y≤partialTheta P y (i+1) from (max_bounds _ _).2)
  (partialTheta_mono P y (i+1) k (by omega))
theorem partialTheta_upper (P:Params K)(y c:K)(hb:base y≤c)(k:Nat)
 (hs:∀i<k,stageValue P i y≤c):partialTheta P y k≤c:=by
 induction k with
 | zero => exact hb
 | succ k ih =>
   rw[partialTheta]
   exact max_upper _ _ _ (ih (fun i hi=>hs i (by omega))) (hs k (by omega))
def SupSeq (K:Type) [LE K]:Prop:=
 ∀f:Nat→K,(∃B:K,∀i,f i≤B)→∃s:K,(∀i,f i≤s)∧∀c,(∀i,f i≤c)→s≤c

noncomputable def Theta (P:Params K)(sup:SupSeq K)(y:K):K:=
 Classical.choose (sup (partialTheta P y) ⟨1,fun i=>(partialTheta_bounds P y i).2⟩)
theorem Theta_ge (P:Params K)(sup:SupSeq K)(y:K)(k:Nat):
 partialTheta P y k≤Theta P sup y:=
 (Classical.choose_spec (sup (partialTheta P y) ⟨1,fun i=>(partialTheta_bounds P y i).2⟩)).1 k
theorem Theta_le (P:Params K)(sup:SupSeq K)(y c:K)(h:∀i,partialTheta P y i≤c):
 Theta P sup y≤c:=
 (Classical.choose_spec (sup (partialTheta P y) ⟨1,fun i=>(partialTheta_bounds P y i).2⟩)).2 c h
theorem Theta_bounds (P:Params K)(sup:SupSeq K)(y:K):0≤Theta P sup y∧Theta P sup y≤1:=by
 exact ⟨Std.le_trans (partialTheta_bounds P y 0).1 (Theta_ge P sup y 0),
 Theta_le P sup y 1 (fun k=>(partialTheta_bounds P y k).2)⟩
theorem Theta_ge_stage (P:Params K)(sup:SupSeq K)(y:K)(k:Nat):stageValue P k y≤Theta P sup y:=
 Std.le_trans (partialTheta_ge_stage P y k (k+1) (by omega)) (Theta_ge P sup y (k+1))
theorem Theta_ge_base (P:Params K)(sup:SupSeq K)(y:K):base y≤Theta P sup y:=Theta_ge P sup y 0

theorem tail_bound (P:Params K)(sup:SupSeq K)(y:K)(k:Nat):
 0≤Theta P sup y-partialTheta P y k∧Theta P sup y-partialTheta P y k≤P.a k:=by
 have h:=Theta_ge P sup y k
 have hp:0≤partialTheta P y k:=(partialTheta_bounds P y k).1
 have hA:=P.apos k
 have hu:Theta P sup y≤maxK (partialTheta P y k) (P.a k):=by
   apply Theta_le
   intro j
   by_cases hj:j≤k
   · exact Std.le_trans (partialTheta_mono P y j k hj) (max_bounds _ _).1
   · apply partialTheta_upper
     · exact Std.le_trans (partialTheta_ge_base P y k) (max_bounds _ _).1
     · intro i hi
       by_cases hsmall:i<k
       · exact Std.le_trans (partialTheta_ge_stage P y i k hsmall) (max_bounds _ _).1
       · have hstage:stageValue P i y≤P.a k:=by
           by_cases he:i=k
           · subst i;exact (stageValue_bounds P k y).2
           · exact Std.le_trans (stageValue_bounds P i y).2 (P.descendA k i (by omega))
         exact Std.le_trans hstage (max_bounds _ _).2
 unfold maxK at hu
 split at hu <;> grind

theorem actual_clean_strip_bound (P:Params K)(sup:SupSeq K)(k:Nat)(j:Fin (P.n k))(c:K)
 (hc:(mkStage P k (prior P k)).centers j=some c)(y:K)
 (hy1:c-5*P.ell k/2≤y)(hy2:y≤c+5*P.ell k/2):
 Theta P sup y≤P.a k:=by
 have hclean:=chooseCenter_some P k (prior P k) j c hc
 obtain ⟨hb,hprev⟩:=hclean.2.2 y hy1 hy2
 have hth:=P.ampThreshold k
 apply Theta_le
 intro l
 apply partialTheta_upper
 · unfold threshold at hb;grind
 · intro i hi
   by_cases h:i<k
   · have hx:=hprev ⟨i,h⟩
     change stageValue P i y<threshold P k at hx
     unfold threshold at hx;grind
   · by_cases he:i=k
     · subst i;exact (stageValue_bounds P k y).2
     · exact Std.le_trans (stageValue_bounds P i y).2 (P.descendA k i (by omega))

theorem actual_plateau (P:Params K)(sup:SupSeq K)(k:Nat)(j:Fin (P.n k))(c y:K)
 (hc:(mkStage P k (prior P k)).centers j=some c)(hy:absK (y-c)≤P.ell k/4):
 P.a k≤Theta P sup y:=by
 have he:=P.ellpos k
 have hh:hit (mkStage P k (prior P k)) y c:=by
   refine ⟨j,hc,?_⟩
   change absK (y-c)<P.ell k/2
   grind
 have hv:=value_of_hit _ y c hh
 have hPlateau:=hat_plateau (P.a k) (P.ell k) c y he hy
 have hEq:stageValue P k y=P.a k:=by
   unfold stageValue;rw[build_eq,hv];exact hPlateau
 rw[←hEq];exact Theta_ge_stage P sup y k

theorem actual_dense_interval (P:Params K)(sup:SupSeq K)(k:Nat)(j:Fin (P.n k))
 (h:(mkStage P k (prior P k)).centers j=none):
 ∃x y:K,spacing P k/2≤y-x∧cellLeft P k j.val≤x∧y≤cellLeft P k j.val+P.w k∧
 ∀z,x≤z→z≤y→threshold P k≤Theta P sup z:=by
 obtain ⟨x,y,hgap,hx,hy,hHi⟩:=chooseCenter_none P k (prior P k) (prior_width P k) j h
 refine ⟨x,y,hgap,hx,hy,?_⟩
 intro z hz1 hz2
 rcases hHi z hz1 hz2 with hb|⟨i,hi⟩
 · exact Std.le_trans hb (Theta_ge_base P sup z)
 · exact Std.le_trans hi (Theta_ge_stage P sup z i.val)

theorem dense_capacity (P:Params K)(k:Nat)(x y:K)(hGap:spacing P k/4≤y-x):
 P.eta k*P.eta k*P.w k<threshold P k*threshold P k*(y-x):=by
 let b:K:=((k+2:Nat):K)
 have hb:0<b:=cast_pos (K:=K) (k+2) (by omega)
 have hb2:2≤b:=by
   have hh:=cast_le (K:=K) 2 (k+2) (by omega)
   have he:(2:Nat)=1+1:=rfl
   -- avoid numeral cast ambiguity
   change ((2:Nat):K)≤b at hh
   rw[he,Semiring.natCast_succ] at hh
   have h1:((1:Nat):K)=1:=by
     have he:(1:Nat)=0+1:=rfl
     rw[he,Semiring.natCast_succ,Semiring.natCast_zero];grind
   rw[h1] at hh;grind
 have hth:=threshold_pos P k
 have hη2:0<P.eta k*P.eta k:=OrderedRing.mul_pos (P.etaPos k) (P.etaPos k)
 have hmass:0<P.eta k*P.eta k*P.w k:=OrderedRing.mul_pos hη2 (P.wpos k)
 have hgap:=OrderedRing.mul_le_mul_of_nonneg_left hGap
     (show 0≤threshold P k*threshold P k from OrderedRing.mul_nonneg (by grind) (by grind))
 have heq:threshold P k*threshold P k*(spacing P k/4)=4*b*(P.eta k*P.eta k*P.w k):=by
   have hs:=spacing_eq P k
   change b*spacing P k=P.w k/4 at hs
   unfold threshold
   change (8*b*P.eta k)*(8*b*P.eta k)*(spacing P k/4)=_
   have h1:(8*b*P.eta k)*(8*b*P.eta k)*(spacing P k/4)=16*b*(P.eta k*P.eta k)*(b*spacing P k):=by grind
   rw[h1,hs];grind
 rw[heq] at hgap
 have hmul:=OrderedRing.mul_lt_mul_of_pos_right (show (1:K)<4*b by grind) hmass
 grind
theorem all_cells_capacity (P:Params K)(sup:SupSeq K)
 (hMass:∀k,P.a k*P.a k*P.ell k=4*P.eta k*P.eta k*P.w k)
 (k:Nat)(j:Fin (P.n k)):
 ∃x y a:K,cellLeft P k j.val<x∧x<y∧y<cellLeft P k j.val+P.w k∧0<a∧
 (∀z,x≤z→z≤y→a≤Theta P sup z)∧P.eta k*P.eta k*P.w k<a*a*(y-x):=by
 rcases countable_stages P k j with ⟨c,hc,hclean⟩|⟨hn,hd⟩
 · have hE:=P.ellpos k
   have hW:=P.wpos k
   let x:=c-P.ell k/4
   let y:=c+P.ell k/4
   refine ⟨x,y,P.a k,?_,?_,?_,P.apos k,?_,?_⟩
   · unfold x
     have hh:=hclean.1
     unfold anchor at hh
     grind
   · unfold x y;grind
   · unfold y
     have hh:=hclean.2.1
     unfold anchor at hh
     grind
   · intro z h1 h2
     apply actual_plateau P sup k j c z hc
     rw[abs_le_iff]
     dsimp [x,y] at h1 h2;grind
   · unfold x y
     have h:=hMass k
     have hη2:=OrderedRing.mul_pos (P.etaPos k) (P.etaPos k)
     have hmul:=OrderedRing.mul_pos hη2 hW
     grind
 · obtain ⟨x0,y0,hGap,hx,hy,hHi⟩:=actual_dense_interval P sup k j hn
   let x:=x0+(y0-x0)/4
   let y:=y0-(y0-x0)/4
   have hs:=spacing_pos P k
   refine ⟨x,y,threshold P k,?_,?_,?_,threshold_pos P k,?_,?_⟩
   · unfold x;grind
   · unfold x y;grind
   · unfold y;grind
   · intro z hxz hzy
     apply hHi z <;> dsimp [x,y] at * <;> grind
   · apply dense_capacity P k x y
     unfold x y;grind

theorem abs_diff_bound (x y:K):absK x-absK y≤absK (x-y):=by
 unfold absK
 split <;> split <;> split <;> grind
theorem clip_order_lip (x y:K)(h:y≤x):clip x-clip y≤x-y:=by
 unfold clip
 by_cases hx:x≤0
 · rw[if_pos hx,if_pos (show y≤0 by grind)];grind
 · rw[if_neg hx]
   by_cases hy:y≤0
   · rw[if_pos hy]
     split <;> grind
   · rw[if_neg hy]
     by_cases h1:1≤y
     · rw[if_pos h1,if_pos (show 1≤x by grind)];grind
     · rw[if_neg h1]
       split <;> grind
theorem clip_diff_bound (x y:K):clip x-clip y≤absK (x-y):=by
 by_cases h:y≤x
 · have h1:=clip_order_lip x y h
   unfold absK;rw[if_pos (by grind : 0≤x-y)];exact h1
 · have h1:=clip_mono x y (by grind)
   have h2:=abs_nonneg (x-y)
   grind
theorem hat_diff_bound (a ell c x y:K)(ha:0≤a)(he:0<ell):
 hat a ell c x-hat a ell c y≤a∧
 hat a ell c x-hat a ell c y≤4*a/ell*absK (x-y):=by
 have hx:=hat_bounds a ell c x ha
 have hy:=hat_bounds a ell c y ha
 constructor
 · grind
 let X:=2-4*(absK (x-c)/ell)
 let Y:=2-4*(absK (y-c)/ell)
 have hI:0<ell⁻¹:=Field.IsOrdered.inv_pos_iff.mpr he
 have hAbs1:=abs_diff_bound (x-c) (y-c)
 have hAbs2:=abs_diff_bound (y-c) (x-c)
 have hA1:(x-c)-(y-c)=x-y:=by grind
 have hA2:(y-c)-(x-c)=-(x-y):=by grind
 have hsym:absK (-(x-y))=absK (x-y):=by unfold absK;split <;> split <;> grind
 rw[hA1] at hAbs1
 rw[hA2,hsym] at hAbs2
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hAbs1 (show 0≤4*ell⁻¹ by grind)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right hAbs2 (show 0≤4*ell⁻¹ by grind)
 have h3:absK (X-Y)≤(4*ell⁻¹)*absK (x-y):=by
   rw[abs_le_iff]
   dsimp[X,Y]
   grind
 have h4:=clip_diff_bound X Y
 have h5:=Std.le_trans h4 h3
 have h6:=OrderedRing.mul_le_mul_of_nonneg_left h5 ha
 change a*clip X-a*clip Y≤_
 grind

theorem value_ge_hat (S:Stage K)(i:Fin S.n)(c y:K)(hi:S.centers i=some c):
 hat S.a S.ell c y≤value S y:=by
 by_cases h:absK (y-c)<S.ell/2
 · rw[value_of_hit S y c ⟨i,hi,h⟩];grind
 · rw[hat_zero _ _ _ _ S.ellpos (by grind)]
   exact (value_bounds S y).1
theorem stage_diff_bound (S:Stage K)(x y:K):
 value S x-value S y≤S.a∧
 value S x-value S y≤4*S.a/S.ell*absK (x-y):=by
 have hA:=value_bounds S x
 have hB:=value_bounds S y
 have hI:0<S.ell⁻¹:=Field.IsOrdered.inv_pos_iff.mpr S.ellpos
 have hC:=OrderedRing.mul_nonneg (show 0≤4*S.a/S.ell by
      have h:=OrderedRing.mul_pos (show (0:K)<4 by grind) S.apos
      have h2:=OrderedRing.mul_pos h hI
      grind) (abs_nonneg (x-y))
 constructor
 · grind
 by_cases hx:0<value S x
 · obtain ⟨c,hhit,_⟩:=value_high_hits S x (value S x) hx (by grind)
   have hv:=value_of_hit S x c hhit
   obtain ⟨i,hi,_⟩:=hhit
   have hY:=value_ge_hat S i c y hi
   have hhat:=hat_diff_bound S.a S.ell c x y (by have:=S.apos;grind) S.ellpos
   grind
 · grind

def PowerData (pow:K→K):Prop:=
 (∀x,0≤x→0≤pow x)∧pow 0=0∧pow 1=1∧
 (∀x y,0≤x→x≤y→pow x≤pow y)∧
 (∀x y,0≤x→0≤y→pow (x*y)=pow x*pow y)∧
 (∀x,0≤x→x≤1→x≤pow x)
theorem min_linear_holder (pow:K→K)(hP:PowerData pow)(v a b d C:K)
 (ha:0≤a)(hb:0≤b)(hd:0≤d)(hV:v≤a∧v≤a*b*d)
 (hC:a*pow b≤C):
 v≤C*pow d:=by
 have hbd:=OrderedRing.mul_nonneg hb hd
 have hpd:=hP.1 d hd
 have hmul:=hP.2.2.2.2.1 b d hb hd
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hC hpd
 by_cases h:b*d≤1
 · have h2:=hP.2.2.2.2.2 (b*d) hbd h
   rw[hmul] at h2
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left h2 ha
   grind
 · have h2:=hP.2.2.2.1 1 (b*d) (by grind) (by grind)
   rw[hP.2.2.1,hmul] at h2
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left h2 ha
   grind

theorem stage_holder (S:Stage K)(pow:K→K)(hP:PowerData pow)(C:K)
 (hC:S.a*pow (4/S.ell)≤C)(x y:K):
 value S x-value S y≤C*pow (absK (x-y)):=by
 have hD:=stage_diff_bound S x y
 have hI:0<S.ell⁻¹:=Field.IsOrdered.inv_pos_iff.mpr S.ellpos
 have hB:0≤4/S.ell:=by have:=OrderedRing.mul_pos (show (0:K)<4 by grind) hI;grind
 apply min_linear_holder pow hP _ S.a (4/S.ell) (absK (x-y)) C (by have:=S.apos;grind) hB (abs_nonneg _) _ hC
 exact ⟨hD.1,by grind⟩
theorem base_holder (pow:K→K)(hP:PowerData pow)(C:K)(hC:pow 8≤C)(x y:K):
 base x-base y≤C*pow (absK (x-y)):=by
 have hX:=base_bounds x
 have hY:=base_bounds y
 have hD:=clip_diff_bound (2-8*x) (2-8*y)
 have hE:absK ((2-8*x)-(2-8*y))=8*absK (x-y):=by
   unfold absK;split <;> split <;> grind
 rw[hE] at hD
 apply min_linear_holder pow hP _ 1 8 (absK (x-y)) C (by grind) (by grind) (abs_nonneg _) _ (by grind)
 unfold base at *
 exact ⟨by grind,by grind⟩

theorem max_diff (x y a b c:K)(hx:x-y≤c)(ha:a-b≤c):
 maxK x a-maxK y b≤c:=by
 have h1: x≤maxK y b+c:=by have:=(max_bounds y b).1;grind
 have h2: a≤maxK y b+c:=by have:=(max_bounds y b).2;grind
 have h:=max_upper x a _ h1 h2
 grind
theorem partial_holder (P:Params K)(pow:K→K)(hP:PowerData pow)(C:K)
 (hBase:pow 8≤C)(hStage:∀k,P.a k*pow (4/P.ell k)≤C)(x y:K)(k:Nat):
 partialTheta P x k-partialTheta P y k≤C*pow (absK (x-y)):=by
 induction k with
 | zero => exact base_holder pow hP C hBase x y
 | succ k ih =>
   have hs:=stage_holder (build P k).S pow hP C (by rw[(build P k).ha,(build P k).he];exact hStage k) x y
   rw[partialTheta,partialTheta]
   exact max_diff _ _ _ _ _ ih hs
theorem density_holder (P:Params K)(sup:SupSeq K)(pow:K→K)(hP:PowerData pow)(C:K)
 (hBase:pow 8≤C)(hStage:∀k,P.a k*pow (4/P.ell k)≤C)(x y:K):
 Theta P sup x-Theta P sup y≤C*pow (absK (x-y)):=by
 have h:Theta P sup x≤Theta P sup y+C*pow (absK (x-y)):=by
   apply Theta_le
   intro k
   have h1:=partial_holder P pow hP C hBase hStage x y k
   have h2:=Theta_ge P sup y k
   grind
 grind

theorem uniform_truncation (P:Params K)(sup:SupSeq K)
 (hDecay:∀e:K,0<e→∃N:Nat,∀k≥N,P.a k<e):
 ∀e:K,0<e→∃N:Nat,∀k≥N,∀y,absK (Theta P sup y-partialTheta P y k)<e:=by
 intro e he
 obtain ⟨N,hN⟩:=hDecay e he
 refine ⟨N,?_⟩
 intro k hk y
 have h:=tail_bound P sup y k
 have ha:=hN k hk
 unfold absK
 rw[if_pos h.1]
 grind
end LayeredPeeling







#print axioms LayeredPeeling.cell_pick
#print axioms LayeredPeeling.countable_stages
#print axioms LayeredPeeling.actual_clean_strip_bound
#print axioms LayeredPeeling.all_cells_capacity
#print axioms LayeredPeeling.density_holder
#print axioms LayeredPeeling.uniform_truncation

