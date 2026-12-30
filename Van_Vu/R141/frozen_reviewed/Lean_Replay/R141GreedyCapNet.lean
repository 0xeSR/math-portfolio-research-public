import R141WetUpperVolume
import R141CapNet
namespace R141GreedyCapPacking
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def unionList {I X:Type}(D:I→X→Prop):List I→X→Prop
 |[],_=>False
 |i::l,x=>D i x∨unionList D l x
def DisjointList {I X:Type}(D:I→X→Prop):List I→Prop
 |[]=>True
 |i::l=>(∀x,D i x→¬unionList D l x)∧DisjointList D l
theorem unionList_mem {I X:Type}(D:I→X→Prop)(l:List I)(x:X):
 unionList D l x↔∃i,i∈l∧D i x:=by
 induction l with
 |nil=>simp[unionList]
 |cons i l ih=>
   constructor
   · intro h
     rcases h with h|h
     · exact ⟨i,List.mem_cons.mpr (Or.inl rfl),h⟩
     · obtain ⟨j,hj,hD⟩:=ih.mp h
       exact ⟨j,List.mem_cons.mpr (Or.inr hj),hD⟩
   · rintro ⟨j,hj,hD⟩
     rcases List.mem_cons.mp hj with hj|hj
     · subst j;exact Or.inl hD
     · exact Or.inr (ih.mpr ⟨j,hj,hD⟩)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem affine_empty_valid {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hv:M.valid A):
 M.valid (fun _=>False)∧M.vol (fun _=>False)=0:=by
 have h:=M.diff_valid A A hv hv
 have he:(fun x=>A x∧¬A x)=(fun _=>False):=by funext x;apply propext;grind
 rw[he] at h
 have hV:=M.diff A A hv hv (fun _ h=>h)
 rw[he] at hV
 exact ⟨h,by grind⟩
theorem disjoint_union_volume {d:Nat}(M:AffineVolumeModel d K)(A B:V (K:=K) d→Prop)(ha:M.valid A)(hb:M.valid B)
 (hDis:∀x,A x→¬B x):
 M.vol (fun x=>A x∨B x)=M.vol A+M.vol B:=by
 have hU:=M.union_valid A B ha hb
 have h:=M.diff (fun x=>A x∨B x) A hU ha (fun x hx=>Or.inl hx)
 have he:(fun x=>(A x∨B x)∧¬A x)=B:=by
   funext x;apply propext;constructor
   · rintro ⟨h|h,hn⟩
     · exact False.elim (hn h)
     · exact h
   · intro h
     exact ⟨Or.inr h,fun ha'=>hDis x ha' h⟩
 rw[he] at h;grind
theorem unionList_volume_lower {d:Nat}{I:Type}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hv:M.valid A)
 (D:I→V (K:=K) d→Prop)(hD:∀i,M.valid (D i))(l0:K)(hl:∀i,l0≤M.vol (D i))(l:List I)(hDis:DisjointList D l):
 M.valid (unionList D l)∧(l.length:K)*l0≤M.vol (unionList D l):=by
 induction l with
 |nil=>
   obtain ⟨h0,hV⟩:=affine_empty_valid M A hv
   exact ⟨h0,by change ((0:Nat):K)*l0≤M.vol (fun _=>False);rw[hV];grind⟩
 |cons i l ih=>
   obtain ⟨hV,hL⟩:=ih hDis.2
   have hU:=M.union_valid (D i) (unionList D l) (hD i) hV
   have hVol:=disjoint_union_volume M (D i) (unionList D l) (hD i) hV hDis.1
   refine ⟨hU,?_⟩
   change ((l.length+1:Nat):K)*l0≤M.vol (fun x=>D i x∨unionList D l x)
   rw[hVol]
   have hh:=hl i
   grind
theorem maximal_bounded_nat (P:Nat→Prop)(h0:P 0)(N:Nat)(hBound:∀n,P n→n≤N):
 ∃n,P n∧∀m,P m→m≤n:=by
 classical
 induction N with
 |zero=>exact ⟨0,h0,hBound⟩
 |succ N ih=>
   by_cases h:P (N+1)
   · exact ⟨N+1,h,hBound⟩
   · apply ih
     intro n hn
     have hh:=hBound n hn
     by_cases he:n=N+1
     · subst n;exact False.elim (h hn)
     · omega
theorem finite_greedy_packing {d:Nat}{I:Type}(sup:SupExists (K:=K))(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hv:M.valid A)
 (D:I→V (K:=K) d→Prop)(hD:∀i,M.valid (D i))(hSub:∀i x,D i x→A x)(l0:K)(hl0:0<l0)(hl:∀i,l0≤M.vol (D i)):
 ∃l:List I,DisjointList D l∧(l.length:K)*l0≤M.vol A∧
 ∀i,∃j,j∈l∧∃x,D i x∧D j x:=by
 classical
 let P:=fun n:Nat=>∃l:List I,l.length=n∧DisjointList D l
 have h0:P 0:=⟨[],rfl,trivial⟩
 have hL:∀l:List I,DisjointList D l→(l.length:K)*l0≤M.vol A:=by
   intro l h
   obtain ⟨hV,hL⟩:=unionList_volume_lower M A hv D hD l0 hl l h
   have hU:∀x,unionList D l x→A x:=by
     intro x hx
     obtain ⟨i,_,hi⟩:=(unionList_mem D l x).mp hx
     exact hSub i x hi
   exact Std.le_trans hL (M.mono _ A hV hv hU)
 obtain ⟨N,hN⟩:=arch_from_sup sup (M.vol A/l0)
 have hBound:∀n,P n→n≤N:=by
   intro n hn
   obtain ⟨l,hn,h⟩:=hn
   have hLL:=hL l h
   rw[hn] at hLL
   by_cases hnn:n≤N
   · exact hnn
   · have hNat:=nat_le (K:=K) (show N≤n by omega)
     have hMul:=OrderedRing.mul_le_mul_of_nonneg_right hNat (Std.le_of_lt hl0)
     have hX:=OrderedRing.mul_lt_mul_of_pos_right hN hl0
     have hc:=Field.mul_inv_cancel (show l0≠0 by grind)
     have he:(M.vol A/l0)*l0=M.vol A:=by calc
       _=M.vol A*(l0*l0⁻¹):=by grind
       _=_:=by rw[hc];grind
     rw[he] at hX
     grind
 obtain ⟨n,hn,hMax⟩:=maximal_bounded_nat P h0 N hBound
 obtain ⟨l,hlN,hDis⟩:=hn
 refine ⟨l,hDis,hL l hDis,?_⟩
 intro i
 by_cases h:∃j,j∈l∧∃x,D i x∧D j x
 · exact h
 · exfalso
   have hNew:DisjointList D (i::l):=by
     refine ⟨?_,hDis⟩
     intro x hi hx
     obtain ⟨j,hj,hJ⟩:=(unionList_mem D l x).mp hx
     exact h ⟨j,hj,x,hi,hJ⟩
   have hP:P (n+1):=⟨i::l,by simp[hlN],hNew⟩
   have hcontr:=hMax (n+1) hP
   omega
end R141GreedyCapPacking
#print axioms R141GreedyCapPacking.finite_greedy_packing
namespace R141GreedyCapPacking
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def CapHeight {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(a:A)(h:K)(x:V (K:=K) d):Prop:=
 Body normal off x∧height (normal a) (off a) x≤h
def HalfShape {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(g:V (K:=K) d):V (K:=K) d→Prop:=
 TransSet g (DilSet (2:K)⁻¹ (Shape normal off g))
theorem half_shape_subset {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(g:V (K:=K) d)(hg:Body normal off g):
 ∀x,HalfShape normal off g x→Body normal off x:=by
 intro x hx
 obtain ⟨v,⟨u,hu,rfl⟩,rfl⟩:=hx
 have h1:Body normal off (add g u):=(shape_actual_symmetry normal off g u).1 hu |>.1
 have h2:=body_convex normal off (add g u) g (2:K)⁻¹
    (Field.IsOrdered.inv_nonneg_iff.mpr (by grind)) (by have hc:=Field.mul_inv_cancel (show (2:K)≠0 by grind);grind) h1 hg
 have he:mix (2:K)⁻¹ (add g u) g=add g (scale (2:K)⁻¹ u):=by
   funext i;unfold mix add scale;grind
 rwa[he] at h2
theorem cap_net_selected {A I:Type}{d:Nat}(sup:SupExists (K:=K))(M:AffineVolumeModel d K)
 (normal:A→V (K:=K) d)(off:A→K)(hBody:M.valid (Body normal off))
 (a:I→A)(h:I→K)(g:I→V (K:=K) d)(p:I→V (K:=K) d)
 (r s l0:K)(hr:0≤r)(hl0:0<l0)(_hs:0≤s)
 (hCenter:∀i,CapHeight normal off (a i) (h i) (g i))
 (hOutline:∀i y,CapHeight normal off (a i) (h i) y→Outlined normal off (g i) r y)
 (hHalfValid:∀i,M.valid (HalfShape normal off (g i)))
 (hHalfVol:∀i,l0≤M.vol (HalfShape normal off (g i)))
 (hCapVol:∀i,M.vol (CapHeight normal off (a i) (h i))≤s)
 (hSupport:∀i,Body normal off (p i)∧height (normal (a i)) (off (a i)) (p i)=0):
 ∃l:List I,DisjointList (fun i=>HalfShape normal off (g i)) l∧(l.length:K)*l0≤M.vol (Body normal off)∧
 (∀i,∃j,j∈l∧∀y,CapHeight normal off (a i) (h i) y→CapHeight normal off (a j) ((3*r+3)*h j) y)∧
 (∀j,j∈l→M.vol (CapHeight normal off (a j) ((3*r+3)*h j))≤power (3*r+3) d*s):=by
 obtain ⟨l,hDis,hL,hCover⟩:=finite_greedy_packing sup M (Body normal off) hBody (fun i=>HalfShape normal off (g i)) hHalfValid
    (fun i=>half_shape_subset normal off (g i) (hCenter i).1) l0 hl0 hHalfVol
 refine ⟨l,hDis,hL,?_,?_⟩
 · intro i
   obtain ⟨j,hj,x,hXi,hXj⟩:=hCover i
   obtain ⟨v,⟨u,hu,rfl⟩,hx⟩:=hXi
   obtain ⟨w,⟨z,hz,rfl⟩,hx'⟩:=hXj
   have he:add (g i) (scale (2:K)⁻¹ u)=add (g j) (scale (2:K)⁻¹ z):=hx.symm.trans hx'
   refine ⟨j,hj,?_⟩
   intro y hy
   exact ⟨hy.1,cap_cover_from_intersection normal off (g i) (g j) u z y (hCenter i).1 (hCenter j).1 hu hz he r hr
      (hOutline i y hy) (a j) (h j) (hCenter j).2⟩
 · intro j hj
   let u:=normal (a j)
   let b:=off (a j)
   let lam:=3*r+3
   have hLam:1≤lam:=by unfold lam;grind
   have hp:=hSupport j
   have hpDot:dot u (p j)= -b:=by
     have hh:=hp.2
     unfold height u b at *
     grind
   have he:CapHeight normal off (a j) (h j)=Capped (Body normal off) u (h j-b):=by
     funext x;apply propext;unfold CapHeight Capped height u b;grind
   have he2:CapHeight normal off (a j) (lam*h j)=Capped (Body normal off) u (dot u (p j)+lam*((h j-b)-dot u (p j))):=by
     rw[hpDot]
     funext x;apply propext;unfold CapHeight Capped height u b;grind
   have hV:=cap_enlargement_volume M (Body normal off) (body_convex normal off) hBody (p j) u hp.1 (h j-b) lam hLam
   rw[←he,←he2] at hV
   have hP:0≤power lam d:=Std.le_of_lt (power_positive lam (by grind) d)
   have hMul:=OrderedRing.mul_le_mul_of_nonneg_left (hCapVol j) hP
   change M.vol (CapHeight normal off (a j) (lam*h j))≤power lam d*s
   grind
end R141GreedyCapPacking
#print axioms R141GreedyCapPacking.cap_net_selected

