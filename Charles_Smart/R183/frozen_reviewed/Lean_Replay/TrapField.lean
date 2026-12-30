import TrapRetention
namespace TrapField
open Lean.Grind LinearTraps TrapRetention
variable {K X:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
noncomputable local instance (p:Prop):Decidable p:=Classical.propDecidable p
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mixed_rad (n:Nat)(u v:Nat→K)(a b:K)(hu:sumN n (fun i=>u i*u i)=1):
 rad n (proj v a b) u=a+b*sq (sumN n (fun i=>u i*v i)):=by
 unfold rad sq
 let D:=sumN n (fun i=>u i*v i)
 have hrow:∀i,i<n→sumN n (fun j=>proj v a b i j*u i*u j)=a*(u i*u i)+b*(u i*v i)*D:=by
   intro i hi
   have h:∀j,j<n→proj v a b i j*u i*u j=(if j=i then a*(u i*u i) else 0)+(b*(u i*v i))*(u j*v j):=by
     intro j hj
     unfold proj
     by_cases hij:i=j
     · subst j;simp;grind
     · rw[if_neg hij,if_neg (Ne.symm hij)];grind
   rw[sum_congr _ _ _ h,sum_add,sum_single _ i _ hi,sum_scale]
 rw[sum_congr _ _ _ hrow,sum_add,sum_scale,hu]
 have hh:∀i,i<n→b*(u i*v i)*D=(b*D)*(u i*v i):=by intros;grind
 rw[sum_congr _ _ _ hh,sum_scale]
 unfold D
 grind
theorem square_nonneg (a:K):0≤sq a:=by
 unfold sq
 by_cases ha:0≤a
 · exact OrderedRing.mul_nonneg ha ha
 · have h:=OrderedRing.mul_nonneg (show 0≤-a by grind) (show 0≤-a by grind)
   grind
theorem mixed_lower (n:Nat)(u v:Nat→K)(α β:K)
 (hu:sumN n (fun i=>u i*u i)=1)(h:β≤α):
 β≤rad n (proj v β (α-β)) u:=by
 rw[mixed_rad _ _ _ _ _ hu]
 have hh:=OrderedRing.mul_nonneg (show 0≤α-β by grind) (square_nonneg (sumN n (fun i=>u i*v i)))
 grind
noncomputable def blend (r:K):K:=if r≤2 then 0 else if r≤3 then r-2 else 1
theorem blend_bounds (r:K):0≤blend r∧blend r≤1∧(blend r=0∨2≤r):=by
 unfold blend;split <;> (try split) <;> grind
noncomputable def eigenA (b R r:K):K:=
 if r≤R then (1-blend r)*b+blend r else 1
noncomputable def eigenB (a b R r:K):K:=
 if r≤R then (1-blend r)*b+blend r*a else a+(1-a)*(r-R)/R
theorem convex_bounds (a b t:K)(_ha:0≤a)(hb:a≤b)(ht:0≤t)(ht1:t≤1):
 a≤(1-t)*a+t*b∧(1-t)*a+t*b≤b:=by
 have h1:=OrderedRing.mul_nonneg (show 0≤b-a by grind) ht
 have h2:=OrderedRing.mul_nonneg (show 0≤b-a by grind) (show 0≤1-t by grind)
 grind
theorem eigen_bounds (a b R r:K)(hb:0<b)(hab:b≤a)(ha:a≤1)(hR:0<R)(_hr:0≤r)(hrR:r≤2*R):
 b≤eigenB a b R r∧eigenB a b R r≤eigenA b R r∧eigenA b R r≤1:=by
 unfold eigenA eigenB
 by_cases h:r≤R
 · rw[if_pos h,if_pos h]
   have ht:=blend_bounds r
   have h1:=convex_bounds b a (blend r) (by grind) hab ht.1 ht.2.1
   have h2:=convex_bounds b 1 (blend r) (by grind) (by grind) ht.1 ht.2.1
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left ha ht.1
   grind
 · rw[if_neg h,if_neg h]
   have hi:0<R⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hR
   have hCan:R*R⁻¹=1:=Field.mul_inv_cancel (by grind)
   have hT0:0≤(r-R)/R:=div_nonneg _ _ (by grind) hR
   have hT1:(r-R)/R≤1:=by
     have hh:=OrderedRing.mul_le_mul_of_nonneg_right (show r-R≤R by grind) (show 0≤R⁻¹ by grind)
     grind
   have hT:=convex_bounds a 1 ((r-R)/R) (by grind) ha hT0 hT1
   have he:a+(1-a)*(r-R)/R=(1-(r-R)/R)*a+(r-R)/R:=by grind
   rw[he]
   grind
theorem outer_radial (b R r:K)(hr:3≤r):eigenA b R r=1:=by
 unfold eigenA
 split
 · have he:blend r=1:=by unfold blend;split <;> (try split) <;> grind
   rw[he];grind
 · rfl
theorem trace_le_dim (n:Nat)(u:Nat→K)(α β:K)(hu:sumN n (fun i=>u i*u i)=1)
 (hN:1≤(n:K))(hα:α≤1)(hβ:β≤α):
 trace n (proj u β (α-β))≤(n:K):=by
 rw[projection_trace _ _ _ _ hu]
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left (show β≤1 by grind) (show 0≤(n:K)-1 by grind)
 grind
structure FieldData (K X:Type)[Field K][LE K][LT K] where
 geom:MetricData K X
 dim:Nat
 e:X→X→Nat→K
 unit:∀x y,sumN dim (fun i=>e x y i*e x y i)=1
 R:Nat→K
 a:Nat→K
 b:Nat→K
 Rpos:∀k,0<R k
 bpos:∀k,0<b k
 ab:∀k,b k≤a k
 a1:∀k,a k≤1
def inBall (F:FieldData K X)(P:Configuration X)(x:X)(i:Nat):Prop:=
 retained F.geom F.R P i∧F.geom.dist (P.center i) x≤2*F.R (P.level i)
theorem ball_unique (F:FieldData K X)(P:Configuration X)(x:X)(i j:Nat)
 (hi:inBall F P x i)(hj:inBall F P x j):i=j:=by
 by_cases h:i=j
 · exact h
 · exfalso
   have hh:=ball_disjoint F.geom F.R P i j hi.1 hj.1 h x hi.2
   exact Std.lt_irrefl (Std.lt_of_lt_of_le hh hj.2)
noncomputable def coefficientAt (F:FieldData K X)(P:Configuration X)(i:Nat)(x:X):Nat→Nat→K:=
 let k:=P.level i
 let r:=F.geom.dist (P.center i) x
 proj (F.e (P.center i) x) (eigenB (F.a k) (F.b k) (F.R k) r)
 (eigenA (F.b k) (F.R k) r-eigenB (F.a k) (F.b k) (F.R k) r)
noncomputable def field (F:FieldData K X)(P:Configuration X)(x:X):Nat→Nat→K:=
 if h:∃i,inBall F P x i then coefficientAt F P (Classical.choose h) x
 else proj (F.e x x) 1 0
theorem field_on (F:FieldData K X)(P:Configuration X)(i:Nat)(x:X)(hi:inBall F P x i):
 field F P x=coefficientAt F P i x:=by
 unfold field
 rw[dif_pos (show ∃i,inBall F P x i from ⟨i,hi⟩)]
 congr 1
 exact ball_unique F P x _ _ (Classical.choose_spec (show ∃i,inBall F P x i from ⟨i,hi⟩)) hi
theorem field_trace (F:FieldData K X)(P:Configuration X)(x:X)(hd:1≤(F.dim:K)):
 trace F.dim (field F P x)≤(F.dim:K):=by
 by_cases h:∃i,inBall F P x i
 · obtain ⟨i,hi⟩:=h
   rw[field_on F P i x hi]
   unfold coefficientAt
   dsimp
   apply trace_le_dim _ _ _ _ (F.unit _ _) hd
   · exact (eigen_bounds _ _ _ _ (F.bpos _) (F.ab _) (F.a1 _) (F.Rpos _) (F.geom.normNonneg _ _) hi.2).2.2
   · exact (eigen_bounds _ _ _ _ (F.bpos _) (F.ab _) (F.a1 _) (F.Rpos _) (F.geom.normNonneg _ _) hi.2).2.1
 · unfold field
   rw[dif_neg h,projection_trace _ _ _ _ (F.unit _ _)]
   grind
theorem isolated_annulus_rad (F:FieldData K X)(P:Configuration X)(o:X)(i k:Nat)(L β:K)(x:X)
 (_hik:P.level i=k)(_hi:retained F.geom F.R P i)
 (hIso:∀j,P.active j→j≠i→k≤P.level j→4*L+2*F.R (P.level j)<F.geom.dist o (P.center j))
 (hInner:3≤F.geom.dist (P.center i) x)(hDom:F.geom.dist o x<4*L)
 (hβ:β≤1)(hLower:∀j,j<k→β≤F.b j):
 rad F.dim (field F P x) (F.e (P.center i) x)=1∨β≤rad F.dim (field F P x) (F.e (P.center i) x):=by
 by_cases hI:inBall F P x i
 · left
   rw[field_on F P i x hI]
   unfold coefficientAt
   dsimp
   rw[projection_rad _ _ _ _ (F.unit _ _),outer_radial _ _ _ hInner]
   grind
 · right
   by_cases h:∃j,inBall F P x j
   · obtain ⟨j,hj⟩:=h
     have hne:j≠i:=by intro he;subst j;exact hI hj
     have hlev:P.level j<k:=by
       by_cases he:P.level j<k
       · exact he
       · have hH:=hIso j hj.1.1 hne (by omega)
         have hT:=F.geom.tri o x (P.center j)
         rw[F.geom.sym x (P.center j)] at hT
         have hB:=hj.2
         grind
     rw[field_on F P j x hj]
     unfold coefficientAt
     dsimp
     have hb:=eigen_bounds (F.a (P.level j)) (F.b (P.level j)) (F.R (P.level j)) (F.geom.dist (P.center j) x) (F.bpos _) (F.ab _) (F.a1 _) (F.Rpos _) (F.geom.normNonneg _ _) hj.2
     have hm:=mixed_lower F.dim (F.e (P.center i) x) (F.e (P.center j) x) _ _ (F.unit _ _) hb.2.1
     exact Std.le_trans (hLower _ hlev) (Std.le_trans hb.1 hm)
   · unfold field
     rw[dif_neg h,mixed_rad _ _ _ _ _ (F.unit _ _)]
     grind
end TrapField
#print axioms TrapField.field_on
#print axioms TrapField.field_trace
#print axioms TrapField.isolated_annulus_rad

