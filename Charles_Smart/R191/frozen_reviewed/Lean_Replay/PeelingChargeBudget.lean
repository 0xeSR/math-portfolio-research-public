import LayeredPeeling
import PeelingFastScan
namespace PeelingChargeBudget
open Lean.Grind
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem mul_cancel_le (a b c:K)(hc:0<c)(h:a*c≤b*c):a≤b:=by
 by_cases ha:a≤b
 · exact ha
 · have hn:=OrderedRing.mul_lt_mul_of_pos_right (show b<a by grind) hc
   grind

def cube (a:K):K:=a*a*a
theorem cube_mono (a b:K)(ha:0≤a)(hab:a≤b):cube a≤cube b:=by
 have hb:0≤b:=by grind
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hab ha
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hab hb
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right (show a*a≤b*b by grind) ha
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left hab (OrderedRing.mul_nonneg hb hb)
 unfold cube
 grind
theorem cube_reflect (a b:K)(hb:0≤b)(h:cube a≤cube b):a≤b:=by
 by_cases he:a≤b
 · exact he
 · have ha:0<a:=by grind
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show b≤a by grind) hb
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show b≤a by grind) (show 0≤a by grind)
   have hs:b*b≤a*a:=by grind
   have h3:=OrderedRing.mul_lt_mul_of_pos_left (show b<a by grind) (OrderedRing.mul_pos ha ha)
   have h4:=OrderedRing.mul_le_mul_of_nonneg_right hs hb
   unfold cube at h
   grind

-- exact all-scale cost cap, with q=2^(-k-5), R=eta0^(2/3).
-- q/8 cubed = 2^(-3k-24); all cube-root assumptions are exact.
theorem scale_cost_cap (N a ell eta eta0 b q R:K)
 (_hN:0<N)(ha:0<a)(_hell:0≤ell)(_hη:0≤eta)(hη0:0≤eta0)(_hb:0≤b)(hq:0≤q)(hR:0≤R)
 (hwidth:a*a*N*ell=4*eta*eta)
 (hroot:cube b=a*a*ell*ell)(hRroot:cube R=eta0*eta0)
 (hcount:N*eta*eta*eta*eta≤cube (q/8)*eta0*eta0*a*a):
 3*N*b≤q*R:=by
 have ha2:0<a*a:=OrderedRing.mul_pos ha ha
 have hqR:0≤q*R:=OrderedRing.mul_nonneg hq hR
 apply cube_reflect _ _ hqR
 unfold cube at *
 have hA:((3*N*b)*(3*N*b)*(3*N*b))*(a*a)=432*N*eta*eta*eta*eta:=by
   grind
 have hB:((q*R)*(q*R)*(q*R))*(a*a)=q*q*q*eta0*eta0*a*a:=by grind
 have hm:=OrderedRing.mul_le_mul_of_nonneg_left hcount (show (0:K)≤432 by grind)
 have hp:0≤q*q*q*eta0*eta0*a*a:=by
   apply OrderedRing.mul_nonneg
   · apply OrderedRing.mul_nonneg
     · apply OrderedRing.mul_nonneg
       · apply OrderedRing.mul_nonneg
         · exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hq hq) hq
         · exact hη0
       · exact hη0
     · exact (show 0≤a by grind)
   · exact (show 0≤a by grind)
 have hnum:432*((q/8)*(q/8)*(q/8)*eta0*eta0*a*a)≤q*q*q*eta0*eta0*a*a:=by
   have hmul:=OrderedRing.mul_le_mul_of_nonneg_right (show (432:K)/512≤1 by grind) hp
   grind
 apply mul_cancel_le _ _ _ ha2
 rw[hA,hB]
 have hc:=Std.le_trans hm hnum
 grind

open LayeredPeeling PeelingFastScan
local instance : NatCast K := Semiring.natCast
noncomputable def mkStrip (P:Params K)(k:Nat)(c B:K)(hB:0≤B):Strip K:=
 ⟨c-P.ell k/2,c+P.ell k/2,3*B,by have:=P.ellpos k;grind,
  OrderedRing.mul_nonneg (by grind) hB⟩
noncomputable def stageStrips (P:Params K)(k:Nat)(B:K)(hB:0≤B):List (Strip K):=
 (List.ofFn (fun j:Fin (P.n k)=>(mkStage P k (prior P k)).centers j)).filterMap
   (fun o=>o.map (fun c=>mkStrip P k c B hB))
theorem stageStrip_mem (P:Params K)(k:Nat)(B:K)(hB:0≤B)(s:Strip K):
 s∈stageStrips P k B hB↔∃j:Fin (P.n k),∃c,
  (mkStage P k (prior P k)).centers j=some c∧s=mkStrip P k c B hB:=by
 unfold stageStrips
 rw[List.mem_filterMap]
 constructor
 · rintro ⟨o,ho,hm⟩
   obtain ⟨j,hj⟩:=List.mem_ofFn.mp ho
   cases o with
   | none => simp at hm
   | some c =>
     have he:mkStrip P k c B hB=s:=Option.some.inj hm
     exact ⟨j,c,hj,he.symm⟩
 · rintro ⟨j,c,hj,rfl⟩
   exact ⟨some c,List.mem_ofFn.mpr ⟨j,hj⟩,rfl⟩

theorem stageStrip_len (P:Params K)(k:Nat)(B:K)(hB:0≤B):
 (stageStrips P k B hB).length≤P.n k:=by
 unfold stageStrips
 have h:=List.length_filterMap_le
   (fun o:Option K=>o.map (fun c=>mkStrip P k c B hB))
   (List.ofFn (fun j:Fin (P.n k)=>(mkStage P k (prior P k)).centers j))
 rwa[List.length_ofFn] at h

theorem charge_upper (xs:List (Strip K))(C:K)(h:∀s∈xs,s.cost≤C):
 charge xs≤(xs.length:K)*C:=by
 induction xs with
 | nil => simp [charge,Semiring.natCast_zero];grind
 | cons a xs ih =>
   have ha:=h a (by simp)
   have hb:=ih (fun s hs=>h s (by simp [hs]))
   simp only [charge,List.length_cons,Semiring.natCast_succ]
   grind
theorem stage_charge (P:Params K)(k:Nat)(B:K)(hB:0≤B):
 charge (stageStrips P k B hB)≤3*(P.n k:K)*B:=by
 have h1:=charge_upper (stageStrips P k B hB) (3*B) (by
  intro s hs
  obtain ⟨j,c,hj,rfl⟩:=(stageStrip_mem P k B hB s).mp hs
  change 3*B≤3*B
  grind)
 have h2:=cast_le (K:=K) (stageStrips P k B hB).length (P.n k) (stageStrip_len P k B hB)
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right h2 (show 0≤3*B by have:=OrderedRing.mul_nonneg (show (0:K)≤3 by grind) hB;grind)
 grind

noncomputable def strips (P:Params K)(B:Nat→K)(hB:∀k,0≤B k):Nat→List (Strip K)
 | 0=>[]
 | k+1=>strips P B hB k++stageStrips P k (B k) (hB k)
theorem strip_mem (P:Params K)(B:Nat→K)(hB:∀k,0≤B k)(n:Nat)(s:Strip K):
 s∈strips P B hB n↔∃k<n,s∈stageStrips P k (B k) (hB k):=by
 induction n with
 | zero => simp [strips]
 | succ n ih =>
   rw[strips,List.mem_append,ih]
   constructor
   · intro h
     rcases h with ⟨k,hk,hm⟩|hm
     · exact ⟨k,by omega,hm⟩
     · exact ⟨n,by omega,hm⟩
   · rintro ⟨k,hk,hm⟩
     by_cases h:k<n
     · exact Or.inl ⟨k,h,hm⟩
     · have he:k=n:=by omega
       subst k;exact Or.inr hm
theorem partial_zero_outside (P:Params K)(B:Nat→K)(hB:∀k,0≤B k)(n:Nat)(y:K)
 (hy:1/4≤y)(hout:∀s∈strips P B hB n,¬(s.lo<y∧y<s.hi)):
 partialTheta P y n=0:=by
 have hb:=base_zero y hy
 have hj:∀k<n,stageValue P k y=0:=by
   intro k hk
   by_cases h:stageValue P k y=0
   · exact h
   · have hp:0<stageValue P k y:=by have:=(stageValue_bounds P k y).1;grind
     unfold stageValue at hp
     rw[build_eq] at hp
     obtain ⟨c,hh,_⟩:=value_high_hits (mkStage P k (prior P k)) y _ hp (by grind)
     obtain ⟨j,hj,hAbs⟩:=hh
     let s:=mkStrip P k c (B k) (hB k)
     have hm:s∈stageStrips P k (B k) (hB k):=(stageStrip_mem _ _ _ _ _).mpr ⟨j,c,hj,rfl⟩
     have hM:s∈strips P B hB n:=(strip_mem _ _ _ _ _).mpr ⟨k,hk,hm⟩
     have hn:=hout s hM
     change absK (y-c)<P.ell k/2 at hAbs
     rw[abs_lt_iff] at hAbs
     exfalso
     apply hn
     change c-P.ell k/2<y∧y<c+P.ell k/2
     grind
 have hup:=partialTheta_upper P y 0 (by grind) n (fun k hk=>by rw[hj k hk];grind)
 have hlow:0≤partialTheta P y n:=(partialTheta_bounds P y n).1
 grind

theorem strip_neighborhood (P:Params K)(sup:SupSeq K)(B:Nat→K)(hB:∀k,0≤B k)(n:Nat)(s:Strip K)
 (hs:s∈strips P B hB n):
 ∃k<n, s.hi-s.lo=P.ell k ∧ s.cost=3*B k ∧
  ∀y,s.hi-3*P.ell k<y→y<s.hi→Theta P sup y≤P.a k:=by
 obtain ⟨k,hk,hm⟩:=(strip_mem P B hB n s).mp hs
 obtain ⟨j,c,hj,rfl⟩:=(stageStrip_mem P k (B k) (hB k) s).mp hm
 refine ⟨k,hk,?_,rfl,?_⟩
 · change c+P.ell k/2-(c-P.ell k/2)=P.ell k;grind
 · intro y h1 h2
   change c+P.ell k/2-3*P.ell k<y at h1
   change y<c+P.ell k/2 at h2
   have he:=P.ellpos k
   exact actual_clean_strip_bound P sup k j c hj y (by grind) (by grind)

def qBudget : Nat→K
 | 0=>1/64
 | n+1=>qBudget n/2
def qSum : Nat→K
 | 0=>0
 | n+1=>qSum n+qBudget n
theorem q_pos (n:Nat):0<(qBudget n:K):=by
 induction n with
 | zero =>
   unfold qBudget
   have h:0<(64:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   grind
 | succ n ih =>
   rw[qBudget]
   have h:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have hh:=OrderedRing.mul_pos ih h
   grind
theorem q_sum_exact (n:Nat):(qSum n:K)+2*qBudget n=1/32:=by
 induction n with
 | zero => unfold qSum qBudget;grind
 | succ n ih => rw[qSum,qBudget];grind
theorem q_sum_bound (n:Nat):(qSum n:K)≤1/32:=by
 have h:=q_sum_exact (K:=K) n
 have hp:=q_pos (K:=K) n
 have h2:=OrderedRing.mul_pos (show (0:K)<2 by grind) hp
 have he:(qSum n:K)≤qSum n+2*qBudget n:=by grind
 rwa[h] at he

theorem total_charge_budget (P:Params K)(B:Nat→K)(hB:∀k,0≤B k)(R η0:K)
 (hR:0≤R)(hη0:0≤η0)(hRroot:cube R=η0*η0)
 (hMass:∀k,P.a k*P.a k*P.ell k=4*P.eta k*P.eta k*P.w k)
 (hRoot:∀k,cube (B k)=P.a k*P.a k*P.ell k*P.ell k)
 (hCount:∀k,(P.n k:K)*P.eta k*P.eta k*P.eta k*P.eta k≤
   cube ((qBudget k:K)/8)*η0*η0*P.a k*P.a k)
 (n:Nat):charge (strips P B hB n)≤R/32:=by
 have hStage:∀k,charge (stageStrips P k (B k) (hB k))≤qBudget k*R:=by
   intro k
   have h1:=stage_charge P k (B k) (hB k)
   have hWidth:P.a k*P.a k*(P.n k:K)*P.ell k=4*P.eta k*P.eta k:=by
     have hp:=hMass k
     have hm:=P.mesh k
     grind
   have h2:=scale_cost_cap (P.n k:K) (P.a k) (P.ell k) (P.eta k) η0 (B k) (qBudget k) R
     (cast_pos (K:=K) _ (P.npos k)) (P.apos k) (by have:=P.ellpos k;grind)
     (by have:=P.etaPos k;grind) hη0 (hB k) (by have:=q_pos (K:=K) k;grind) hR
     hWidth (hRoot k) hRroot (hCount k)
   exact Std.le_trans h1 h2
 have hAll:∀n,charge (strips P B hB n)≤qSum n*R:=by
   intro n
   induction n with
   | zero => simp [strips,charge,qSum];grind
   | succ n ih =>
     rw[strips,charge_append,qSum]
     have h:=hStage n
     grind
 have hQ:=OrderedRing.mul_le_mul_of_nonneg_right (q_sum_bound (K:=K) n) hR
 exact Std.le_trans (hAll n) (by grind)

-- A local fast-barrier theorem is applied only at the density actually generated
-- above. Its statement is the ordinary upper cap consequence of strict
-- supersolution comparison, not an assumption of global strip clearance.
def FastLaw (cap f:K→K):Prop:=
 ∀top s a b:K,top≤1→0<s→0≤a→0≤b→cube b=a*a*s*s→
 (∀y,top-3*s<y→y<top→f y≤a)→cap (top-s)≤cap top+3*b

theorem strip_hi_le_one (P:Params K)(B:Nat→K)(hB:∀k,0≤B k)(n:Nat)(s:Strip K)
 (hs:s∈strips P B hB n):s.hi≤1:=by
 obtain ⟨k,hk,hm⟩:=(strip_mem P B hB n s).mp hs
 obtain ⟨j,c,hj,rfl⟩:=(stageStrip_mem P k (B k) (hB k) s).mp hm
 have hclean:=chooseCenter_some P k (prior P k) j c hj
 have hhi:=hclean.2.1
 unfold anchor cellLeft at hhi
 have hcast:=cast_step (K:=K) j.val (P.n k) j.isLt
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hcast (show 0≤P.w k by have:=P.wpos k;grind)
 have hm:=P.mesh k
 have hpos:=P.wpos k
 have hell:=P.ellpos k
 change c+P.ell k/2≤1
 grind

theorem fast_strip_endpoint (P:Params K)(sup:SupSeq K)(B:Nat→K)(hB:∀k,0≤B k)(n:Nat)
 (hRoot:∀k,cube (B k)=P.a k*P.a k*P.ell k*P.ell k)
 (cap:K→K)(hFast:FastLaw cap (fun y=>partialTheta P y n))
 (s:Strip K)(hs:s∈strips P B hB n):
 cap s.lo-cap s.hi≤s.cost:=by
 obtain ⟨k,hk,hwidth,hcost,hNeighborhood⟩:=strip_neighborhood P sup B hB n s hs
 have h:=hFast s.hi (P.ell k) (P.a k) (B k) (strip_hi_le_one P B hB n s hs) (P.ellpos k) (by have:=P.apos k;grind)
      (hB k) (hRoot k) (fun y hy1 hy2=>Std.le_trans (Theta_ge P sup y n) (hNeighborhood y hy1 hy2))
 have he:s.hi-P.ell k=s.lo:=by grind
 rw[he] at h
 grind

def GeoDecay (r:Nat→K):Prop:=
 r 0=1∧(∀k,r (k+1)=(2/3)*r k)∧(∀k,0<r k∧r k≤1)∧
 ∀e:K,0<e→∃k,r k<e
def LeftContinuity (cap:K→K):Prop:=
 ∀x e:K,0<e→∃d:K,0<d∧∀y,x<y→y-x<d→cap x-cap y<e

theorem fast_zero_gap (cap f:K→K)(hMono:∀x y,x≤y→cap y≤cap x)
 (hCont:LeftContinuity cap)(hFast:FastLaw cap f)(r:Nat→K)(hr:GeoDecay r)
 (a b:K)(hab:a≤b)(hbTop:b≤1)(hZero:∀x,a<x→x<b→f x=0):cap a=cap b:=by
 by_cases he:a=b
 · rw[he]
 · have hlt:a<b:=by grind
   let y:=fun k=>a+(b-a)*r k
   have hy0:y 0=b:=by unfold y;rw[hr.1];grind
   have hb:∀k,a<y k∧y k≤b:=by
     intro k
     obtain ⟨h1,h2⟩:=hr.2.2.1 k
     have h3:=OrderedRing.mul_pos (show 0<b-a by grind) h1
     have h4:=OrderedRing.mul_le_mul_of_nonneg_left h2 (show 0≤b-a by grind)
     unfold y;grind
   have hStep:∀k,y (k+1)=y k-(y k-a)/3:=by intro k;unfold y;rw[hr.2.1 k];grind
   have hAll:∀k,cap (y k)=cap b:=by
     intro k
     induction k with
     | zero => rw[hy0]
     | succ k ih =>
       have hY:=hb k
       let s:K:=(y k-a)/3
       have hs:0<s:=by
         have hI:0<(3:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
         have hp:=OrderedRing.mul_pos (show 0<y k-a by grind) hI
         unfold s;grind
       have hZ:∀z,y k-3*s<z→z<y k→f z≤0:=by intro z h1 h2;unfold s at h1;rw[hZero z (by grind) (by grind)];grind
       have hF:=hFast (y k) s 0 0 (by grind) hs (by grind) (by grind) (by unfold cube;grind) hZ
       have heq:y (k+1)=y k-s:=hStep k
       rw[←heq,ih] at hF
       have hL:=hMono (y (k+1)) b (hb (k+1)).2
       grind
   by_cases heq:cap a=cap b
   · exact heq
   · have hge:=hMono a b hab
     have hE:0<cap a-cap b:=by grind
     obtain ⟨d,hd,hD⟩:=hCont a (cap a-cap b) hE
     have hI:0<(b-a)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
     have hPos:0<d/(b-a):=by have:=OrderedRing.mul_pos hd hI;grind
     obtain ⟨k,hk⟩:=hr.2.2.2 _ hPos
     have hmul:=OrderedRing.mul_lt_mul_of_pos_left hk (show 0<b-a by grind)
     have hcan:(b-a)*(b-a)⁻¹=1:=Field.mul_inv_cancel (by grind)
     have hEq:(b-a)*(d/(b-a))=d:=by grind
     rw[hEq] at hmul
     have h0:y k-a<d:=by unfold y;grind
     have hBad:=hD (y k) (hb k).1 h0
     rw[hAll k] at hBad
     grind

theorem finite_fast_upper (P:Params K)(sup:SupSeq K)(B:Nat→K)(hB:∀k,0≤B k)(R η0:K)
 (hR:0≤R)(hη0:0≤η0)(hRroot:cube R=η0*η0)
 (hMass:∀k,P.a k*P.a k*P.ell k=4*P.eta k*P.eta k*P.w k)
 (hRoot:∀k,cube (B k)=P.a k*P.a k*P.ell k*P.ell k)
 (hCount:∀k,(P.n k:K)*P.eta k*P.eta k*P.eta k*P.eta k≤
   cube ((qBudget k:K)/8)*η0*η0*P.a k*P.a k)
 (n:Nat)(cap:K→K)(hMono:∀x y,x≤y→cap y≤cap x)(hCont:LeftContinuity cap)
 (hFast:FastLaw cap (fun y=>partialTheta P y n))(r:Nat→K)(hr:GeoDecay r)(hTop:cap 1=0):
 cap (1/2)≤R/32:=by
 have hDrop:∀s∈strips P B hB n,cap s.lo-cap s.hi≤s.cost:=
   fun s hs=>fast_strip_endpoint P sup B hB n hRoot cap hFast s hs
 have hGap:GapLaw cap (1/2) 1 (strips P B hB n):=by
   intro a b ha hab hb hh
   apply fast_zero_gap cap (fun z=>partialTheta P z n) hMono hCont hFast r hr a b hab hb
   intro z hz1 hz2
   apply partial_zero_outside P B hB n z (by grind)
   intro s hs
   exact hh s hs z hz1 hz2
 have h1:=finite_strip_scan cap hMono (strips P B hB n) (1/2) 1 (by grind) hDrop hGap
 have h2:=total_charge_budget P B hB R η0 hR hη0 hRroot hMass hRoot hCount n
 rw[hTop] at h1
 grind
end PeelingChargeBudget



#print axioms PeelingChargeBudget.scale_cost_cap
#print axioms PeelingChargeBudget.strips
#print axioms PeelingChargeBudget.total_charge_budget
#print axioms PeelingChargeBudget.fast_zero_gap
#print axioms PeelingChargeBudget.finite_fast_upper

