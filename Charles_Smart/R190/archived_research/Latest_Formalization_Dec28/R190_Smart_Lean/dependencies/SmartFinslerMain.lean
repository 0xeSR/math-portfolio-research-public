import SmartFinslerAssembly
namespace SmartFinslerMain
open Lean.Grind SmartFinsler SmartFinslerCone SmartFinslerJet SmartFinslerProjection SmartFinslerAssembly
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
abbrev Jet (n:Nat) := V (K:=K) n → (Fin n→Fin n→K) → V (K:=K) n → K → Prop
def GoodJets {n:Nat}(J:V (K:=K) n→K→K)(T:Jet (K:=K) n):Prop:=
 ∀p A b c,T p A b c→∃q h,LiftedSubgrad J p q 1 h∧0≤blockQuad A b q c h
def DualSupports {n:Nat}{X:Type}(J:V (K:=K) n→K→K)(k:K)(S:X→Prop)(z:X→V (K:=K) n)
 (F:X→K→K):Prop:=∀x s,S x→ConeSupport (fun p r=>J p r≤1+k) (z x) s (F x s)
theorem lip_subsolution_cone_reduction {n:Nat}{X:Type}
 (H:V (K:=K) n→K)(ball openBall:V (K:=K) n→Prop)
 (norm:V (K:=K) n→K→K)(δ k U L:K)(hk:0<k)
 (hH0:H zeroV=0)(hball0:ball zeroV)
 (hsublevel:∀p,H p≤k→openBall p)(hopen:∀p,openBall p→ball p)
 (hsg:∀p,ball p→∃q,Subgrad H p q)
 (hnorm:∀p,ball p→δ*norm p 1≤1+H p)
 (hcross:∀p,¬ball p→∃θ,0≤θ∧θ≤1∧ball (scale θ p)∧¬openBall (scale θ p))
 (hbounded:∀p r,∃j,Upper H ball norm δ p r j)
 (hcomplete:∀S:K→Prop,(∃x,S x)→(∃u,∀x,S x→x≤u)→∃m,IsLUB S m)
 (hnconv:∀p p' r r' θ,0≤θ→θ≤1→δ*norm (lin θ p p') (θ*r+(1-θ)*r')≤θ*(δ*norm p r)+(1-θ)*(δ*norm p' r'))
 (hnhom:∀p r θ,0≤θ→δ*norm (scale θ p) (θ*r)=θ*(δ*norm p r))
 (hnpos:∀p r,(p≠zeroV∨r≠0)→0<δ*norm p r)
 (T:Jet (K:=K) n)
 (hjet:∀p A b c,T p A b c→ball p∧0≤c∧∀η,0<η→∃q,Subgrad H p q∧0≤quad (schur A b c η) q)
 (hsgbound:∀p,ball p→∃B,0≤B∧∀q,Subgrad H p q→(1+H p-dot q p)*(1+H p-dot q p)≤B)
 (hjetmax:∀J,FinslerLift H ball norm δ J→∀p A b c,T p A b c→∃M,
    (∀q h,LiftedSubgrad J p q 1 h→blockQuad A b q c h≤M)∧
    ∃q h,LiftedSubgrad J p q 1 h∧blockQuad A b q c h=M)
 (S B:X→Prop)(u C:X→K)(z:X→V (K:=K) n)
 (hC:∀x,S x→(∀p,H p≤k→dot p (z x)≤C x)∧∃p,H p≤k∧dot p (z x)=C x)
 (hU:∀x,S x→u x≤U)(hL:∀x,S x→L≤u x-C x)
 -- This premise is the finite-dimensional compact dual support theorem.
 (hdual:∀J,FinslerLift H ball norm δ J→∃F,DualSupports J k S z F)
 -- This premise is Morfe's comparison theorem for Finsler norms, specialized
 -- to the actual lifted upper-test jets, cylinder geometry and dual support.
 (hMorfe:∀J F,FinslerLift H ball norm δ J→
   (∀p q r s θ,0≤θ→θ≤1→J (lin θ p q) (θ*r+(1-θ)*s)≤θ*J p r+(1-θ)*J q s)→
   (∀p r θ,0≤θ→J (scale θ p) (θ*r)=θ*J p r)→
   (∀p r,(p≠zeroV∨r≠0)→0<J p r)→
   GoodJets J T→DualSupports J k S z F→∀T,0<T→CylinderCompare S B u F T):
 Compare S B u C:=by
 obtain ⟨J,hJ⟩:=lift_exists H ball norm δ hbounded hcomplete
 have hconv:=lift_convex H ball norm δ J hJ hnconv
 have hhom:=lift_homogeneous H ball norm δ J hJ hnhom
 have hp:∀p r,(p≠zeroV∨r≠0)→0<J p r:=fun p r hr=>lift_pos H ball norm δ J hJ p r (hnpos p r hr)
 have h0:J zeroV 1=1:=by rw[lift_at_one H ball norm δ J hJ _ hball0 (hnorm _ hball0) (hsg _ hball0),hH0];grind
 have hrad:∀p θ,0≤θ→θ≤1→J (scale θ p) 1≤θ*J p 1+(1-θ)*J zeroV 1:=by
   intro p θ hθ hθ'
   have hh:=hconv p zeroV 1 1 θ hθ hθ'
   have he:lin θ p zeroV=scale θ p:=by funext i;unfold lin scale zeroV;grind
   have he2:θ*(1:K)+(1-θ)*1=1:=by grind
   rwa[he,he2] at hh
 have hslice:=lift_sublevel_slice H ball openBall norm δ k J hJ (by grind) hH0 hball0 hsublevel hopen hsg hnorm hcross hrad
 obtain ⟨c,hc,hplus,hminus⟩:=positive_vertical_slice J k hk h0 hhom
 have hj:GoodJets J T:=by
   intro p A b c ht
   obtain ⟨hb,hc,hs⟩:=hjet p A b c ht
   obtain ⟨B,hB,hbnd⟩:=hsgbound p hb
   obtain ⟨M,hM⟩:=hjetmax J hJ p A b c ht
   exact lifted_test H ball norm δ J hJ p hb (hnorm p hb) A b c hc hs M B hB hbnd hM
 obtain ⟨F,hF⟩:=hdual J hJ
 have hcompare:=hMorfe J F hJ hconv hhom hp hj hF
 exact lift_cylinder_cone_comparison H J k c U L hconv hslice hc hplus hminus hcomplete S B u C F z hC hF hU hL hcompare
end SmartFinslerMain
#print axioms SmartFinslerMain.lip_subsolution_cone_reduction
