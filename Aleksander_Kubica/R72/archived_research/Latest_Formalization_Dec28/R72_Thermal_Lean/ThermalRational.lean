import ThermalLinePoly
import ThermalCycleTrace
namespace ThermalRational
open ThermalLinePoly ThermalTrace ThermalCoefficient ThermalCycleTrace Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableEq K]
structure RatOn {r:Nat}(Good:(Fin r→K)→Prop)(f:(Fin r→K)→K) where
 num : (Fin r→K)→K
 den : (Fin r→K)→K
 numPoly : LinePoly num
 denPoly : LinePoly den
 denNonzero : ∀b,Good b→den b≠0
 eqRat : ∀b,Good b→f b=num b*(den b)⁻¹
def rat_const {r:Nat}(Good:(Fin r→K)→Prop)(a:K):RatOn Good (fun _=>a):=
 ⟨fun _=>a,fun _=>1,line_const a,line_const 1,fun b h=>by grind,fun b h=>by grind⟩
def rat_inv {r:Nat}(Good:(Fin r→K)→Prop)(f:(Fin r→K)→K)(hp:LinePoly f)(hn:∀b,Good b→f b≠0):RatOn Good (fun b=>(f b)⁻¹):=
 ⟨fun _=>1,f,line_const 1,hp,hn,fun b h=>by grind⟩
def rat_mul {r:Nat}{Good:(Fin r→K)→Prop}{f g:(Fin r→K)→K}(F:RatOn Good f)(G:RatOn Good g):
 RatOn Good (fun b=>f b*g b):=by
 refine ⟨fun b=>F.num b*G.num b,fun b=>F.den b*G.den b,line_mul _ _ F.numPoly G.numPoly,
   line_mul _ _ F.denPoly G.denPoly,?_,?_⟩
 · intro b hb
   have hF:=F.denNonzero b hb
   have hG:=G.denNonzero b hb
   grind
 · intro b hb
   have hF:=F.denNonzero b hb
   have hG:=G.denNonzero b hb
   have hf:=F.eqRat b hb
   have hg:=G.eqRat b hb
   change f b*g b=F.num b*G.num b*(F.den b*G.den b)⁻¹
   grind
def rat_add {r:Nat}{Good:(Fin r→K)→Prop}{f g:(Fin r→K)→K}(F:RatOn Good f)(G:RatOn Good g):
 RatOn Good (fun b=>f b+g b):=by
 refine ⟨fun b=>F.num b*G.den b+G.num b*F.den b,fun b=>F.den b*G.den b,
   line_add _ _ (line_mul _ _ F.numPoly G.denPoly) (line_mul _ _ G.numPoly F.denPoly),
   line_mul _ _ F.denPoly G.denPoly,?_,?_⟩
 · intro b hb
   have hF:=F.denNonzero b hb
   have hG:=G.denNonzero b hb
   grind
 · intro b hb
   have hF:=F.denNonzero b hb
   have hG:=G.denNonzero b hb
   have hf:=F.eqRat b hb
   have hg:=G.eqRat b hb
   change f b+g b=(F.num b*G.den b+G.num b*F.den b)*(F.den b*G.den b)⁻¹
   grind
def rat_sub {r:Nat}{Good:(Fin r→K)→Prop}{f g:(Fin r→K)→K}(F:RatOn Good f)(G:RatOn Good g):
 RatOn Good (fun b=>f b-g b):=by
 have he:(fun b=>f b-g b)=(fun b=>f b+(-1:K)*g b):=by funext b;grind
 rw[he]
 exact rat_add F (rat_mul (rat_const Good (-1)) G)
noncomputable def rat_sum {r:Nat}{X:Type}(Good:(Fin r→K)→Prop)(xs:List X)(f:X→(Fin r→K)→K)(h:∀i,i∈xs→RatOn Good (f i)):
 RatOn Good (fun b=>(xs.map (fun i=>f i b)).sum):=by
 induction xs with
 |nil=>exact rat_const Good 0
 |cons i xs ih=>exact rat_add (h i List.mem_cons_self) (ih (fun j hj=>h j (List.mem_cons_of_mem i hj)))
noncomputable def rat_prod {r:Nat}{X:Type}(Good:(Fin r→K)→Prop)(xs:List X)(f:X→(Fin r→K)→K)(h:∀i,i∈xs→RatOn Good (f i)):
 RatOn Good (fun b=>(xs.map (fun i=>f i b)).prod):=by
 induction xs with
 |nil=>exact rat_const Good 1
 |cons i xs ih=>exact rat_mul (h i List.mem_cons_self) (ih (fun j hj=>h j (List.mem_cons_of_mem i hj)))
theorem line_energy {r:Nat}(s:Fin r→Bool):LinePoly (K:=K) (energy s):=by
 unfold energy energyOn
 apply line_sum
 intro i hi
 cases he:s i
 · simpa only[he,Bool.false_eq_true,ite_false] using (line_const (r:=r) (0:K))
 · simpa only[he,ite_true] using (line_coord (K:=K) i)
theorem energy_zero {r:Nat}(b:Fin r→K):energy (fun _=>false) b=0:=by
 unfold energy
 generalize List.finRange r=xs
 induction xs with
 |nil=>rfl
 |cons i xs ih=>simp only[energyOn,List.map_cons,List.sum_cons,Bool.false_eq_true,ite_false];unfold energyOn at ih;grind
theorem mix_flip {r:Nat}(s:Fin r→Bool)(x y:Fin r→K)(t:K):
 ThermalTrace.flip s (mix x y t)=mix (ThermalTrace.flip s x) (ThermalTrace.flip s y) t:=by
 funext i
 unfold ThermalTrace.flip mix
 cases he:s i <;> simp[he] <;> grind
theorem line_flip {r:Nat}(s:Fin r→Bool)(f:(Fin r→K)→K)(hf:LinePoly f):LinePoly (fun b=>f (ThermalTrace.flip s b)):=by
 intro x y
 obtain ⟨p,hp⟩:=hf (ThermalTrace.flip s x) (ThermalTrace.flip s y)
 exact ⟨p,fun t=>by change f (ThermalTrace.flip s (mix x y t))=_;rw[mix_flip,hp]⟩
def rat_flip {r:Nat}{f:(Fin r→K)→K}(s:Fin r→Bool)(F:RatOn regular f):
 RatOn regular (fun b=>f (ThermalTrace.flip s b)):=
 ⟨fun b=>F.num (ThermalTrace.flip s b),fun b=>F.den (ThermalTrace.flip s b),
 line_flip s _ F.numPoly,line_flip s _ F.denPoly,
 fun b hb=>F.denNonzero _ (regular_flip s b hb),fun b hb=>F.eqRat _ (regular_flip s b hb)⟩
noncomputable def rat_coefficient {m r:Nat}(cols:Fin m→Fin r→Bool)
 (hShort:∀w:List (Fin m),w.Nodup→0<w.length→w.length<m→wordSyn cols w≠(fun _=>false)):
 RatOn (K:=K) regular (coefficient cols):=by
 unfold coefficient
 apply rat_mul (rat_const regular (-2))
 apply rat_sum
 intro w hw
 unfold denomProd
 apply rat_prod
 intro k hk
 apply rat_inv _ _ (line_energy _)
 intro b hb hzero
 obtain ⟨hl,hn⟩:=(mem_perms_iff m w).mp hw
 have hK:k+1<m:=by have h:=List.mem_range.mp hk;omega
 have hL:(w.take (k+1)).length=k+1:=by rw[List.length_take,hl,Nat.min_eq_left (by omega)]
 have hd:=hShort (w.take (k+1)) (List.Nodup.sublist (List.take_sublist _ _) hn) (by omega) (by omega)
 exact hd (hb _ _ (hzero.trans (energy_zero b).symm))
theorem rat_witness {r:Nat}{Good:(Fin r→K)→Prop}{f:(Fin r→K)→K}(F:RatOn Good f)(b:Fin r→K)(hb:Good b)(hf:f b≠0):
 F.num b≠0:=by
 intro h
 have he:=F.eqRat b hb
 rw[h] at he
 exact hf (by grind)
end ThermalRational
#print axioms ThermalRational.rat_coefficient
#print axioms ThermalRational.rat_witness

