import Std
namespace ThermalModes
open Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLT K] [DecidableEq K]
def mag (x:K):K:=if x<0 then -x else x
theorem mag_bounds (x:K):0≤mag x∧-mag x≤x∧x≤mag x:=by unfold mag;split <;> grind
theorem mag_le_iff (x h:K):mag x≤h↔-h≤x∧x≤h:=by unfold mag;split <;> grind
def split {S:Type}(lam:S→Bool→K)(s:S):K:=lam s true-lam s false
def freq {S:Type}(lam:S→Bool→K)(s t:S)(p:Bool):K:=lam t p-lam s p
def closeBands {S:Type}(E:S→K)(lam:S→Bool→K)(h:K):Prop:=∀s p,mag (lam s p-E s)≤h
def separated {S:Type}(E:S→K)(g:K):Prop:=∀s t,s≠t→g≤mag (E s-E t)
theorem split_bound {S:Type}(E:S→K)(lam:S→Bool→K)(h:K)(hC:closeBands E lam h)(s:S):
 mag (split lam s)≤2*h:=by
 obtain ⟨ha,hb⟩:=(mag_le_iff _ _).mp (hC s true)
 obtain ⟨hc,hd⟩:=(mag_le_iff _ _).mp (hC s false)
 apply (mag_le_iff _ _).mpr
 unfold split
 grind
theorem cross_band_excluded {S:Type}(E:S→K)(lam:S→Bool→K)(g h:K)
 (hC:closeBands E lam h)(hE:separated E g)(hg:4*h<g)(s t:S)(p q:Bool)
 (he:mag (lam t q-lam s p)≤2*h):s=t:=by
 classical
 by_cases hn:s=t
 · exact hn
 · exfalso
   obtain ⟨ha,hb⟩:=(mag_le_iff _ _).mp (hC s p)
   obtain ⟨hc,hd⟩:=(mag_le_iff _ _).mp (hC t q)
   obtain ⟨hf,hh⟩:=(mag_le_iff _ _).mp he
   have hsep:=hE s t hn
   have hsmall:mag (E s-E t)≤4*h:=by apply (mag_le_iff _ _).mpr;grind
   grind
theorem matched_frequency_diff {S:Type}(lam:S→Bool→K)(s t:S):
 freq lam s t true-freq lam s t false=split lam t-split lam s:=by unfold split freq;grind
theorem matched_unmatched_excluded {S:Type}(E:S→K)(lam:S→Bool→K)(g h:K)
 (hC:closeBands E lam h)(hE:separated E g)(hg:4*h<g)(s t u:S)(p q:Bool)
 (he:freq lam s t p=freq lam s u q):t=u:=by
 rw[freq,freq] at he
 have hsplit:mag (lam t p-lam u q)≤2*h:=by
   obtain ⟨ha,hb⟩:=(mag_le_iff _ _).mp (hC s p)
   obtain ⟨hc,hd⟩:=(mag_le_iff _ _).mp (hC s q)
   apply (mag_le_iff _ _).mpr
   grind
 exact (cross_band_excluded E lam g h hC hE hg u t q p hsplit).symm
theorem no_common_matched {S:Type}(E:S→K)(lam:S→Bool→K)(g h:K)(T:S→S)
 (hC:closeBands E lam h)(hE:separated E g)(hg:4*h<g)
 (hF:∀s,split lam (T s)≠split lam s)(s u v:S)(p q:Bool)(hp:p≠q)
 (he:freq lam s u p=freq lam s v q):u≠T s∧v≠T s:=by
 have hu:u=v:=matched_unmatched_excluded E lam g h hC hE hg s u v p q he
 have hm:u≠T s:=by
   intro h
   subst u
   subst v
   have H:=matched_frequency_diff lam s (T s)
   cases p <;> cases q <;> simp_all <;> grind
 exact ⟨hm,by rw[←hu];exact hm⟩
def blockFreq {S:Type}(lam:S→Bool→K)(s t:S)(p q:Bool):K:=lam s p-lam t q
theorem gain_preserves_mode {S:Type}(lam:S→Bool→K)(s t u v:S)(p q:Bool)
 (he:freq lam s u p=freq lam t v q):blockFreq lam u v p q=blockFreq lam s t p q:=by unfold freq at he;unfold blockFreq;grind
theorem frequency_projection_zero {S:Type}(E:S→K)(lam:S→Bool→K)(g h:K)(T:S→S)
 (hC:closeBands E lam h)(hE:separated E g)(hg:4*h<g)
 (hF:∀s,split lam (T s)≠split lam s)
 (A:S→S→Bool→K)(s u v:S)(p q:Bool)(ω:K)(hp:p≠q)
 (hm:u=T s∨v=T s):
 (if freq lam s u p=ω then A s u p else 0)*(if freq lam s v q=ω then A s v q else 0)=0:=by
 by_cases hu:freq lam s u p=ω
 · by_cases hv:freq lam s v q=ω
   · exfalso
     have h:=no_common_matched E lam g h T hC hE hg hF s u v p q hp (hu.trans hv.symm)
     rcases hm with hm|hm
     · exact h.1 hm
     · exact h.2 hm
   · simp[hu,hv];grind
 · simp[hu];grind
end ThermalModes
#print axioms ThermalModes.cross_band_excluded
#print axioms ThermalModes.no_common_matched
#print axioms ThermalModes.gain_preserves_mode
#print axioms ThermalModes.frequency_projection_zero

