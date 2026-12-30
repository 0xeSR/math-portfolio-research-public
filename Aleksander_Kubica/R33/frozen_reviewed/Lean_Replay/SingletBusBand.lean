import Std
namespace SingletBusBand
open Lean.Grind
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
def total (f:K→K):(List K)→K
 | []=>0
 | a::xs=>f a+total f xs
def weight (exp:K→K)(β:K)(xs:List K):K:=total (fun e=>exp (-β*e)) xs
def kp (a:K):Nat→K
 | 0=>1
 | n+1=>kp a n*a
def levels : Nat→List K
 | 0=>[0]
 | n+1=>let xs:=levels n;let ys:=xs.map (fun e=>e+1);xs++ys++ys++ys
def repeatData (d:Nat)(xs:List K):List K:=
 match d with
 | 0=>[]
 | n+1=>xs++repeatData n xs

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem total_append (f:K→K)(xs ys:List K):total f (xs++ys)=total f xs+total f ys:=by
 induction xs with
 | nil => simp [total];grind
 | cons a xs ih => simp only [List.cons_append,total,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem total_scale (f:K→K)(c:K)(xs:List K):total (fun x=>c*f x) xs=c*total f xs:=by
 induction xs with
 | nil => simp [total];grind
 | cons a xs ih => simp only [total,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem total_map (f g:K→K)(xs:List K):total f (xs.map g)=total (fun x=>f (g x)) xs:=by
 induction xs with
 | nil => rfl
 | cons a xs ih => simp only [List.map_cons,total,ih]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem total_congr (f g:K→K)(xs:List K)(h:∀x∈xs,f x=g x):total f xs=total g xs:=by
 induction xs with
 | nil => rfl
 | cons a xs ih =>
   simp only [total]
   rw[h a (by simp),ih (fun x hx=>h x (by simp [hx]))]
theorem total_mono (f g:K→K)(xs:List K)(h:∀x∈xs,f x≤g x):total f xs≤total g xs:=by
 induction xs with
 | nil => simp [total]
 | cons a xs ih =>
   have ha:=h a (by simp)
   have hb:=ih (fun x hx=>h x (by simp [hx]))
   simp only [total];grind
theorem total_nonneg (f:K→K)(hf:∀a,0≤f a)(xs:List K):0≤total f xs:=by
 induction xs with
 | nil => simp [total]
 | cons a xs ih => have h:=hf a;simp only [total];grind
theorem total_sublist (f:K→K)(hf:∀a,0≤f a)(xs ys:List K)(h:xs.Sublist ys):
 total f xs≤total f ys:=by
 induction h with
 | slnil => simp [total]
 | cons a h ih =>
   have ha:=hf a
   simp only [total]
   grind
 | cons_cons a h ih => simp only [total];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem total_const (c:K)(xs:List K):total (fun _=>c) xs=(xs.length:K)*c:=by
 induction xs with
 | nil => simp [total,Semiring.natCast_zero];grind
 | cons a xs ih => simp only [total,ih,List.length_cons,Semiring.natCast_succ];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem repeat_partition (f:K→K)(n:Nat)(xs:List K):
 total f (repeatData n xs)=(n:K)*total f xs:=by
 induction n with
 | zero => simp [repeatData,total,Semiring.natCast_zero];grind
 | succ n ih => rw[repeatData,total_append,ih,Semiring.natCast_succ];grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem spectrum_partition (exp:K→K)(exp_zero:exp 0=1)
 (exp_add:∀x y,exp (x+y)=exp x*exp y)(β:K)(L:Nat):
 weight exp β (levels L)=kp (1+3*exp (-β)) L:=by
 induction L with
 | zero =>
   unfold weight levels kp total
   have h: -β*0=0:=by grind
   rw[h,exp_zero,total];grind
 | succ n ih =>
   let xs:List K:=levels n
   let ys:=xs.map (fun e=>e+1)
   have hy:weight exp β ys=exp (-β)*weight exp β xs:=by
     unfold weight ys
     rw[total_map,←total_scale]
     apply total_congr
     intro e _
     have h:-β*(e+1)=(-β)+(-β*e):=by grind
     rw[h,exp_add]
   change weight exp β (xs++ys++ys++ys)=_
   unfold weight at *
   simp only [total_append,kp]
   change total _ xs=kp _ n at ih
   rw[hy,ih]
   grind

inductive Aligned (u:K):List K→List K→Prop
 | nil:Aligned u [] []
 | cons (e e0:K)(es es0:List K)(h:e≤(1+u)*e0+u)(ht:Aligned u es es0):
   Aligned u (e::es) (e0::es0)

theorem aligned_partition_lower (exp:K→K)(_exp_pos:∀x,0<exp x)
 (exp_add:∀x y,exp (x+y)=exp x*exp y)
 (exp_mono:∀x y,x≤y→exp x≤exp y)
 (β u:K)(hβ:0≤β)(es es0:List K)(hAlign:Aligned u es es0):
 exp (-β*u)*weight exp ((1+u)*β) es0≤weight exp β es:=by
 induction hAlign with
 | nil => unfold weight total;grind
 | cons e e0 es es0 h ht ih =>
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left h hβ
   have h2:-β*u+(-((1+u)*β)*e0)≤ -β*e:=by grind
   have h3:=exp_mono _ _ h2
   rw[exp_add] at h3
   unfold weight at *
   simp only [total]
   grind

theorem band_partition_upper (exp:K→K)(exp_mono:∀x y,x≤y→exp x≤exp y)
 (β u:K)(hβ:0≤β)(band:List K)(hBand:∀e∈band,-u≤e):
 weight exp β band≤(band.length:K)*exp (β*u):=by
 unfold weight
 rw[←total_const _ band]
 apply total_mono
 intro e he
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left (hBand e he) hβ
 exact exp_mono _ _ (by grind)

theorem kp_pos (a:K)(ha:0<a)(n:Nat):0<kp a n:=by
 induction n with
 | zero => unfold kp;grind
 | succ n ih => rw[kp];exact OrderedRing.mul_pos ih ha

theorem data_cast_pos (d:Nat)(h:0<d):0<(d:K):=by
 induction d with
 | zero => omega
 | succ n ih =>
   rw[Semiring.natCast_succ]
   by_cases hz:n=0
   · subst n;rw[Semiring.natCast_zero];grind
   · have hp:=ih (by omega);grind

theorem simulated_band_bound (exp:K→K)
 (exp_zero:exp 0=1)(exp_pos:∀x,0<exp x)
 (exp_add:∀x y,exp (x+y)=exp x*exp y)
 (exp_mono:∀x y,x≤y→exp x≤exp y)
 (β u:K)(hβ:0≤β)(d L:Nat)(hd:0<d)
 (full band selected:List K)
 (hSelected:selected.Sublist full)
 (hBandSub:band.Sublist full)
 (hBandCount:band.length=d)
 (hLower:∀e∈full,-u≤e)
 (hAlign:Aligned u selected (repeatData d (levels L))):
 weight exp β band / weight exp β full
 ≤ exp (2*β*u)/kp (1+3*exp (-((1+u)*β))) L:=by
 let z:=1+3*exp (-((1+u)*β))
 have hz:0<z:=by unfold z;have:=exp_pos (-((1+u)*β));grind
 have hzp:=kp_pos z hz L
 have hdc:=data_cast_pos (K:=K) d hd
 have hneg:=exp_pos (-β*u)
 have hpos:=exp_pos (β*u)
 have hpos2:=exp_pos (2*β*u)
 have hsel:=aligned_partition_lower exp exp_pos exp_add exp_mono β u hβ selected _ hAlign
 rw[show weight exp ((1+u)*β) (repeatData d (levels L))=
      (d:K)*kp z L by
     unfold weight
     rw[repeat_partition]
     exact congrArg (fun x=>(d:K)*x) (spectrum_partition exp exp_zero exp_add ((1+u)*β) L)] at hsel
 have hsub:=total_sublist (fun e=>exp (-β*e)) (fun e=>by have:=exp_pos (-β*e);grind) selected full hSelected
 have hLow:exp (-β*u)*((d:K)*kp z L)≤weight exp β full:=by
   exact Std.le_trans hsel hsub
 have hA:=OrderedRing.mul_pos hneg (OrderedRing.mul_pos hdc hzp)
 have hFull:0<weight exp β full:=by grind
 have hBand:=band_partition_upper exp exp_mono β u hβ band (fun e he=>hLower e (hBandSub.subset he))
 rw[hBandCount] at hBand
 have heq:exp (2*β*u)*exp (-β*u)=exp (β*u):=by
   rw[←exp_add]
   congr 1;grind
 have hleft:weight exp β band *kp z L≤((d:K)*exp (β*u))*kp z L:=
   OrderedRing.mul_le_mul_of_nonneg_right hBand (by grind)
 have hright:=OrderedRing.mul_le_mul_of_nonneg_left hLow (show 0≤exp (2*β*u) by grind)
 have hmul:weight exp β band*kp z L≤exp (2*β*u)*weight exp β full:=by
   grind
 have hInvZ:0<(kp z L)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hzp
 have hInvF:0<(weight exp β full)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hFull
 have hcanZ:kp z L*(kp z L)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hcanF:weight exp β full*(weight exp β full)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hfinal:=OrderedRing.mul_le_mul_of_nonneg_right hmul
   (OrderedRing.mul_nonneg (show 0≤(kp z L)⁻¹ by grind) (show 0≤(weight exp β full)⁻¹ by grind))
 change weight exp β band / weight exp β full≤exp (2*β*u)/kp z L
 grind
end SingletBusBand


#print axioms SingletBusBand.spectrum_partition
#print axioms SingletBusBand.aligned_partition_lower
#print axioms SingletBusBand.band_partition_upper
#print axioms SingletBusBand.simulated_band_bound

