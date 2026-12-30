import GilbertQ8
namespace GilbertQ8Sharp
open Lean.Grind GilbertQ8
open GilbertQ7Core (sumFin sumFin_const sumFin_add sumFin_scale sumFin_mono sumFin_nonneg sumFin_comm absK mul_le_left mul_le_right inv_nonneg sq_pos natCast_le nat_minimum)
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
def incidence (G:Graph n):K := sumFin (fun u=>degree G u)
noncomputable def cutPair (G:Graph n) (hG:connected G) (x u v:Fin n) (r:Nat):Bool :=
  ball G hG x r u && G.adj u v && !ball G hG x r v

theorem pair_charged_once (G:Graph n) (hG:connected G) (x u v:Fin n) (R:Nat)
    (hR:∀w,dist G hG x w≤R):
    sumRange R (fun r=>bit (K:=K) (cutPair G hG x u v r)+bit (cutPair G hG x v u r))≤bit (G.adj u v) := by
  by_cases ha:G.adj u v=true
  · have hb:G.adj v u=true:=by rwa [G.symm v u]
    have hmap:(fun r=>bit (K:=K) (cutPair G hG x u v r)+bit (cutPair G hG x v u r))=
        (fun r=>threshold (dist G hG x u) (dist G hG x v) r) := by
      funext r
      unfold cutPair threshold ball
      rw [ha,hb]
      by_cases hu:dist G hG x u≤r <;> by_cases hv:dist G hG x v≤r <;>
        by_cases hh:r<dist G hG x v <;> simp [hu,hv,hh,bit] <;> first | omega | grind
    rw [hmap,←abs_threshold R _ _ (hR u) (hR v),ha]
    have h1:=dist_triangle G hG x u v
    have h2:=dist_triangle G hG x v u
    have h3:=dist_adj G hG u v ha
    have h4:=dist_adj G hG v u hb
    have hu:dist G hG x u≤dist G hG x v+1:=by omega
    have hv:dist G hG x v≤dist G hG x u+1:=by omega
    have huc:=natCast_le (K:=K) hu
    have hvc:=natCast_le (K:=K) hv
    rw [Semiring.natCast_succ] at huc hvc
    unfold absK bit
    split <;> grind
  · have hz:G.adj u v=false:=Bool.eq_false_iff.mpr ha
    have hz':G.adj v u=false:=by rwa [G.symm v u]
    have hmap:(fun r=>bit (K:=K) (cutPair G hG x u v r)+bit (cutPair G hG x v u r))=(fun _=>0):=by
      funext r; simp [cutPair,hz,hz',bit]; grind
    rw [hmap,sumRange_const,hz]
    simp [bit]
    grind

theorem all_threshold_cuts (G:Graph n) (hG:connected G) (x:Fin n) (R:Nat)
    (hR:∀w,dist G hG x w≤R):
    2*sumRange R (fun r=>boundary (K:=K) G (ball G hG x r))≤incidence G := by
  have h:=sumFin_mono (fun u=>sumFin (fun v=>sumRange R (fun r=>bit (K:=K) (cutPair G hG x u v r)+bit (cutPair G hG x v u r))))
     (fun u=>degree G u) (fun u=>sumFin_mono _ _ (fun v=>pair_charged_once G hG x u v R hR))
  have hmap:(fun u=>sumFin (fun v=>sumRange R (fun r=>bit (K:=K) (cutPair G hG x u v r)+bit (cutPair G hG x v u r)))) =
      (fun u=>sumRange R (fun r=>sumFin (fun v=>bit (K:=K) (cutPair G hG x u v r)+bit (cutPair G hG x v u r)))) := by
    funext u; exact mixed_sum_comm n R _
  rw [hmap,mixed_sum_comm] at h
  have hmap2:(fun r=>sumFin (fun u=>sumFin (fun v=>bit (K:=K) (cutPair G hG x u v r)+bit (cutPair G hG x v u r))))=
      (fun r=>2*boundary G (ball G hG x r)):=by
    funext r
    simp only [sumFin_add]
    have hs:sumFin (fun u=>sumFin (fun v=>bit (K:=K) (cutPair G hG x v u r)))=
        sumFin (fun u=>sumFin (fun v=>bit (K:=K) (cutPair G hG x u v r))) := sumFin_comm _
    rw [hs]
    unfold boundary cutPair
    grind
  rw [hmap2,sumRange_scale] at h
  exact h
theorem concentration_incidence (G:Graph n) (hG:connected G) (α:K) (he:expansion G α)
    (x:Fin n):∃f:Nat,α*sumFin (fun y=>absK ((dist G hG x y:K)-(f:K)))≤incidence G/2 := by
  obtain ⟨R,hR⟩:=dist_bounded G hG x
  have hfull:=B_full (K:=K) G hG x R hR
  have hn:0≤(n:K):=by simpa only [Semiring.natCast_zero] using (natCast_le (K:=K) (Nat.zero_le n))
  have hEx:∃r:Nat,(n:K)≤2*B G hG x r:=⟨R,by rw [hfull];grind⟩
  obtain ⟨f,hf,hmin⟩:=nat_minimum (fun r:Nat=>(n:K)≤2*B G hG x r) hEx
  have hfR:f≤R:=hmin R (by rw [hfull];grind)
  refine ⟨f,?_⟩
  have hmap:(fun y=>absK ((dist G hG x y:K)-(f:K)))=(fun y=>sumRange R (fun r=>threshold (dist G hG x y) f r)) := by
    funext y
    exact abs_threshold R _ f (hR y) hfR
  rw [hmap,mixed_sum_comm]
  have hmap2:(fun r=>sumFin (fun y=>threshold (K:=K) (dist G hG x y) f r))=
     (fun r=>if r<f then B G hG x r else (n:K)-B G hG x r):=by funext r;exact threshold_ball_sum G hG x r f
  rw [hmap2,←sumRange_scale]
  have hstep:∀r:Nat,r<R→α*(if r<f then B G hG x r else (n:K)-B G hG x r)≤boundary G (ball G hG x r) := by
    intro r hr
    by_cases hh:r<f
    · rw [if_pos hh]
      have hsmall:2*B (K:=K) G hG x r≤(n:K):=by
        by_cases hbig:(n:K)≤2*B G hG x r
        · have heq:=hmin r hbig
          omega
        · grind
      exact he _ hsmall
    · rw [if_neg hh]
      have hmono:=B_mono (K:=K) G hG x f r (by omega)
      have hlarge:(n:K)≤2*B (K:=K) G hG x r:=by grind
      have hv:=volume_compl (K:=K) (ball G hG x r)
      have hb:=boundary_symm (K:=K) G (ball G hG x r)
      have hsmall:2*volume (K:=K) (fun u=> !ball G hG x r u)≤(n:K):=by
        rw [hv]
        change (n:K)≤2*volume (K:=K) (ball G hG x r) at hlarge
        grind
      have hex:=he _ hsmall
      rwa [hv,hb] at hex
  have hs:=sumRange_mono R _ _ hstep
  have hcut:=all_threshold_cuts (K:=K) G hG x R hR
  have htwo:0≤(2:K)⁻¹:=inv_nonneg _ (by grind)
  have h:=mul_le_right hcut htwo
  have hne:(2:K)≠0:=by grind
  have hcan:=Field.mul_inv_cancel hne
  have hcut':sumRange R (fun r=>boundary (K:=K) G (ball G hG x r))≤incidence G/2 := by
    rw [Field.div_eq_mul_inv]
    calc
      _ = (2*sumRange R (fun r=>boundary (K:=K) G (ball G hG x r)))*(2:K)⁻¹ := by
        rw [show (2*sumRange R (fun r=>boundary (K:=K) G (ball G hG x r)))*(2:K)⁻¹ = sumRange R (fun r=>boundary (K:=K) G (ball G hG x r))*(2*(2:K)⁻¹) by grind,hcan];grind
      _ ≤ _ := h
  exact Std.le_trans hs hcut'

theorem expander_bound_incidence (G:Graph n) (hG:connected G) (hn:0<n) (α:K)
    (ha:0<α) (he:expansion G α):
    sumFin (fun x=>sumFin (fun y=>sumFin (fun z=>sumFin (fp (fun u v=>(dist G hG u v:K)) x y z))))/(n:K)^4≤3*(incidence G/2)/((n:K)*α) := by
  let g:Fin n→Fin n→K:=fun u v=>(dist G hG u v:K)
  let fNat:Fin n→Nat:=fun x=>Classical.choose (concentration_incidence G hG α he x)
  let f:Fin n→K:=fun x=>(fNat x:K)
  have hf:∀x,α*sumFin (fun y=>absK (g x y-f x))≤incidence G/2 := by
    intro x
    exact Classical.choose_spec (concentration_incidence G hG α he x)
  have hα:α≠0:=by intro hz;rw [hz] at ha;grind
  have hαi:=inv_nonneg α ha
  have hαcan:=Field.mul_inv_cancel hα
  have hrow:=sumFin_mono _ _ hf
  rw [sumFin_scale,sumFin_const] at hrow
  have hrow':sumFin (fun x=>sumFin (fun y=>absK (g x y-f x)))≤(n:K)*(incidence G/2)/α := by
    have hh:=mul_le_left hrow hαi
    calc
      _=α⁻¹*(α*sumFin (fun x=>sumFin (fun y=>absK (g x y-f x)))) := by rw [show α⁻¹*(α*sumFin (fun x=>sumFin (fun y=>absK (g x y-f x))))=(α*α⁻¹)*sumFin (fun x=>sumFin (fun y=>absK (g x y-f x))) by grind,hαcan];grind
      _ ≤ α⁻¹*((n:K)*(incidence G/2)) := hh
      _ = _ := by grind
  have hsym:∀u v,g u v=g v u:=by intro u v;unfold g;rw [dist_symm G hG u v]
  have hcent:=centered_total g f hsym
  have hbound:=total_fp_bound g f
  have hnK:(0:K)<(n:K) := by
    cases n with
    | zero=>omega
    | succ n=>
      rw [Semiring.natCast_succ]
      have h:0≤(n:K):=by simpa only [Semiring.natCast_zero] using (natCast_le (K:=K) (Nat.zero_le n))
      grind
  have hn2:=sq_pos _ hnK
  have hc:0≤(3:K)*(n:K)^2:=by
    have hh:=mul_le_right (a:=(0:K)) (b:=3) (c:=(n:K)^2) (by grind) (by grind)
    grind
  have hscaled:=mul_le_left (Std.le_trans hcent hrow') hc
  have hsum:=Std.le_trans hbound hscaled
  have hn4:(0:K)<(n:K)^4:=by
    have h:=sq_pos _ hn2
    have heq:(((n:K)^2)^2)=(n:K)^4:=by grind
    rwa [heq] at h
  have hn4ne:(n:K)^4≠0:=by intro hz;rw [hz] at hn4;grind
  have hinv:=inv_nonneg _ hn4
  have hcan:=Field.mul_inv_cancel hn4ne
  have hfin:=mul_le_right hsum hinv
  change sumFin (fun x=>sumFin (fun y=>sumFin (fun z=>sumFin (fp g x y z))))/(n:K)^4≤3*(incidence G/2)/((n:K)*α)
  rw [Field.div_eq_mul_inv]
  refine Std.le_trans hfin ?_
  have hnne:(n:K)≠0:=by intro hz;rw [hz] at hnK;grind
  have hncan:=Field.mul_inv_cancel hnne
  have hfinal:(3*(n:K)^2*((n:K)*(incidence G/2)/α))*((n:K)^4)⁻¹ =
      (3*(incidence G/2)/((n:K)*α))*((n:K)^4*((n:K)^4)⁻¹) := by
    have hmul:((n:K)*α)≠0:=by grind
    have hinvmul:((n:K)*α)⁻¹=(n:K)⁻¹*α⁻¹ := by
      have h1:=Field.mul_inv_cancel hmul
      have h2:((n:K)*α)*((n:K)⁻¹*α⁻¹)=1 := by calc
        _ = ((n:K)*(n:K)⁻¹)*(α*α⁻¹) := by grind
        _ = 1 := by rw [hncan,hαcan];grind
      calc
        _ = ((n:K)*α)⁻¹*(((n:K)*α)*((n:K)⁻¹*α⁻¹)) := by rw [h2];grind
        _ = _ := by grind
    simp only [Field.div_eq_mul_inv,hinvmul]
    have heq:(n:K)^4*(n:K)⁻¹=(n:K)^3:=by
      calc
        _ = (n:K)^3*((n:K)*(n:K)⁻¹) := by grind
        _ = _ := by rw [hncan];grind
    grind
  rw [hfinal,hcan]
  grind

theorem expander_avg_fp_half (G:Graph n) (hG:connected G) (hn:0<n) (d α:K)
    (ha:0<α) (hd:∀v,degree G v≤d) (he:expansion G α):
    sumFin (fun x=>sumFin (fun y=>sumFin (fun z=>sumFin (fp (fun u v=>(dist G hG u v:K)) x y z))))/(n:K)^4≤3*d/(2*α) := by
  refine Std.le_trans (expander_bound_incidence G hG hn α ha he) ?_
  have hd':incidence (K:=K) G≤(n:K)*d := by
    unfold incidence
    have h:=sumFin_mono (fun u=>degree (K:=K) G u) (fun _=>d) hd
    rwa [sumFin_const] at h
  have hnK:(0:K)<(n:K) := by
    cases n with
    | zero=>omega
    | succ n=>
      rw [Semiring.natCast_succ]
      have h:0≤(n:K):=by simpa only [Semiring.natCast_zero] using (natCast_le (K:=K) (Nat.zero_le n))
      grind
  have hp:(0:K)<(n:K)*α:=OrderedRing.mul_pos hnK ha
  have htwo:0<(2:K):=by grind
  have hαne:α≠0:=by grind
  have hnne:(n:K)≠0:=by grind
  have h2ne:(2:K)≠0:=by grind
  have hpne:((n:K)*α)≠0:=by grind
  have h2ane:((2:K)*α)≠0:=by grind
  have hncan:=Field.mul_inv_cancel hnne
  have hαcan:=Field.mul_inv_cancel hαne
  have h2can:=Field.mul_inv_cancel h2ne
  have hpcan:=Field.mul_inv_cancel hpne
  have h2acan:=Field.mul_inv_cancel h2ane
  have h:=mul_le_right hd' (inv_nonneg (2:K) htwo)
  have h':=mul_le_left h (show (0:K)≤3 by grind)
  have h'':=mul_le_right h' (inv_nonneg _ hp)
  simp only [Field.div_eq_mul_inv]
  refine Std.le_trans h'' ?_
  have hcancel:(n:K)*((n:K)*α)⁻¹=α⁻¹ := by
    calc
      _ = ((n:K)*((n:K)*α)⁻¹)*(α*α⁻¹) := by rw [hαcan];grind
      _ = (((n:K)*α)*((n:K)*α)⁻¹)*α⁻¹ := by grind
      _ = _ := by rw [hpcan];grind
  have hcancel2:(2:K)⁻¹*α⁻¹=((2:K)*α)⁻¹:=by
    calc
      _ = ((2:K)⁻¹*α⁻¹)*(((2:K)*α)*((2:K)*α)⁻¹) := by rw [h2acan];grind
      _ = ((2:K)*(2:K)⁻¹)*(α*α⁻¹)*((2:K)*α)⁻¹ := by grind
      _ = _ := by rw [h2can,hαcan];grind
  calc
    _ = (3*d)*((2:K)⁻¹*((n:K)*((n:K)*α)⁻¹)) := by grind
    _ ≤ _ := by rw [hcancel,hcancel2]; exact Std.le_refl _
    
end GilbertQ8Sharp
#print axioms GilbertQ8Sharp.pair_charged_once
#print axioms GilbertQ8Sharp.all_threshold_cuts

#print axioms GilbertQ8Sharp.concentration_incidence
#print axioms GilbertQ8Sharp.expander_bound_incidence

#print axioms GilbertQ8Sharp.expander_avg_fp_half
