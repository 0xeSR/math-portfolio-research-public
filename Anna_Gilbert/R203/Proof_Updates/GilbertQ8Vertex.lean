import GilbertQ8
namespace GilbertQ8Vertex
open Lean.Grind GilbertQ8
open GilbertQ7Core (sumFin sumFin_const sumFin_add sumFin_scale sumFin_mono sumFin_nonneg sumFin_comm absK mul_le_left mul_le_right inv_nonneg sq_pos natCast_le nat_minimum)
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
def outer (G:Graph n) (U:Fin n→Bool) (v:Fin n):Bool :=
  !U v && (List.finRange n).any (fun u=>U u && G.adj u v)
def vertexExpansion (G:Graph n) (h:K):Prop :=
  ∀U:Fin n→Bool, 2*volume U≤(n:K)→h*volume U≤volume (outer G U)

theorem outer_spec (G:Graph n) (U:Fin n→Bool) (v:Fin n) :
    outer G U v=true ↔ U v=false ∧ ∃ u:Fin n,U u=true ∧ G.adj u v=true := by
  simp [outer,List.any_eq_true]

theorem outer_ball (G:Graph n) (hG:connected G) (x v:Fin n) (r:Nat)
    (hv:outer G (ball G hG x r) v=true) :
    ball G hG x r v=false ∧ ball G hG x (r+1) v=true := by
  obtain ⟨h, u,hu,ha⟩:=(outer_spec G _ v).mp hv
  exact ⟨h,ball_step G hG x u v r hu ha⟩

theorem outer_compl_ball (G:Graph n) (hG:connected G) (x v:Fin n) (r:Nat)
    (hv:outer G (fun u=> !ball G hG x (r+1) u) v=true) :
    ball G hG x r v=false ∧ ball G hG x (r+1) v=true := by
  obtain ⟨h,u,hu,ha⟩:=(outer_spec G _ v).mp hv
  have h1:ball G hG x (r+1) v=true:=by simpa using h
  have h2:ball G hG x r v=false:=by
    by_cases hv':ball G hG x r v=true
    · have hs:=ball_step G hG x v u r hv' (by rwa [G.symm v u])
      rw [hs] at hu
      contradiction
    · exact Bool.eq_false_iff.mpr hv'
  exact ⟨h2,h1⟩

theorem shell_volume (G:Graph n) (hG:connected G) (x:Fin n) (r:Nat)
    (U:Fin n→Bool) (hu:∀v,U v=true→ball G hG x r v=false ∧ ball G hG x (r+1) v=true):
    volume (K:=K) U≤B G hG x (r+1)-B G hG x r := by
  have h:∀v:Fin n,bit (K:=K) (U v)≤bit (ball G hG x (r+1) v)-bit (ball G hG x r v) := by
    intro v
    by_cases hv:U v=true
    · obtain ⟨h1,h2⟩:=hu v hv
      rw [hv,h1,h2]
      simp [bit]
      grind
    · have hv0:U v=false:=Bool.eq_false_iff.mpr hv
      rw [hv0]
      by_cases h1:ball G hG x r v=true
      · rw [h1,ball_mono G hG x r (r+1) (by omega) v h1]
        simp [bit]
        grind
      · have h0:ball G hG x r v=false:=Bool.eq_false_iff.mpr h1
        rw [h0]
        have hh:=bit_nonneg (K:=K) (ball G hG x (r+1) v)
        simp [bit]
        grind
  have hh:=sumFin_mono _ _ h
  have hm:(fun v:Fin n=>bit (K:=K) (ball G hG x (r+1) v)-bit (ball G hG x r v))=
      (fun v=>bit (K:=K) (ball G hG x (r+1) v)+(-1:K)*bit (ball G hG x r v)):=by
    funext v;grind
  rw [hm,sumFin_add,sumFin_scale] at hh
  unfold B volume
  grind

theorem vertex_growth_small (G:Graph n) (hG:connected G) (h:K) (he:vertexExpansion G h)
    (x:Fin n) (r:Nat) (hr:2*B (K:=K) G hG x r≤(n:K)):
    h*B G hG x r≤B G hG x (r+1)-B G hG x r :=
  Std.le_trans (he _ hr) (shell_volume G hG x r _ (fun v hv=>outer_ball G hG x v r hv))

theorem vertex_growth_large (G:Graph n) (hG:connected G) (h:K) (he:vertexExpansion G h)
    (x:Fin n) (r:Nat) (hr:(n:K)≤2*B (K:=K) G hG x (r+1)):
    h*((n:K)-B G hG x (r+1))≤B G hG x (r+1)-B G hG x r := by
  have hc:=volume_compl (K:=K) (ball G hG x (r+1))
  have hh:2*volume (K:=K) (fun u=> !ball G hG x (r+1) u)≤(n:K):=by
    rw [hc];change 2*((n:K)-B G hG x (r+1))≤(n:K);grind
  have hv:=he _ hh
  rw [hc] at hv
  exact Std.le_trans hv (shell_volume G hG x r _ (fun v h=>outer_compl_ball G hG x v r h))

theorem concentration_vertex (G:Graph n) (hG:connected G) (h:K) (he:vertexExpansion G h)
    (hh:0<h) (x:Fin n):∃f:Nat,h*sumFin (fun y=>absK ((dist G hG x y:K)-(f:K)))≤(1+h)*(n:K) := by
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
  let P:Nat→K:=fun r=>if r≤f then B G hG x r else B G hG x (r-1)+h*((n:K)-B G hG x f)
  have hstep:∀r:Nat,r<R→h*(if r<f then B G hG x r else (n:K)-B G hG x r)≤P (r+1)-P r := by
    intro r hr
    by_cases hlt:r<f
    · have hrf:r≤f:=by omega
      have hsrf:r+1≤f:=by omega
      simp only [P,if_pos hlt,if_pos hrf,if_pos hsrf]
      have hsmall:2*B (K:=K) G hG x r≤(n:K):=by
        by_cases hbig:(n:K)≤2*B G hG x r
        · have heq:=hmin r hbig
          omega
        · grind
      exact vertex_growth_small G hG h he x r hsmall
    · rw [if_neg hlt]
      by_cases heq:r=f
      · subst r
        have hnot:¬f+1≤f:=by omega
        simp only [P,if_pos (Nat.le_refl f),if_neg hnot,Nat.add_sub_cancel]
        grind
      · have hgt:f<r:=by omega
        have hnot:¬r≤f:=by omega
        have hnot':¬r+1≤f:=by omega
        simp only [P,if_neg hnot,if_neg hnot',Nat.add_sub_cancel]
        have hmono:=B_mono (K:=K) G hG x f r (by omega)
        have hlarge:(n:K)≤2*B (K:=K) G hG x r:=by grind
        have hprev:(r-1)+1=r:=by omega
        have hg:=vertex_growth_large G hG h he x (r-1) (by rw [hprev];exact hlarge)
        rw [hprev] at hg
        grind
  have hs:=sumRange_mono R _ _ hstep
  rw [sumRange_telescope] at hs
  have hp0:0≤P 0:=by
    simp only [P,if_pos (Nat.zero_le f)]
    exact volume_nonneg _
  have hpR:P R≤(1+h)*(n:K):=by
    by_cases hle:R≤f
    · simp only [P,if_pos hle]
      have hv:=volume_le (K:=K) (ball G hG x R)
      have hhn:0≤h*(n:K):=OrderedRing.mul_nonneg (by grind) hn
      change B (K:=K) G hG x R≤(1+h)*(n:K)
      change B (K:=K) G hG x R≤(n:K) at hv
      grind
    · simp only [P,if_neg hle]
      have hv:=volume_le (K:=K) (ball G hG x (R-1))
      have hv0:=volume_nonneg (K:=K) (ball G hG x f)
      change B (K:=K) G hG x (R-1)≤(n:K) at hv
      change 0≤B (K:=K) G hG x f at hv0
      have hprod:=mul_le_left (show (n:K)-B G hG x f≤(n:K) by grind) (show 0≤h by grind)
      grind
  exact Std.le_trans hs (by grind)

theorem vertex_expander_avg_fp (G:Graph n) (hG:connected G) (hn:0<n) (h:K)
    (hh:0<h) (he:vertexExpansion G h):
    sumFin (fun x=>sumFin (fun y=>sumFin (fun z=>sumFin (fp (fun u v=>(dist G hG u v:K)) x y z))))/(n:K)^4≤3*(1+h)/h := by
  let g:Fin n→Fin n→K:=fun u v=>(dist G hG u v:K)
  let fNat:Fin n→Nat:=fun x=>Classical.choose (concentration_vertex G hG h he hh x)
  let f:Fin n→K:=fun x=>(fNat x:K)
  have hf:∀x,h*sumFin (fun y=>absK (g x y-f x))≤(1+h)*(n:K) := by
    intro x
    exact Classical.choose_spec (concentration_vertex G hG h he hh x)
  have hα:h≠0:=by intro hz;rw [hz] at hh;grind
  have hαi:=inv_nonneg h hh
  have hαcan:=Field.mul_inv_cancel hα
  have hrow:=sumFin_mono _ _ hf
  rw [sumFin_scale,sumFin_const] at hrow
  have hrow':sumFin (fun x=>sumFin (fun y=>absK (g x y-f x)))≤(n:K)*((1+h)*(n:K))/h := by
    have hh':=mul_le_left hrow hαi
    calc
      _=h⁻¹*(h*sumFin (fun x=>sumFin (fun y=>absK (g x y-f x)))) := by rw [show h⁻¹*(h*sumFin (fun x=>sumFin (fun y=>absK (g x y-f x))))=(h*h⁻¹)*sumFin (fun x=>sumFin (fun y=>absK (g x y-f x))) by grind,hαcan];grind
      _ ≤ h⁻¹*((n:K)*((1+h)*(n:K))) := hh'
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
  change sumFin (fun x=>sumFin (fun y=>sumFin (fun z=>sumFin (fp g x y z))))/(n:K)^4≤3*(1+h)/h
  rw [Field.div_eq_mul_inv]
  refine Std.le_trans hfin ?_
  have heq:(n:K)^2*((n:K)*((1+h)*(n:K)))=(1+h)*(n:K)^4:=by grind
  calc
    (3*(n:K)^2*((n:K)*((1+h)*(n:K))/h))*((n:K)^4)⁻¹ = (3*(1+h)/h)*((n:K)^4*((n:K)^4)⁻¹) := by grind
    _≤3*(1+h)/h := by rw [hcan];grind
theorem concentration_vertex_half (G:Graph n) (hG:connected G) (h:K) (he:vertexExpansion G h)
    (hh:0<h) (x:Fin n):∃f:Nat,h*sumFin (fun y=>absK ((dist G hG x y:K)-(f:K)))≤(1+h/2)*(n:K) := by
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
  let P:Nat→K:=fun r=>if r≤f then B G hG x r else B G hG x (r-1)+h*((n:K)-B G hG x f)
  have hstep:∀r:Nat,r<R→h*(if r<f then B G hG x r else (n:K)-B G hG x r)≤P (r+1)-P r := by
    intro r hr
    by_cases hlt:r<f
    · have hrf:r≤f:=by omega
      have hsrf:r+1≤f:=by omega
      simp only [P,if_pos hlt,if_pos hrf,if_pos hsrf]
      have hsmall:2*B (K:=K) G hG x r≤(n:K):=by
        by_cases hbig:(n:K)≤2*B G hG x r
        · have heq:=hmin r hbig
          omega
        · grind
      exact vertex_growth_small G hG h he x r hsmall
    · rw [if_neg hlt]
      by_cases heq:r=f
      · subst r
        have hnot:¬f+1≤f:=by omega
        simp only [P,if_pos (Nat.le_refl f),if_neg hnot,Nat.add_sub_cancel]
        grind
      · have hgt:f<r:=by omega
        have hnot:¬r≤f:=by omega
        have hnot':¬r+1≤f:=by omega
        simp only [P,if_neg hnot,if_neg hnot',Nat.add_sub_cancel]
        have hmono:=B_mono (K:=K) G hG x f r (by omega)
        have hlarge:(n:K)≤2*B (K:=K) G hG x r:=by grind
        have hprev:(r-1)+1=r:=by omega
        have hg:=vertex_growth_large G hG h he x (r-1) (by rw [hprev];exact hlarge)
        rw [hprev] at hg
        grind
  have hs:=sumRange_mono R _ _ hstep
  rw [sumRange_telescope] at hs
  have hp0:0≤P 0:=by
    simp only [P,if_pos (Nat.zero_le f)]
    exact volume_nonneg _
  have htwo:0<(2:K):=by grind
  have hi:=inv_nonneg (2:K) htwo
  have hcan2:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
  have hhalf:(n:K)-B G hG x f≤(n:K)/2 := by
    have hlin:2*((n:K)-B G hG x f)≤(n:K):=by grind
    have hmul:=mul_le_right hlin hi
    rw [Field.div_eq_mul_inv]
    calc
      _ = ((n:K)-B G hG x f)*(2*(2:K)⁻¹) := by rw [hcan2];grind
      _ = (2*((n:K)-B G hG x f))*(2:K)⁻¹ := by grind
      _ ≤ _ := hmul
  have hpR:P R≤(1+h/2)*(n:K):=by
    by_cases hle:R≤f
    · simp only [P,if_pos hle]
      have hv:=volume_le (K:=K) (ball G hG x R)
      have hhn:0≤(h/2)*(n:K):=by
        have hh':0≤h/2:=by rw [Field.div_eq_mul_inv];exact OrderedRing.mul_nonneg (by grind) hi
        exact OrderedRing.mul_nonneg hh' hn
      change B (K:=K) G hG x R≤(1+h/2)*(n:K)
      change B (K:=K) G hG x R≤(n:K) at hv
      grind
    · simp only [P,if_neg hle]
      have hv:=volume_le (K:=K) (ball G hG x (R-1))
      have hv0:=volume_nonneg (K:=K) (ball G hG x f)
      change B (K:=K) G hG x (R-1)≤(n:K) at hv
      change 0≤B (K:=K) G hG x f at hv0
      have hprod:=mul_le_left hhalf (show 0≤h by grind)
      have hprod':h*((n:K)-B G hG x f)≤(h/2)*(n:K):=by simpa only [Field.div_eq_mul_inv] using (Std.le_trans hprod (by rw [Field.div_eq_mul_inv];grind))
      grind
  exact Std.le_trans hs (by grind)

theorem vertex_expander_avg_fp_half (G:Graph n) (hG:connected G) (hn:0<n) (h:K)
    (hh:0<h) (he:vertexExpansion G h):
    sumFin (fun x=>sumFin (fun y=>sumFin (fun z=>sumFin (fp (fun u v=>(dist G hG u v:K)) x y z))))/(n:K)^4≤3*(1+h/2)/h := by
  let g:Fin n→Fin n→K:=fun u v=>(dist G hG u v:K)
  let fNat:Fin n→Nat:=fun x=>Classical.choose (concentration_vertex_half G hG h he hh x)
  let f:Fin n→K:=fun x=>(fNat x:K)
  have hf:∀x,h*sumFin (fun y=>absK (g x y-f x))≤(1+h/2)*(n:K) := by
    intro x
    exact Classical.choose_spec (concentration_vertex_half G hG h he hh x)
  have hα:h≠0:=by intro hz;rw [hz] at hh;grind
  have hαi:=inv_nonneg h hh
  have hαcan:=Field.mul_inv_cancel hα
  have hrow:=sumFin_mono _ _ hf
  rw [sumFin_scale,sumFin_const] at hrow
  have hrow':sumFin (fun x=>sumFin (fun y=>absK (g x y-f x)))≤(n:K)*((1+h/2)*(n:K))/h := by
    have hh':=mul_le_left hrow hαi
    calc
      _=h⁻¹*(h*sumFin (fun x=>sumFin (fun y=>absK (g x y-f x)))) := by rw [show h⁻¹*(h*sumFin (fun x=>sumFin (fun y=>absK (g x y-f x))))=(h*h⁻¹)*sumFin (fun x=>sumFin (fun y=>absK (g x y-f x))) by grind,hαcan];grind
      _ ≤ h⁻¹*((n:K)*((1+h/2)*(n:K))) := hh'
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
  change sumFin (fun x=>sumFin (fun y=>sumFin (fun z=>sumFin (fp g x y z))))/(n:K)^4≤3*(1+h/2)/h
  rw [Field.div_eq_mul_inv]
  refine Std.le_trans hfin ?_
  have heq:(n:K)^2*((n:K)*((1+h/2)*(n:K)))=(1+h/2)*(n:K)^4:=by grind
  calc
    (3*(n:K)^2*((n:K)*((1+h/2)*(n:K))/h))*((n:K)^4)⁻¹ = (3*(1+h/2)/h)*((n:K)^4*((n:K)^4)⁻¹) := by grind
    _≤3*(1+h/2)/h := by rw [hcan];grind
end GilbertQ8Vertex
#print axioms GilbertQ8Vertex.outer_spec
#print axioms GilbertQ8Vertex.outer_ball
#print axioms GilbertQ8Vertex.outer_compl_ball
#print axioms GilbertQ8Vertex.shell_volume
#print axioms GilbertQ8Vertex.vertex_growth_small
#print axioms GilbertQ8Vertex.vertex_growth_large
#print axioms GilbertQ8Vertex.concentration_vertex
#print axioms GilbertQ8Vertex.vertex_expander_avg_fp

#print axioms GilbertQ8Vertex.concentration_vertex_half
#print axioms GilbertQ8Vertex.vertex_expander_avg_fp_half
