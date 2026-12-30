import GilbertQ7Fit
namespace GilbertQ8
open Lean.Grind
open GilbertQ7Core (sumFin sumFin_const sumFin_add sumFin_scale sumFin_mono sumFin_nonneg sumFin_comm sumList_mono sumList_const sumList_add sumList_scale sum_append_generic absK abs_nonneg abs_bound abs_add mul_le_left mul_le_right inv_nonneg sq_pos natCast_le nat_minimum)
structure Graph (n:Nat) where
  adj:Fin n→Fin n→Bool
  symm:∀u v,adj u v=adj v u
  loopless:∀u,adj u u=false
inductive Walk {n:Nat} (G:Graph n):Fin n→Fin n→Type
  | nil (u:Fin n):Walk G u u
  | cons {u v w:Fin n}:G.adj u v=true→Walk G v w→Walk G u w
namespace Walk
def len : Walk G u v→Nat
  | .nil _=>0
  | .cons _ p=>p.len+1
def append (p:Walk G u v) (q:Walk G v w):Walk G u w := match p with
  | .nil _=>q
  | .cons h p=>.cons h (p.append q)
theorem len_append (p:Walk G u v) (q:Walk G v w):(p.append q).len=p.len+q.len := by
  induction p with
  | nil=>simp [append,len]
  | cons h p ih=>simp [append,len,ih];omega
def reverse (p:Walk G u v):Walk G v u := match p with
  | .nil _=>.nil _
  | .cons h p=>p.reverse.append (.cons (by rw [G.symm];exact h) (.nil _))
theorem len_reverse (p:Walk G u v):p.reverse.len=p.len := by
  induction p with
  | nil=>rfl
  | cons h p ih=>simp [reverse,len_append,ih,len]
end Walk
def connected (G:Graph n):Prop:=∀u v,Nonempty (Walk G u v)
noncomputable def dist (G:Graph n) (hG:connected G) (u v:Fin n):Nat :=
  Classical.choose (nat_minimum (fun r=>∃p:Walk G u v,p.len=r) (by obtain ⟨p⟩:=hG u v;exact ⟨p.len,p,rfl⟩))
theorem dist_spec (G:Graph n) (hG:connected G) (u v:Fin n):
    (∃p:Walk G u v,p.len=dist G hG u v)∧∀p:Walk G u v,dist G hG u v≤p.len := by
  have hh:=Classical.choose_spec (nat_minimum (fun r=>∃p:Walk G u v,p.len=r) (by obtain ⟨p⟩:=hG u v;exact ⟨p.len,p,rfl⟩))
  exact ⟨hh.1,fun p=>hh.2 p.len ⟨p,rfl⟩⟩
theorem dist_self (G:Graph n) (hG:connected G) (u:Fin n):dist G hG u u=0 := by
  have h:=(dist_spec G hG u u).2 (.nil u)
  exact Nat.le_zero.mp h
theorem dist_symm (G:Graph n) (hG:connected G) (u v:Fin n):dist G hG u v=dist G hG v u := by
  obtain ⟨p,hp⟩:=(dist_spec G hG u v).1
  obtain ⟨q,hq⟩:=(dist_spec G hG v u).1
  have h1:=(dist_spec G hG v u).2 p.reverse
  have h2:=(dist_spec G hG u v).2 q.reverse
  rw [Walk.len_reverse,hp] at h1
  rw [Walk.len_reverse,hq] at h2
  omega
theorem dist_triangle (G:Graph n) (hG:connected G) (u v w:Fin n):
    dist G hG u w≤dist G hG u v+dist G hG v w := by
  obtain ⟨p,hp⟩:=(dist_spec G hG u v).1
  obtain ⟨q,hq⟩:=(dist_spec G hG v w).1
  have hh:=(dist_spec G hG u w).2 (p.append q)
  rw [Walk.len_append,hp,hq] at hh
  exact hh
theorem dist_adj (G:Graph n) (hG:connected G) (u v:Fin n) (h:G.adj u v=true):
    dist G hG u v≤1 := by
  exact (dist_spec G hG u v).2 (.cons h (.nil _))
theorem list_nat_bound {α:Type} (L:List α) (f:α→Nat):∀x∈L,f x≤(L.map f).sum := by
  induction L with
  | nil=>intro x hx;simp at hx
  | cons x L ih=>
    intro y hy
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hy with he|he
    · subst y;omega
    · have hh:=ih y he;omega
theorem dist_bounded (G:Graph n) (hG:connected G) (u:Fin n):∃R:Nat,∀v,dist G hG u v≤R :=
  ⟨_,fun v=>list_nat_bound (List.finRange n) (dist G hG u) v (List.mem_finRange _)⟩

section Ordered
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
def bit (b:Bool):K:=if b then 1 else 0
theorem bit_nonneg (b:Bool):0≤bit (K:=K) b := by cases b <;> simp [bit] <;> grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bit_not (b:Bool):bit (K:=K) (!b)=1-bit b := by cases b <;> simp [bit] <;> grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bit_and (a b:Bool):bit (K:=K) (a&&b)=bit a*bit b := by cases a <;> cases b <;> simp [bit] <;> grind
def volume {n:Nat} (U:Fin n→Bool):K := sumFin (fun u=>bit (U u))
def degree (G:Graph n) (u:Fin n):K:=sumFin (fun v=>bit (G.adj u v))
def boundary (G:Graph n) (U:Fin n→Bool):K:=
  sumFin (fun u=>sumFin (fun v=>bit (U u && G.adj u v && !U v)))
def expansion (G:Graph n) (α:K):Prop:=
  ∀U:Fin n→Bool, 2*volume U≤(n:K)→α*volume U≤boundary G U
theorem volume_nonneg {n:Nat} (U:Fin n→Bool):0≤volume (K:=K) U:=sumFin_nonneg _ (fun _=>bit_nonneg _)
theorem volume_le {n:Nat} (U:Fin n→Bool):volume (K:=K) U≤(n:K) := by
  have h:=sumFin_mono (fun u=>bit (K:=K) (U u)) (fun _=>1) (fun i=>by cases U i <;> simp [bit] <;> grind)
  rw [sumFin_const] at h
  unfold volume
  grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem volume_compl {n:Nat} (U:Fin n→Bool):volume (K:=K) (fun u=> !U u)=(n:K)-volume U := by
  unfold volume
  have hh:(fun u=>bit (K:=K) (!U u))=(fun u=>1+(-1:K)*bit (U u)):=by funext u;rw [bit_not];grind
  rw [hh,sumFin_add,sumFin_scale,sumFin_const]
  grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem boundary_symm (G:Graph n) (U:Fin n→Bool):boundary (K:=K) G (fun u=> !U u)=boundary G U := by
  unfold boundary
  rw [sumFin_comm]
  have h:(fun u=>sumFin (fun v=>bit (K:=K) (!U v && G.adj v u && !(!U u))))=
      (fun u=>sumFin (fun v=>bit (K:=K) (U u && G.adj u v && !U v))) := by
    funext u
    congr 1
    funext v
    rw [G.symm v u]
    cases U u <;> cases U v <;> cases G.adj u v <;> rfl
  rw [h]
noncomputable def ball (G:Graph n) (hG:connected G) (x:Fin n) (r:Nat) (y:Fin n):Bool := decide (dist G hG x y≤r)
noncomputable def B (G:Graph n) (hG:connected G) (x:Fin n) (r:Nat):K := volume (ball G hG x r)
theorem ball_mem (G:Graph n) (hG:connected G) (x y:Fin n) (r:Nat):
    ball G hG x r y=true↔dist G hG x y≤r := by simp [ball]
theorem ball_mono (G:Graph n) (hG:connected G) (x:Fin n) (r s:Nat) (h:r≤s):
    ∀y,ball G hG x r y=true→ball G hG x s y=true := by intro y hy;rw [ball_mem] at hy ⊢;omega
theorem ball_step (G:Graph n) (hG:connected G) (x u v:Fin n) (r:Nat)
    (hu:ball G hG x r u=true) (h:G.adj u v=true):
    ball G hG x (r+1) v=true := by
  rw [ball_mem] at hu ⊢
  have h1:=dist_triangle G hG x u v
  have h2:=dist_adj G hG u v h
  omega
theorem B_mono (G:Graph n) (hG:connected G) (x:Fin n) (r s:Nat) (h:r≤s):
    B (K:=K) G hG x r≤B G hG x s := by
  unfold B volume
  apply sumFin_mono
  intro y
  by_cases hh:ball G hG x r y=true
  · rw [hh,ball_mono G hG x r s h y hh]
    grind
  · have hz:ball G hG x r y=false:=Bool.eq_false_iff.mpr hh
    rw [hz]
    exact bit_nonneg _
theorem boundary_bound (G:Graph n) (hG:connected G) (d:K)
    (hd:∀u,degree G u≤d) (x:Fin n) (r:Nat):
    boundary G (ball G hG x r)≤d*(B G hG x (r+1)-B G hG x r) := by
  let U:=ball G hG x r
  let V:=ball G hG x (r+1)
  unfold boundary
  rw [sumFin_comm]
  have h:∀v:Fin n,sumFin (fun u=>bit (K:=K) (U u&&G.adj u v&& !U v))≤d*(bit (V v)-bit (U v)) := by
    intro v
    by_cases hv:U v=true
    · have hv':V v=true:=ball_mono G hG x r (r+1) (by omega) v hv
      rw [hv,hv']
      have hh:(fun u=>bit (K:=K) (U u&&G.adj u v&& !true))=(fun _=>0):=by funext u;cases U u <;> cases G.adj u v <;> rfl
      rw [hh,sumFin_const]
      change (n:K)*0≤d*(1-1)
      grind
    · have hz:U v=false:=Bool.eq_false_iff.mpr hv
      by_cases hv':V v=true
      · rw [hz,hv']
        have hh:=sumFin_mono (fun u=>bit (K:=K) (U u&&G.adj u v&& !false)) (fun u=>bit (G.adj v u))
          (fun u=>by rw [G.symm v u];cases U u <;> cases G.adj u v <;> simp [bit] <;> grind)
        have hh' := hd v
        unfold degree at hh'
        change _≤d*(1-0)
        grind
      · have hv'0:V v=false:=Bool.eq_false_iff.mpr hv'
        rw [hz,hv'0]
        have he:(fun u=>bit (K:=K) (U u&&G.adj u v&& !false))=(fun _=>0) := by
          funext u
          by_cases hu:U u=true
          · by_cases hadj:G.adj u v=true
            · have hh:=ball_step G hG x u v r hu hadj
              have hf:V v=true:=hh
              rw [hv'0] at hf
              contradiction
            · have hh:G.adj u v=false:=Bool.eq_false_iff.mpr hadj
              rw [hh]
              cases U u <;> rfl
          · have hh:U u=false:=Bool.eq_false_iff.mpr hu
            rw [hh];rfl
        rw [he,sumFin_const]
        change (n:K)*0≤d*(0-0)
        grind
  have hh:=sumFin_mono _ _ h
  have hsum:(fun v=>d*(bit (V v)-bit (U v)))=(fun v=>d*bit (V v)+(-d)*bit (U v)):=by funext v;grind
  rw [hsum,sumFin_add,sumFin_scale,sumFin_scale] at hh
  change _≤d*(sumFin (fun v=>bit (V v))-sumFin (fun v=>bit (U v)))
  exact Std.le_trans hh (by grind)
theorem growth_small (G:Graph n) (hG:connected G) (d α:K) (hd:∀u,degree G u≤d) (he:expansion G α)
    (x:Fin n) (r:Nat) (h:2*B G hG x r≤(n:K)):
    α*B G hG x r≤d*(B G hG x (r+1)-B G hG x r) :=
  Std.le_trans (he _ h) (boundary_bound G hG d hd x r)
theorem growth_large (G:Graph n) (hG:connected G) (d α:K) (hd:∀u,degree G u≤d) (he:expansion G α)
    (x:Fin n) (r:Nat) (h:(n:K)≤2*B G hG x r):
    α*((n:K)-B G hG x r)≤d*(B G hG x (r+1)-B G hG x r) := by
  have hc:=volume_compl (K:=K) (ball G hG x r)
  have hh:2*volume (K:=K) (fun u=> !ball G hG x r u)≤(n:K) := by rw [hc];change 2*((n:K)-B G hG x r)≤(n:K);grind
  have h1:=he _ hh
  rw [hc,boundary_symm] at h1
  exact Std.le_trans h1 (boundary_bound G hG d hd x r)

def sumRange (R:Nat) (f:Nat→K):K:=((List.range R).map f).sum
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumRange_succ (R:Nat) (f:Nat→K):sumRange (R+1) f=sumRange R f+f R := by
  unfold sumRange
  rw [List.range_succ,List.map_append,sum_append_generic]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumRange_const (R:Nat) (c:K):sumRange R (fun _=>c)=(R:K)*c := by
  unfold sumRange
  rw [sumList_const,List.length_range]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumRange_add (R:Nat) (f g:Nat→K):sumRange R (fun i=>f i+g i)=sumRange R f+sumRange R g :=
  sumList_add _ _ _
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumRange_scale (R:Nat) (c:K) (f:Nat→K):sumRange R (fun i=>c*f i)=c*sumRange R f :=
  sumList_scale _ _ _
theorem sumRange_mono (R:Nat) (f g:Nat→K) (h:∀i,i<R→f i≤g i):
    sumRange R f≤sumRange R g := sumList_mono _ _ _ (fun i hi=>h i (List.mem_range.mp hi))
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumRange_telescope (R:Nat) (f:Nat→K):sumRange R (fun r=>f (r+1)-f r)=f R-f 0 := by
  induction R with
  | zero=>change 0=f 0-f 0;grind
  | succ R ih=>rw [sumRange_succ,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem natCast_sub {a b:Nat} (h:b≤a):((a-b:Nat):K)=(a:K)-(b:K):=by
  have he:a-b+b=a:=by omega
  have hh:=congrArg (fun n:Nat=>(n:K)) he
  rw [Semiring.natCast_add] at hh
  grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_threshold (R a:Nat):
    sumRange R (fun r=>bit (K:=K) (decide (a≤r)))=((R-a:Nat):K) := by
  induction R with
  | zero=>change 0=((0-a:Nat):K);rw [Nat.zero_sub,Semiring.natCast_zero]
  | succ R ih=>
    rw [sumRange_succ,ih]
    by_cases h:a≤R
    · have hh:R+1-a=(R-a)+1:=by omega
      rw [hh,Semiring.natCast_succ,show decide (a≤R)=true by simp [h]]
      rfl
    · have hh:R+1-a=0:=by omega
      have hhh:R-a=0:=by omega
      rw [hh,hhh,Semiring.natCast_zero,show decide (a≤R)=false by simp [h]]
      change (0:K)+0=0
      grind
def threshold (a f r:Nat):K:=if r<f then bit (decide (a≤r)) else 1-bit (decide (a≤r))
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem threshold_diff (a f r:Nat) (h:a≤f):
    threshold (K:=K) a f r=bit (decide (a≤r))-bit (decide (f≤r)) := by
  unfold threshold
  by_cases ha:a≤r <;> by_cases hf:f≤r <;> by_cases hrf:r<f <;>
    simp [ha,hf,hrf,bit] <;> first | omega | grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem threshold_diff_rev (a f r:Nat) (h:f≤a):
    threshold (K:=K) a f r=bit (decide (f≤r))-bit (decide (a≤r)) := by
  unfold threshold
  by_cases ha:a≤r <;> by_cases hf:f≤r <;> by_cases hrf:r<f <;>
    simp [ha,hf,hrf,bit] <;> first | omega | grind
theorem abs_threshold (R a f:Nat) (ha:a≤R) (hf:f≤R):
    absK ((a:K)-(f:K))=sumRange R (fun r=>threshold a f r) := by
  by_cases h:a≤f
  · have hh:(fun r=>threshold (K:=K) a f r)=(fun r=>bit (decide (a≤r))+(-1:K)*bit (decide (f≤r))) := by
      funext r;rw [threshold_diff a f r h];grind
    rw [hh,sumRange_add,sumRange_scale,sum_threshold,sum_threshold,natCast_sub ha,natCast_sub hf]
    have hc:=natCast_le (K:=K) h
    unfold absK
    split <;> grind
  · have h':f≤a:=by omega
    have hh:(fun r=>threshold (K:=K) a f r)=(fun r=>bit (decide (f≤r))+(-1:K)*bit (decide (a≤r))) := by
      funext r;rw [threshold_diff_rev a f r h'];grind
    rw [hh,sumRange_add,sumRange_scale,sum_threshold,sum_threshold,natCast_sub ha,natCast_sub hf]
    have hc:=natCast_le (K:=K) h'
    unfold absK
    split <;> grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mixed_sum_comm (n R:Nat) (f:Fin n→Nat→K):
    sumFin (fun i=>sumRange R (f i))=sumRange R (fun r=>sumFin (fun i=>f i r)) :=
  GilbertQ7Core.sumList_comm (List.finRange n) (List.range R) f
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem B_full (G:Graph n) (hG:connected G) (x:Fin n) (R:Nat) (h:∀v,dist G hG x v≤R):
    B (K:=K) G hG x R=(n:K) := by
  unfold B volume
  have hh:(fun u=>bit (K:=K) (ball G hG x R u))=(fun _=>1):=by funext u;rw [(ball_mem G hG x u R).mpr (h u)];rfl
  rw [hh,sumFin_const]
  grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem threshold_ball_sum (G:Graph n) (hG:connected G) (x:Fin n) (r f:Nat):
    sumFin (fun v=>threshold (K:=K) (dist G hG x v) f r)=
    if r<f then B G hG x r else (n:K)-B G hG x r := by
  by_cases h:r<f
  · have hmap:(fun v=>threshold (K:=K) (dist G hG x v) f r)=(fun v=>bit (ball G hG x r v)):=by funext v;simp [threshold,h,ball]
    rw [hmap,if_pos h]
    rfl
  · have hmap:(fun v=>threshold (K:=K) (dist G hG x v) f r)=(fun v=>1+(-1:K)*bit (ball G hG x r v)):=by
      funext v
      simp only [threshold,if_neg h,ball]
      grind
    rw [hmap,sumFin_add,sumFin_scale,sumFin_const,if_neg h]
    unfold B volume
    grind
theorem concentration (G:Graph n) (hG:connected G) (d α:K) (hd:∀u,degree G u≤d) (he:expansion G α)
    (hd0:0≤d) (x:Fin n):∃f:Nat,α*sumFin (fun y=>absK ((dist G hG x y:K)-(f:K)))≤d*(n:K) := by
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
  have hstep:∀r:Nat,r<R→α*(if r<f then B G hG x r else (n:K)-B G hG x r)≤d*(B G hG x (r+1)-B G hG x r) := by
    intro r hr
    by_cases hh:r<f
    · rw [if_pos hh]
      have hsmall:2*B (K:=K) G hG x r≤(n:K):=by
        by_cases hbig:(n:K)≤2*B G hG x r
        · have heq:=hmin r hbig
          omega
        · grind
      exact growth_small G hG d α hd he x r hsmall
    · rw [if_neg hh]
      have hmono:=B_mono (K:=K) G hG x f r (by omega)
      have hlarge:(n:K)≤2*B (K:=K) G hG x r:=by grind
      exact growth_large G hG d α hd he x r hlarge
  have hs:=sumRange_mono R _ _ hstep
  rw [sumRange_scale,sumRange_scale,sumRange_telescope,hfull] at hs
  rw [sumRange_scale]
  have hnon:=volume_nonneg (K:=K) (ball G hG x 0)
  have hl:(n:K)-B G hG x 0≤(n:K):=by exact (by change (n:K)-volume (ball G hG x 0)≤(n:K);grind)
  exact Std.le_trans hs (mul_le_left hl hd0)

noncomputable def maxK (a b:K):K:=by classical exact if a≤b then b else a
noncomputable def minK (a b:K):K:=by classical exact if a≤b then a else b
noncomputable def defect (a b c:K):K:=(maxK a (maxK b c)-maxK (minK a b) (maxK (minK a c) (minK b c)))/2
theorem defect_const (a b c A:K):defect a b c≤(absK (a-A)+absK (b-A)+absK (c-A))/2 := by
  unfold defect maxK minK absK
  by_cases ha:a≤b <;> by_cases hb:a≤c <;> by_cases hc:b≤c <;>
    simp only [ha,hb,hc,if_true,if_false] <;> grind
noncomputable def fp {n:Nat} (g:Fin n→Fin n→K) (x y z w:Fin n):K:=
  defect (g x y+g z w) (g x z+g y w) (g x w+g y z)
noncomputable def centered {n:Nat} (g:Fin n→Fin n→K) (f:Fin n→K) (x y:Fin n):K:=
  absK (g x y-(f x+f y)/2)
theorem centered_le {n:Nat} (g:Fin n→Fin n→K) (f:Fin n→K) (x y:Fin n) :
    centered g f x y≤(absK (g x y-f x)+absK (g x y-f y))/2 := by
  have hsum: g x y-(f x+f y)/2=(1/2:K)*((g x y-f x)+(g x y-f y)):=by grind
  unfold centered
  rw [hsum,GilbertQ7Core.abs_scale _ _ (by grind : (0:K)≤1/2)]
  have hh:=mul_le_left (abs_add (g x y-f x) (g x y-f y)) (c:=1/2) (by grind)
  grind
theorem fp_centered_bound {n:Nat} (g:Fin n→Fin n→K) (f:Fin n→K) (x y z w:Fin n):
    fp g x y z w≤(centered g f x y+centered g f z w+centered g f x z+centered g f y w+centered g f x w+centered g f y z)/2 := by
  let A:K:=(f x+f y+f z+f w)/2
  have h:=defect_const (g x y+g z w) (g x z+g y w) (g x w+g y z) A
  have ha:g x y+g z w-A=(g x y-(f x+f y)/2)+(g z w-(f z+f w)/2):=by dsimp [A];grind
  have hb:g x z+g y w-A=(g x z-(f x+f z)/2)+(g y w-(f y+f w)/2):=by dsimp [A];grind
  have hc:g x w+g y z-A=(g x w-(f x+f w)/2)+(g y z-(f y+f z)/2):=by dsimp [A];grind
  rw [ha,hb,hc] at h
  have h1:=abs_add (g x y-(f x+f y)/2) (g z w-(f z+f w)/2)
  have h2:=abs_add (g x z-(f x+f z)/2) (g y w-(f y+f w)/2)
  have h3:=abs_add (g x w-(f x+f w)/2) (g y z-(f y+f z)/2)
  unfold centered fp
  grind
theorem centered_total {n:Nat} (g:Fin n→Fin n→K) (f:Fin n→K)
    (sym:∀x y,g x y=g y x):
    sumFin (fun x=>sumFin (centered g f x))≤sumFin (fun x=>sumFin (fun y=>absK (g x y-f x))) := by
  have h:=sumFin_mono _ _ (fun x:Fin n=>sumFin_mono _ _ (fun y:Fin n=>centered_le g f x y))
  have hmap:(fun x:Fin n=>sumFin (fun y=>(absK (g x y-f x)+absK (g x y-f y))/2))=
    (fun x=>(1/2:K)*(sumFin (fun y=>absK (g x y-f x))+sumFin (fun y=>absK (g x y-f y)))) := by
    funext x
    have hm:(fun y=>(absK (g x y-f x)+absK (g x y-f y))/2)=(fun y=>(1/2:K)*(absK (g x y-f x)+absK (g x y-f y))):=by funext y;grind
    rw [hm,sumFin_scale,sumFin_add]
  rw [hmap,sumFin_scale,sumFin_add] at h
  rw [sumFin_comm (fun x y=>absK (g x y-f y))] at h
  have hmap2:(fun y:Fin n=>sumFin (fun x=>absK (g x y-f y)))=(fun y=>sumFin (fun x=>absK (g y x-f y))) := by
    funext y
    congr 1
    funext x
    rw [sym x y]
  rw [hmap2] at h
  exact Std.le_trans h (by grind)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_six {n:Nat} (g:Fin n→Fin n→K):
    sumFin (fun x=>sumFin (fun y=>sumFin (fun z=>sumFin (fun w=>
      g x y+g z w+g x z+g y w+g x w+g y z))))=
      6*(n:K)^2*sumFin (fun x=>sumFin (g x)) := by
  simp only [sumFin_add,sumFin_const,sumFin_scale]
  grind
theorem total_fp_bound {n:Nat} (g:Fin n→Fin n→K) (f:Fin n→K):
    sumFin (fun x=>sumFin (fun y=>sumFin (fun z=>sumFin (fp g x y z)))) ≤
      3*(n:K)^2*sumFin (fun x=>sumFin (centered g f x)) := by
  have hh:=sumFin_mono _ _ (fun x:Fin n=>sumFin_mono _ _ (fun y:Fin n=>sumFin_mono _ _ (fun z:Fin n=>sumFin_mono _ _ (fun w:Fin n=>fp_centered_bound g f x y z w))))
  have hmap:(fun x y z w:Fin n=>(centered g f x y+centered g f z w+centered g f x z+centered g f y w+centered g f x w+centered g f y z)/2)=
    (fun x y z w=>(1/2:K)*(centered g f x y+centered g f z w+centered g f x z+centered g f y w+centered g f x w+centered g f y z)) := by funext x y z w;grind
  have hmap' :(fun x:Fin n=>sumFin (fun y=>sumFin (fun z=>sumFin (fun w=>(centered g f x y+centered g f z w+centered g f x z+centered g f y w+centered g f x w+centered g f y z)/2))))=
    (fun x=>sumFin (fun y=>sumFin (fun z=>sumFin (fun w=>(1/2:K)*(centered g f x y+centered g f z w+centered g f x z+centered g f y w+centered g f x w+centered g f y z))))) := congrArg (fun F:Fin n→Fin n→Fin n→Fin n→K=>fun x=>sumFin (fun y=>sumFin (fun z=>sumFin (F x y z)))) hmap
  rw [hmap'] at hh
  simp only [sumFin_scale] at hh
  rw [sum_six] at hh
  exact Std.le_trans hh (by grind)
theorem expander_bound_strong (G:Graph n) (hG:connected G) (hn:0<n) (d α:K) (hd0:0≤d)
    (ha:0<α) (hd:∀v,degree G v≤d) (he:expansion G α):
    sumFin (fun x=>sumFin (fun y=>sumFin (fun z=>sumFin (fp (fun u v=>(dist G hG u v:K)) x y z))))/(n:K)^4≤3*d/α := by
  let g:Fin n→Fin n→K:=fun u v=>(dist G hG u v:K)
  let fNat:Fin n→Nat:=fun x=>Classical.choose (concentration G hG d α hd he hd0 x)
  let f:Fin n→K:=fun x=>(fNat x:K)
  have hf:∀x,α*sumFin (fun y=>absK (g x y-f x))≤d*(n:K) := by
    intro x
    exact Classical.choose_spec (concentration G hG d α hd he hd0 x)
  have hα:α≠0:=by intro hz;rw [hz] at ha;grind
  have hαi:=inv_nonneg α ha
  have hαcan:=Field.mul_inv_cancel hα
  have hrow:=sumFin_mono _ _ hf
  rw [sumFin_scale,sumFin_const] at hrow
  have hrow':sumFin (fun x=>sumFin (fun y=>absK (g x y-f x)))≤(n:K)*(d*(n:K))/α := by
    have hh:=mul_le_left hrow hαi
    calc
      _=α⁻¹*(α*sumFin (fun x=>sumFin (fun y=>absK (g x y-f x)))) := by rw [show α⁻¹*(α*sumFin (fun x=>sumFin (fun y=>absK (g x y-f x))))=(α*α⁻¹)*sumFin (fun x=>sumFin (fun y=>absK (g x y-f x))) by grind,hαcan];grind
      _ ≤ α⁻¹*((n:K)*(d*(n:K))) := hh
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
  change sumFin (fun x=>sumFin (fun y=>sumFin (fun z=>sumFin (fp g x y z))))/(n:K)^4≤3*d/α
  rw [Field.div_eq_mul_inv]
  refine Std.le_trans hfin ?_
  have heq:(n:K)^2*((n:K)*(d*(n:K)))=d*(n:K)^4:=by grind
  calc
    (3*(n:K)^2*((n:K)*(d*(n:K))/α))*((n:K)^4)⁻¹ = (3*d/α)*((n:K)^4*((n:K)^4)⁻¹) := by grind
    _≤3*d/α := by rw [hcan];grind

theorem expander_avg_fp_le (G:Graph n) (hG:connected G) (hn:0<n) (d:Nat) (α:K)
    (ha:0<α) (hd:∀v,degree G v≤(d:K)) (he:expansion G α):
    sumFin (fun x=>sumFin (fun y=>sumFin (fun z=>sumFin (fp (fun u v=>(dist G hG u v:K)) x y z))))/(n:K)^4≤9*(d:K)/α := by
  have hd0:0≤(d:K):=by simpa only [Semiring.natCast_zero] using (natCast_le (K:=K) (Nat.zero_le d))
  have h3:=expander_bound_strong G hG hn (d:K) α hd0 ha hd he
  refine Std.le_trans h3 ?_
  have hi:=inv_nonneg α ha
  have hh:3*(d:K)≤9*(d:K):=by grind
  rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
  exact mul_le_right hh hi
end Ordered



end GilbertQ8


#print axioms GilbertQ8.Walk.len_append
#print axioms GilbertQ8.Walk.len_reverse
#print axioms GilbertQ8.dist_spec
#print axioms GilbertQ8.dist_self
#print axioms GilbertQ8.dist_symm
#print axioms GilbertQ8.dist_triangle
#print axioms GilbertQ8.dist_adj
#print axioms GilbertQ8.list_nat_bound
#print axioms GilbertQ8.dist_bounded
#print axioms GilbertQ8.bit_nonneg
#print axioms GilbertQ8.bit_not
#print axioms GilbertQ8.bit_and
#print axioms GilbertQ8.volume_nonneg
#print axioms GilbertQ8.volume_le
#print axioms GilbertQ8.volume_compl
#print axioms GilbertQ8.boundary_symm
#print axioms GilbertQ8.ball_mem
#print axioms GilbertQ8.ball_mono
#print axioms GilbertQ8.ball_step
#print axioms GilbertQ8.B_mono
#print axioms GilbertQ8.boundary_bound
#print axioms GilbertQ8.growth_small
#print axioms GilbertQ8.growth_large
#print axioms GilbertQ8.sumRange_succ
#print axioms GilbertQ8.sumRange_const
#print axioms GilbertQ8.sumRange_add
#print axioms GilbertQ8.sumRange_scale
#print axioms GilbertQ8.sumRange_mono
#print axioms GilbertQ8.sumRange_telescope
#print axioms GilbertQ8.natCast_sub
#print axioms GilbertQ8.sum_threshold
#print axioms GilbertQ8.threshold_diff
#print axioms GilbertQ8.threshold_diff_rev
#print axioms GilbertQ8.abs_threshold
#print axioms GilbertQ8.mixed_sum_comm
#print axioms GilbertQ8.B_full
#print axioms GilbertQ8.threshold_ball_sum
#print axioms GilbertQ8.concentration
#print axioms GilbertQ8.defect_const
#print axioms GilbertQ8.centered_le
#print axioms GilbertQ8.fp_centered_bound
#print axioms GilbertQ8.centered_total
#print axioms GilbertQ8.sum_six
#print axioms GilbertQ8.total_fp_bound
#print axioms GilbertQ8.expander_bound_strong
#print axioms GilbertQ8.expander_avg_fp_le
