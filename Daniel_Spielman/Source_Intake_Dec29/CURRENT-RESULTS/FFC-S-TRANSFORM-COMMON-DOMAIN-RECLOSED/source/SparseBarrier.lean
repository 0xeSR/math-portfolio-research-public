import ProjectionBarrier
open RankTwo Finset FFCPolar
namespace FFCProj
noncomputable section

theorem norm_sparse {m:ℕ}{w:ℝ}(hw:0<w)(u:Fin (m+2)→ℝ)
  (hu:u∈Simplex (((m+2:ℕ):ℝ)*w))(he:∀i j,0<u i→0<u j→u i=u j):
  ∃S:Finset (Fin (m+2)),S.Nonempty ∧
    let A:=(((m+2:ℕ):ℝ)*w+S.card)/(((m+2:ℕ):ℝ)*w)
    0<A ∧ ∀i, onesOn S i<A ∧ u i=onesOn S i/(A-onesOn S i) := by
  classical
  let c:ℝ:=((m+2:ℕ):ℝ)*w
  have hc:0<c:=by dsimp [c];positivity
  have hn:∀i,0≤u i:=hu.1.1
  have hsum:∑i,u i=c:=hu.2
  let S:=univ.filter (fun i=>0<u i)
  have hs (i):i∈S ↔ 0<u i := by simp [S]
  have hx:S.Nonempty := by
    by_contra! h
    have zz (i):u i=0:=le_antisymm (le_of_not_gt (fun hp=>by have := (hs i).mpr hp; simp [h] at this)) (hn i)
    simp [zz] at hsum;linarith
  obtain ⟨i,hi⟩:=hx
  have hx:S.Nonempty:=⟨i,hi⟩
  have eh (j:Fin (m+2)):u j=if j∈S then u i else 0 := by
    by_cases hj:j∈S
    · simp [hj,he j i ((hs j).mp hj) ((hs i).mp hi)]
    · simp [hj,le_antisymm (le_of_not_gt (fun hp=>hj ((hs j).mpr hp))) (hn j)]
  have scale:(S.card:ℝ)*u i=c := by
    calc _ = ∑j:Fin (m+2),if j∈S then u i else 0 := by simp
         _ = _ := by simpa only [←eh] using hsum
  have hsp:0<(S.card:ℝ):=by exact_mod_cast card_pos.mpr hx
  let A:=(c+(S.card:ℝ))/c
  have ha:1<A := by dsimp [A];apply (lt_div_iff₀ hc).mpr;linarith
  refine ⟨S,hx,lt_trans zero_lt_one ha,?_⟩
  intro j
  constructor
  · exact (ones_bounds S j).2.trans_lt ha
  · by_cases hj:j∈S
    · rw [eh j,if_pos hj];simp only [onesOn,if_pos hj]
      change u i=1/(A-1)
      apply (eq_div_iff (sub_pos.mpr ha).ne').mpr
      dsimp [A];field_simp [hc.ne'];linear_combination scale
    · rw [eh j,if_neg hj];simp [onesOn,hj]

theorem sparse_B_pos {m:ℕ}{w x:ℝ}(hw:0<w)(hx:w/(1+w)<x)
  (u v:Fin (m+2)→ℝ)
  (hu:u∈Simplex (((m+2:ℕ):ℝ)*w))(hv:v∈Simplex (((m+2:ℕ):ℝ)*w))
  (eu:∀i j,0<u i→0<u j→u i=u j)(ev:∀i j,0<v i→0<v j→v i=v j):
  0<B w x u v := by
  let d:ℝ:=(m+2:ℕ)
  let c:=d*w
  have hd:0<d:=by dsimp [d];positivity
  have hc:0<c:=mul_pos hd hw
  obtain ⟨S,hS,hA,hU⟩:=norm_sparse hw u hu eu
  obtain ⟨T,hT,hB,hV⟩:=norm_sparse hw v hv ev
  let A:=(c+S.card)/c
  let B':=(c+T.card)/c
  let Du:=∏i,(1+u i)
  let Dv:=∏i,(1+v i)
  have eqU:u=(fun i=>onesOn S i/(A-onesOn S i)):=funext fun i=>(hU i).2
  have eqV:v=(fun i=>onesOn T i/(B'-onesOn T i)):=funext fun i=>(hV i).2
  have knu:=kernel_normalized (a:=rooted (onesOn S)) (z:=A) hA (onesOn S) (fun i=>(ones_bounds S i).1)
    (fun i=>(hU i).1) rfl (rooted_as_product m (onesOn S))
  have knv:=kernel_normalized (a:=rooted (onesOn T)) (z:=B') hB (onesOn T) (fun i=>(ones_bounds T i).1)
    (fun i=>(hV i).1) rfl (rooted_as_product m (onesOn T))
  dsimp only at knu knv
  rw [←eqU] at knu
  rw [←eqV] at knv
  have du:(∏i,(1+onesOn S i/(A-onesOn S i)))=Du := by unfold Du;apply prod_congr rfl;intro i _;rw [←(hU i).2]
  have dv:(∏i,(1+onesOn T i/(B'-onesOn T i)))=Dv := by unfold Dv;apply prod_congr rfl;intro i _;rw [←(hV i).2]
  rw [du] at knu
  rw [dv] at knv
  have e:=B_normalized (a:=rooted (onesOn S)) (b:=rooted (onesOn T)) (A:=A) (B':=B') w x hA hB u v Du Dv knu knv
  have hy : ((d*w+S.card)*(d*w+T.card))/(d^2*w*(1+w))<x*(A*B') := by
    have ha:0<A*B':=mul_pos hA hB
    apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_right hx ha)
    dsimp [A,B',c];field_simp [hd.ne',hw.ne',show 1+w≠0 by linarith] <;> ring
  have pv:=projection_V_positive S T hS hT hw hy
  have hdU:0<Du:=prod_pos (fun i _=>by linarith [hu.1.1 i])
  have hdV:0<Dv:=prod_pos (fun i _=>by linarith [hv.1.1 i])
  exact pos_of_mul_pos_left (e.symm ▸ (mul_pos (mul_pos hdU hdV) pv)) (pow_nonneg (mul_pos hA hB).le _)

theorem all_B_pos {m:ℕ}{w x:ℝ}(hw:0<w)(hx:w/(1+w)<x)(u v:Fin (m+2)→ℝ)
  (hu:u∈Simplex (((m+2:ℕ):ℝ)*w))(hv:v∈Simplex (((m+2:ℕ):ℝ)*w)):
  0<B w x u v := by
  obtain ⟨p,hp,hpu,ep⟩:=simplex_min_sparse u hu (fun y=>B w x y v) (B_cont w x v) (B_pair w x v)
  obtain ⟨q,hq,hqv,eq⟩:=simplex_min_sparse v hv (fun y=>B w x y p) (B_cont w x p) (B_pair w x p)
  rw [B_symm w x q p,B_symm w x v p] at hqv
  exact (sparse_B_pos hw hx p q hp hq ep eq).trans_le (hqv.trans hpu)
#print axioms all_B_pos
end
end FFCProj
