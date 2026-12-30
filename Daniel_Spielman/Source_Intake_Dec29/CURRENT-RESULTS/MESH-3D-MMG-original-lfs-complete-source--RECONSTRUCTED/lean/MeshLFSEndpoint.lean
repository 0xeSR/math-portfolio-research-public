import MeshLFSOriginal
noncomputable section
open Finset Set BigOperators
namespace Mesh3DProtection.OriginalLFS

def hull3 (a b c:V):Set V:={v|∃ x y z:ℝ,0≤x∧0≤y∧0≤z∧x+y+z=1∧
  ∀i,v i=x*a i+y*b i+z*c i}

theorem upper_hull {d:ℝ}(hd:0<d):upper d=hull3 (qv d 0) (qv d 1) (qv d 2):=by
  ext v
  constructor
  · rintro ⟨hx,hx2,hy,hy1,hy2,hz⟩
    let z:=v 1/d
    have hz0:0≤z:=div_nonneg hy hd.le
    have hz1:z≤v 0:=(div_le_iff₀ hd).2 (by nlinarith)
    have hz2:z≤2-v 0:=(div_le_iff₀ hd).2 (by nlinarith)
    let y:=(v 0-z)/2
    let x:=1-y-z
    have hsum:x+y+z=1:=by dsimp [x];ring
    refine ⟨x,y,z,?_,?_,hz0,hsum,?_⟩
    · dsimp [x,y];linarith
    · dsimp [y];linarith
    · intro i
      fin_cases i <;> simp [qv,point3]
      · dsimp [y];ring
      · dsimp [z];field_simp
      · linarith
  · rintro ⟨x,y,z,hx,hy,hz,hsum,hv⟩
    have h0:=hv 0;have h1:=hv 1;have h2:=hv 2
    simp [qv,point3] at h0 h1 h2
    refine ⟨by linarith,by linarith,by rw [h1]; positivity,?_,?_,by linarith⟩
    · nlinarith [mul_nonneg hy hd.le]
    · nlinarith [mul_nonneg hx hd.le]

theorem lower_hull (d:ℝ):lower=hull3 (qv d 0) (qv d 1) (qv d 3):=by
  ext v
  constructor
  · rintro ⟨hx,hx2,hy,hy1,hy2,hz⟩
    let z:= -v 1
    let y:=(v 0+v 1)/2
    let x:=1-y-z
    have hsum:x+y+z=1:=by dsimp [x];ring
    refine ⟨x,y,z,?_,?_,?_,hsum,?_⟩
    · dsimp [x,y,z];linarith
    · dsimp [y];linarith
    · dsimp [z];linarith
    · intro i; fin_cases i <;> simp [qv,point3]
      · dsimp [y,z];ring
      · dsimp [z]; ring
      · linarith
  · rintro ⟨x,y,z,hx,hy,hz,hsum,hv⟩
    have h0:=hv 0;have h1:=hv 1;have h2:=hv 2
    simp [qv,point3] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

def fanFeatures (d:ℝ):Set (Set V):=
  {s| (∃f:InputCell,f≠Sum.inl QCell.face∧s=inputSet d f) ∨
     s=diagonal∨s=upper d∨s=lower}

def refinedDistances (d:ℝ):Set ℝ:={r|∃ f∈fanFeatures d,∃g∈fanFeatures d,
  Disjoint f g ∧ ∃u∈f,∃v∈g,r=‖u-v‖}

def refinedδ (d:ℝ):ℝ:=sInf (refinedDistances d)

theorem refinedδ_nonnegative (d:ℝ):0≤refinedδ d:=by
  apply Real.sInf_nonneg
  rintro r ⟨f,hf,g,hg,hdis,u,hu,v,hv,rfl⟩
  exact norm_nonneg _

theorem refinedδ_le {d:ℝ}(hd:0<d):refinedδ d≤d:=by
  apply csInf_le
  · exact ⟨0,by rintro r ⟨f,hf,g,hg,hdis,u,hu,v,hv,rfl⟩; exact norm_nonneg _⟩
  · rcases artificial_distance hd.le with h|h
    · obtain ⟨ha,hb,hdis,hnorm⟩:=h
      exact ⟨qcell d QCell.r,Or.inl ⟨Sum.inl QCell.r, (by intro h; cases h), rfl⟩,
        diagonal,Or.inr (Or.inl rfl),hdis,qv d 2,ha,point3 1 0 3,hb,hnorm.symm⟩
    · linarith

def originalVertices (d:ℝ):Finset V:=
  (Finset.univ.image (qv d)) ∪ (Finset.univ.image sv)

lemma card_original (d:ℝ):(originalVertices d).card≤8:=by
  unfold originalVertices
  calc
    _≤(Finset.univ.image (qv d)).card+(Finset.univ.image sv).card:=Finset.card_union_le _ _
    _≤_:=by
      have h1: (Finset.univ.image (qv d)).card≤4:=by simpa using (Finset.card_image_le (s:=Finset.univ) (f:=qv d))
      have h2: (Finset.univ.image sv).card≤4:=by simpa using (Finset.card_image_le (s:=Finset.univ) (f:=sv))
      omega

/-- Actual circumcircle coverage: every unprotected point lies in a
triangle with full barycentric coordinate equality and the Chew cap. -/
def fullChewOutput (b h:ℝ)(P:Finset V):Prop:=
  ∀p∈MMG.tri 0,¬MMG.buffer b p→∃(v:Fin 3→V)(a:Fin 3→ℝ)(c:V)(r:ℝ),
    (∀i,v i∈P)∧(∀i,0≤a i)∧(∑i,a i=1)∧(∑i,a i•v i=p)∧
    (∀i,‖v i-c‖=r)∧r≤h

lemma actual_barycentric_bridge {b h:ℝ}{P:Finset V}(hc:fullChewOutput b h P):MMG.chewOutput b h P:=by
  intro p hp hbuf
  obtain ⟨v,a,c,r,hv,ha,hs,he,hr,hh⟩:=hc p hp hbuf
  refine ⟨v,a,c,r,hv,ha,hs,?_,hr,hh⟩
  have he' := congrArg (fun p:V=>p 0) he
  simpa [Fin.sum_univ_succ,PiLp.add_apply,PiLp.smul_apply] using he'

structure MMGRun (d:ℝ)(output:Finset V) where
  de:ℝ
  h:ℝ
  hp:ℝ
  hpp:ℝ
  de_cap:de≤refinedδ d/3
  h_cap:h≤refinedδ d/3
  hp_cap:hp≤h
  hpp_cap:hpp≤hp
  coverage:fullChewOutput (max (refinedδ d/3) de) hpp output

def gap (m:ℕ):ℝ:=1/(64*2^m)

theorem source_original_lfs_negative (m:ℕ):
    let d:=gap m
    (originalVertices d).card≤8 ∧
    (∀x:V,1/24≤lfs d x) ∧
    (∀u∈domain d,∀v∈domain d,‖u-v‖≤5) ∧
    upper d∪lower=qcell d QCell.face ∧ upper d∩lower=diagonal ∧
    upper d=hull3 (qv d 0) (qv d 1) (qv d 2) ∧
    lower=hull3 (qv d 0) (qv d 1) (qv d 3) ∧ refinedδ d≤d ∧
    ∀output:Finset V,MMGRun d output→2^m≤output.card:=by
  dsimp only
  let d:=gap m
  have hd:0<d:=by dsimp [d,gap];positivity
  have hd1:d≤1:=by
    dsimp [d,gap]
    apply (div_le_one (by positivity)).2
    have hh:(1:ℝ)≤2^m:=one_le_pow₀ (by norm_num)
    nlinarith
  have hfan:=legal_fan hd
  have hδ:=refinedδ_le hd
  refine ⟨card_original d,original_lfs hd.le hd1,fun u hu v hv=>original_diameter hd.le hd1 hu hv,
    hfan.1,hfan.2,upper_hull hd,lower_hull d,hδ,?_⟩
  intro output run
  have hsep:refinedδ d≤‖point3 0 0 d-point3 0 0 0‖:=by rw [MMG.vertex_sep hd.le];exact hδ
  exact MMG.MMG_actual_source m output (refinedδ d) _ _ hsep
    (max_le le_rfl run.de_cap) (run.hpp_cap.trans (run.hp_cap.trans run.h_cap))
    (actual_barycentric_bridge run.coverage)

/-- Fixed input complexity and bounded original feature spread cannot
give any finite uniform cap (hence no polynomial cap) for allowed fan runs. -/
theorem no_joint_polynomial (B:ℕ):∃m:ℕ,
    (originalVertices (gap m)).card≤8 ∧
    (∀x:V,1/24≤lfs (gap m) x) ∧
    (∀u∈domain (gap m),∀v∈domain (gap m),‖u-v‖≤5) ∧
    ∀output:Finset V,MMGRun (gap m) output→B<output.card:=by
  let m:=B+1
  obtain ⟨hv,hl,hd,_,_,_,_,_,h⟩:=source_original_lfs_negative m
  refine ⟨m,hv,hl,hd,?_⟩
  intro output run
  have hp:B<2^m:=by
    have hh:(m:ℕ)<2^m:=Nat.lt_two_pow_self
    omega
  exact hp.trans_le (h output run)

#print axioms upper_hull
#print axioms lower_hull
#print axioms refinedδ_nonnegative
#print axioms refinedδ_le
#print axioms card_original
#print axioms actual_barycentric_bridge
#print axioms source_original_lfs_negative
#print axioms no_joint_polynomial
end Mesh3DProtection.OriginalLFS
