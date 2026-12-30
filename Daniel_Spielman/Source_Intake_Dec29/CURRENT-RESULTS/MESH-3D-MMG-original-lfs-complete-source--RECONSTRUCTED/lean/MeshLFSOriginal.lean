import MeshLFSQuad
noncomputable section
open Set Finset BigOperators
namespace Mesh3DProtection.OriginalLFS

def SimpleCell := {F:Finset (Fin 4) // F.Nonempty∧(F⊆{0,1,2}∨F⊆{0,1,3})}

def scell (f:SimpleCell):Set V:={v|∃w:Fin 4→ℝ,(∀i,0≤w i)∧(∑i,w i=1)∧
    (∀i∉f.val,w i=0)∧v=point3 (w 1) (w 2) (-w 3)}

def sv (i:Fin 4):V:=point3 (if i=1 then 1 else 0) (if i=2 then 1 else 0) (if i=3 then -1 else 0)

lemma sv_mem (f:SimpleCell)(i:Fin 4)(hi:i∈f.val):sv i∈scell f:=by
  classical
  refine ⟨fun j=>if j=i then 1 else 0,?_,?_,?_,?_⟩
  · intro j; change 0≤(if j=i then (1:ℝ) else 0); split_ifs <;> norm_num
  · simp
  · intro j hj; have h:j≠i:=fun h=>hj (h.symm ▸ hi); simp [h]
  · fin_cases i <;> norm_num [sv,Fin.ext_iff]

lemma s_disjoint_masks {f g:SimpleCell}(h:Disjoint (scell f) (scell g)):
    Disjoint f.val g.val:=by
  rw [Finset.disjoint_left]
  intro i hf hg
  exact Set.disjoint_left.mp h (sv_mem f i hf) (sv_mem g i hg)

lemma sum4 (w:Fin 4→ℝ): (∑i,w i)=w 0+w 1+w 2+w 3:=by simp [Fin.sum_univ_succ]; ring

lemma scell_sep {f g:SimpleCell}(h:Disjoint (scell f) (scell g)){u v:V}
    (hu:u∈scell f)(hv:v∈scell g):1/12≤‖u-v‖:=by
  have hdis:=s_disjoint_masks h
  obtain ⟨a,ha,ha1,ha0,hu⟩:=hu
  obtain ⟨b,hb,hb1,hb0,hv⟩:=hv
  by_contra! hn
  have h1:=abs_lt.mp ((coord_abs_le u v 0).trans_lt hn)
  have h2:=abs_lt.mp ((coord_abs_le u v 1).trans_lt hn)
  have h3:=abs_lt.mp ((coord_abs_le u v 2).trans_lt hn)
  rw [hu,hv] at h1 h2 h3
  simp [point3] at h1 h2 h3
  rw [sum4] at ha1 hb1
  have hdiff (i:Fin 4):a i-b i<1/4:=by
    fin_cases i
    · change a 0-b 0<1/4; linarith [h1.1,h2.1,h3.2]
    · change a 1-b 1<1/4; linarith [h1.2]
    · change a 2-b 2<1/4; linarith [h2.2]
    · change a 3-b 3<1/4; linarith [h3.1]
  have hab (i:Fin 4):a i<1/4:=by
    by_cases hi:i∈f.val
    · have hj:i∉g.val:=Finset.disjoint_left.mp hdis hi
      have hh:=hdiff i
      rw [hb0 i hj] at hh
      linarith
    · rw [ha0 i hi]; norm_num
  linarith [hab 0,hab 1,hab 2,hab 3]

lemma scell_box (f:SimpleCell){v:V}(hv:v∈scell f):
    0≤v 0∧v 0≤1∧0≤v 1∧v 1≤1∧-1≤v 2∧v 2≤0:=by
  obtain ⟨w,hw,hs,_,rfl⟩:=hv
  rw [sum4] at hs
  simp [point3]
  exact ⟨hw 1,by linarith [hw 0,hw 2,hw 3],hw 2,
      by linarith [hw 0,hw 1,hw 3],by linarith [hw 0,hw 1,hw 2],hw 3⟩

abbrev InputCell := QCell ⊕ SimpleCell

def inputSet (d:ℝ):InputCell→Set V
  | Sum.inl f=>qcell d f
  | Sum.inr f=>scell f

def domain (d:ℝ):Set V:=⋃f,inputSet d f

theorem input_sep {d:ℝ}(hd:0≤d)(hd1:d≤1){f g:InputCell}
    (h:Disjoint (inputSet d f) (inputSet d g)){u v:V}
    (hu:u∈inputSet d f)(hv:v∈inputSet d g):1/12≤‖u-v‖:=by
  cases f with
  | inl f =>
    cases g with
    | inl g => exact (by norm_num: (1:ℝ)/12≤1/2).trans (qcell_separation hd hd1 h hu hv)
    | inr g =>
      have h1: u 2=3 :=(qcell_box hd hd1 f hu).2.2.2.2
      have h2: v 2≤0 :=(scell_box g hv).2.2.2.2.2
      have hh:=le_abs_self (u 2-v 2)
      linarith [coord_abs_le u v 2]
  | inr f =>
    cases g with
    | inl g =>
      have h1: u 2≤0 :=(scell_box f hu).2.2.2.2.2
      have h2: v 2=3 :=(qcell_box hd hd1 g hv).2.2.2.2
      have hh:=neg_le_abs (u 2-v 2)
      linarith [coord_abs_le u v 2]
    | inr g => exact scell_sep h hu hv

def lfsRadii (d:ℝ)(x:V):Set ℝ:={r|∃f g:InputCell,
  Disjoint (inputSet d f) (inputSet d g) ∧
  (Metric.closedBall x r∩inputSet d f).Nonempty ∧
  (Metric.closedBall x r∩inputSet d g).Nonempty}

def lfs (d:ℝ)(x:V):ℝ:=sInf (lfsRadii d x)

lemma radius_lower {d:ℝ}(hd:0≤d)(hd1:d≤1){x:V}{r:ℝ}
    (hr:r∈lfsRadii d x):1/24≤r:=by
  obtain ⟨f,g,hdis,⟨u,hu1,hu2⟩,⟨v,hv1,hv2⟩⟩:=hr
  have hh:=input_sep hd hd1 hdis hu2 hv2
  have hu:‖u-x‖≤r:=by simpa [Metric.mem_closedBall,dist_eq_norm] using hu1
  have hv:‖x-v‖≤r:=by simpa [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hv1
  have ht:‖u-v‖≤‖u-x‖+‖x-v‖:=by
    simpa using norm_sub_le_norm_sub_add_norm_sub u x v
  linarith

theorem original_lfs {d:ℝ}(hd:0≤d)(hd1:d≤1)(x:V):1/24≤lfs d x:=by
  have hN:(lfsRadii d x).Nonempty:=by
    let p:=point3 0 0 3
    let q:=point3 2 0 3
    refine ⟨max (dist p x) (dist q x),Sum.inl QCell.p,Sum.inl QCell.q,?_,?_,?_⟩
    · rw [Set.disjoint_left]
      intro v hp hq
      change v 0=0∧v 1=0∧v 2=3 at hp
      change v 0=2∧v 1=0∧v 2=3 at hq
      linarith [hp.1,hq.1]
    · exact ⟨p,by simpa [Metric.mem_closedBall] using le_max_left (dist p x) (dist q x),
        by simp [p,inputSet,qcell]⟩
    · exact ⟨q,by simpa [Metric.mem_closedBall] using le_max_right (dist p x) (dist q x),
        by simp [q,inputSet,qcell]⟩
  exact le_csInf hN (fun _ hr=>radius_lower hd hd1 hr)

lemma domain_box {d:ℝ}(hd:0≤d)(hd1:d≤1){v:V}(hv:v∈domain d):
    0≤v 0∧v 0≤2∧-1≤v 1∧v 1≤1∧-1≤v 2∧v 2≤3:=by
  obtain ⟨f,hf⟩:=Set.mem_iUnion.mp hv
  cases f with
  | inl f =>
    obtain ⟨a,b,c,e,hz⟩:=qcell_box hd hd1 f hf
    exact ⟨a,b,c,e,by linarith,by linarith⟩
  | inr f =>
    obtain ⟨a,b,c,e,hz,hz'⟩:=scell_box f hf
    exact ⟨a,by linarith,by linarith,e,hz,by linarith⟩

theorem original_diameter {d:ℝ}(hd:0≤d)(hd1:d≤1){u v:V}(hu:u∈domain d)(hv:v∈domain d):
    ‖u-v‖≤5:=by
  obtain ⟨u0,u0',u1,u1',u2,u2'⟩:=domain_box hd hd1 hu
  obtain ⟨v0,v0',v1,v1',v2,v2'⟩:=domain_box hd hd1 hv
  have h0:(u 0-v 0)^2≤4:=by nlinarith [mul_nonneg (show 0≤2-(u 0-v 0) by linarith) (show 0≤2+(u 0-v 0) by linarith)]
  have h1:(u 1-v 1)^2≤4:=by nlinarith [mul_nonneg (show 0≤2-(u 1-v 1) by linarith) (show 0≤2+(u 1-v 1) by linarith)]
  have h2:(u 2-v 2)^2≤16:=by nlinarith [mul_nonneg (show 0≤4-(u 2-v 2) by linarith) (show 0≤4+(u 2-v 2) by linarith)]
  have hnorm:=EuclideanSpace.norm_sq_eq (u-v)
  simp [Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs] at hnorm
  nlinarith [norm_nonneg (u-v)]

#print axioms scell_sep
#print axioms input_sep
#print axioms original_lfs
#print axioms original_diameter
end Mesh3DProtection.OriginalLFS
