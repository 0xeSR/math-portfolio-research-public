import AC2Global
import AC2Run
import AC2Graph
import ACAmplification
open Finset Classical

namespace AC2Prefix
open AC2
open AC2Graph
noncomputable section

def canonicalB {r:ℕ}(g:Gadget r):List (V r):=List.ofFn (B g)
lemma canonicalB_length {r:ℕ}(g:Gadget r):(canonicalB g).length=r:=by simp [canonicalB]
lemma canonicalB_mem {r:ℕ}(g:Gadget r)(u:V r):u∈canonicalB g↔∃j:Fin r,u=B g j:=by
  simp [canonicalB,eq_comm]
lemma spoke_mem {r:ℕ}(g:Gadget r)(bs:List (V r))(h:bs.Perm (canonicalB g))(a:AC2.Neighbor (V r))
    (ha:a∈AC2.spokes bs (A g)):∃i:NC r,a.vertex=leaf g i:=by
  unfold AC2.spokes at ha
  rcases List.mem_append.mp ha with hb|hb
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hb
    obtain ⟨j,rfl⟩:=(canonicalB_mem g u).mp (h.mem_iff.mp hu)
    exact ⟨_,rfl⟩
  · simp only [List.mem_singleton] at hb;subst a;exact ⟨_,rfl⟩

structure Piece (r:ℕ) where
  g : Gadget r
  bs : List (V r)
  fill : List (AC2.Edge (V r))

structure Phase (r:ℕ) where
  todo : List (Gadget r)
  done : List (Piece r)

def goodPiece {r:ℕ}(p:Piece r):Prop:=
  p.bs.Perm (canonicalB p.g) ∧
  ∀e∈p.fill,0<e.weight∧(∃i:NC r,e.left=leaf p.g i)∧(∃j:NC r,e.right=leaf p.g j)

def invariant {r:ℕ}(s:Phase r):Prop:=
  s.todo.Nodup ∧ (s.done.map Piece.g).Nodup ∧
  (∀g∈s.todo,g∉s.done.map Piece.g) ∧
  ∀p∈s.done,goodPiece p

def bad {r:ℕ}(s:Phase r):Prop:=
  ∃p∈s.done,energy (test p.g) p.fill=2/((r:ℝ)+2)

def initial (r:ℕ):Phase r:=⟨List.ofFn (fun g:Gadget r=>g),[]⟩

lemma initial_valid (r:ℕ):invariant (initial r):=by
  simp [invariant,initial,List.nodup_ofFn,Function.Injective]

lemma initial_remaining (r:ℕ):(initial r).todo.length=R r:=by simp [initial]

/-- During the first phase, any factor-two eligible vertex is an unprocessed
center by AC2Graph.forced_center. The policy can choose that center and
any order of the tied B spokes; the uniquely heavier A is always last. -/
def phaseStep {r:ℕ}(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (s:Phase r):Law (Phase r):=
  if s.todo=[] then pureL s else
    let g:=pick s
    let bs:=order s g
    mapL (sampler ((r:ℝ)+2) (AC2.spokes bs (A g)))
      (fun fill=>⟨s.todo.erase g,s.done++[⟨g,bs,fill⟩]⟩)

lemma phase_mass {r:ℕ}(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))(s:Phase r):
    good (phaseStep pick order s):=by
  unfold phaseStep
  split_ifs
  · exact good_pure _
  · exact good_map _ (sampler_good _ _ (spokes_valid _ _)) _

lemma phase_preserves {r:ℕ}(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (hp:∀s:Phase r,s.todo≠[]→pick s∈s.todo)
    (ho:∀s g,(order s g).Perm (canonicalB g))
    (s:Phase r)(hs:invariant s):
    ∀z∈phaseStep pick order s,invariant z.1:=by
  intro z hz
  unfold phaseStep at hz
  by_cases hn:s.todo=[]
  · rw [if_pos hn] at hz
    simp [pureL] at hz;subst z;exact hs
  · rw [if_neg hn] at hz
    unfold mapL at hz
    obtain ⟨f,hf,rfl⟩:=List.mem_map.mp hz
    have hg:=hp s hn
    have hgnot:=hs.2.2.1 (pick s) hg
    refine ⟨hs.1.erase _,?_,?_,?_⟩
    · simp only [List.map_append,List.map_cons,List.map_nil]
      refine List.nodup_append.mpr ⟨hs.2.1,by simp,?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst b
      intro he
      subst a
      exact hgnot ha
    · intro g hmem
      have hgt:g∈s.todo:=List.mem_of_mem_erase hmem
      have hgn:g≠pick s:=((List.Nodup.mem_erase_iff hs.1).mp hmem).1
      simp [hgn,hs.2.2.1 g hgt]
    · intro p hm
      rcases List.mem_append.mp hm with hm|hm
      · exact hs.2.2.2 p hm
      · simp only [List.mem_singleton] at hm;subst p
        refine ⟨ho s (pick s),?_⟩
        intro e he
        obtain ⟨hew,⟨a,ha,hl⟩,⟨b,hb,hr⟩⟩:=
          sampler_support _ (by positivity) _ (spokes_valid _ _) f hf e he
        obtain ⟨i,hi⟩:=spoke_mem _ _ (ho s (pick s)) a ha
        obtain ⟨j,hj⟩:=spoke_mem _ _ (ho s (pick s)) b hb
        exact ⟨hew,⟨i,hl.trans hi⟩,⟨j,hr.trans hj⟩⟩

lemma phase_keep {r:ℕ}(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (s:Phase r)(hs:bad s):
    ∀z∈phaseStep pick order s,bad z.1:=by
  intro z hz
  unfold phaseStep at hz
  by_cases hn:s.todo=[]
  · rw [if_pos hn] at hz;simp [pureL] at hz;subst z;exact hs
  · rw [if_neg hn] at hz
    unfold mapL at hz
    obtain ⟨f,hf,rfl⟩:=List.mem_map.mp hz
    obtain ⟨p,hp,he⟩:=hs
    exact ⟨p,List.mem_append.mpr (Or.inl hp),he⟩

lemma phase_progress_exact {r:ℕ}(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (hp:∀s:Phase r,s.todo≠[]→pick s∈s.todo)
    (s:Phase r)(hn:s.todo≠[]):
    ∀z∈phaseStep pick order s,z.1.todo.length+1=s.todo.length:=by
  intro z hz
  unfold phaseStep at hz
  rw [if_neg hn] at hz
  unfold mapL at hz
  obtain ⟨f,hf,rfl⟩:=List.mem_map.mp hz
  change (s.todo.erase (pick s)).length+1=s.todo.length
  rw [List.length_erase_of_mem (hp s hn)]
  have ht:0<s.todo.length:=List.length_pos_iff.mpr hn
  omega

def q (r:ℕ):ℝ:=4/((r:ℝ)^2*((r:ℝ)+1)^2)
lemma q_nonneg (r:ℕ):0≤q r:=by unfold q;positivity
lemma q_le_one (r:ℕ)(hr:1≤r):q r≤1:=by
  have hr':(1:ℝ)≤r:=by exact_mod_cast hr
  unfold q
  apply (div_le_iff₀ (by positivity :0<(r:ℝ)^2*((r:ℝ)+1)^2)).2
  nlinarith [mul_le_mul (show (1:ℝ)≤(r:ℝ)^2 by nlinarith) (show (4:ℝ)≤((r:ℝ)+1)^2 by nlinarith) (by norm_num) (by positivity)]
lemma trials_enough (r:ℕ)(hr:1≤r):1≤(R r:ℝ)*q r:=by
  have hr':(1:ℝ)≤r:=by exact_mod_cast hr
  unfold R q
  push_cast
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (by positivity :0<(r:ℝ)^2*((r:ℝ)+1)^2)).2
  nlinarith [mul_nonneg (show 0≤4*((r:ℝ)+1)^2-(r:ℝ)^2 by nlinarith) (sq_nonneg ((r:ℝ)+1))]

/-- Each actual forced-center draw has conditional probability q of
creating a bad piece, even if the legal order is adaptive. -/
theorem phase_trial {r:ℕ}(hr:1≤r)(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (ho:∀s g,(order s g).Perm (canonicalB g))(s:Phase r)(hn:s.todo≠[]):
    q r≤prob (phaseStep pick order s) bad:=by
  unfold phaseStep
  rw [if_neg hn,prob_map]
  let g:=pick s
  let bs:=order s g
  have hperm:=ho s g
  have hlen:bs.length=r:=hperm.length_eq.trans (canonicalB_length g)
  have hne:bs≠[]:=by intro h;rw [h] at hlen;simp at hlen;omega
  have hB:∀b∈bs,test g b=0:=by
    intro b hb
    obtain ⟨j,rfl⟩:=(canonicalB_mem g b).mp (hperm.mem_iff.mp hb)
    exact test_B g j
  have hbad:=actual_bad_star_probability ((r:ℝ)+2) bs (A g) (test g) (test_A g) hB hne
  rw [hlen] at hbad
  refine hbad.trans (prob_mono _ (sampler_good _ _ (spokes_valid bs (A g))) _ _ ?_)
  intro e he hev
  exact ⟨⟨g,bs,e.1⟩,by simp [g,bs],hev⟩

theorem phase_success {r:ℕ}(hr:1≤r)
    (pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (hp:∀s:Phase r,s.todo≠[]→pick s∈s.todo)
    (ho:∀s g,(order s g).Perm (canonicalB g)):
    1-Real.exp (-1)≤prob (run (phaseStep pick order) (R r) (initial r)) bad:=by
  have hF:=run_failure_progress (phaseStep pick order) invariant bad (fun s=>s.todo.length)
      (q r) (q_nonneg r) (q_le_one r hr)
      (fun s _=>phase_mass pick order s)
      (fun s hs=>phase_preserves pick order hp ho s hs)
      (fun s _ hs=>phase_keep pick order s hs)
      (fun s _ hn _=>phase_trial hr pick order ho s (List.length_pos_iff.mp hn))
      (fun s _ hn z hz=>by change s.todo.length≤z.1.todo.length+1;rw [phase_progress_exact pick order hp s (List.length_pos_iff.mp hn) z hz])
      (R r) (initial r) (initial_valid r) (by simp [initial_remaining])
  have hg:=run_good (phaseStep pick order) invariant (fun s _=>phase_mass pick order s)
      (fun s hs=>phase_preserves pick order hp ho s hs) (R r) (initial r) (initial_valid r)
  have hc:=prob_compl _ hg bad
  have ht:=ACAmplification.no_success_exp_bound (q r) (q_le_one r hr) (R r) (trials_enough r hr)
  linarith

lemma phase_run_remaining {r:ℕ}(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (hp:∀s:Phase r,s.todo≠[]→pick s∈s.todo)
    (k:ℕ)(s:Phase r)(hk:k≤s.todo.length):
    ∀z∈run (phaseStep pick order) k s,z.1.todo.length+k=s.todo.length:=by
  induction k generalizing s with
  |zero=>intro z hz;simp [run,pureL] at hz;subst z;simp
  |succ k ih=>
    intro z hz
    simp only [run,bindL] at hz
    obtain ⟨a,ha,hz⟩:=List.mem_flatMap.mp hz
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hz
    have hne:s.todo≠[]:=by intro h;simp [h] at hk
    have hh:=phase_progress_exact pick order hp s hne a ha
    have hb':=ih a.1 (by omega) b hb
    change b.1.todo.length+(k+1)=s.todo.length
    omega

theorem phase_finished {r:ℕ}(pick:Phase r→Gadget r)(order:Phase r→Gadget r→List (V r))
    (hp:∀s:Phase r,s.todo≠[]→pick s∈s.todo)
    (z:Phase r×ℝ)(hz:z∈run (phaseStep pick order) (R r) (initial r)):
    z.1.todo=[]:=by
  have h:=phase_run_remaining pick order hp (R r) (initial r) (by simp [initial_remaining]) z hz
  rw [initial_remaining] at h
  exact List.length_eq_zero_iff.mp (by omega)

#print axioms phase_preserves
#print axioms phase_trial
#print axioms phase_success
#print axioms phase_finished
end
end AC2Prefix
