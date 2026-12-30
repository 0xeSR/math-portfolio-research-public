import EndpointSize
import IntervalWork
import BagDecision
/-! Q3. Evaluate the finite interval operations on a binary plan.
Families are mathematical finite sets. The choice of an order of
merges is arbitrary, and every completed order has the same semantics. -/
namespace Gilbert.IntervalProgram
open Gilbert.MergeIntervals Gilbert.EndpointSize Gilbert.IntervalExistence
open Gilbert.SPExact Gilbert.IntervalCharge Gilbert.SPComplete Gilbert.Network Finset
open scoped Classical

noncomputable def clean (A : Family) := (terminates (A.filter Good)).choose

lemma clean_ok (A : Family) : Valid (clean A) ∧ Separate (clean A) ∧
    (∀ x, Hits (clean A) x ↔ Hits A x) := by
  have v : Valid (A.filter Good) := fun _ h => (mem_filter.mp h).2
  obtain ⟨n,r⟩ := (terminates (A.filter Good)).choose_spec
  obtain ⟨d,k,_,e⟩ := normalized r v
  refine ⟨k,d,?_⟩
  intro x
  exact (e x).trans ⟨fun ⟨i,m,h⟩ => ⟨i,(mem_filter.mp m).1,h⟩,
    fun ⟨i,m,h⟩ => ⟨i,mem_filter.mpr ⟨m,good_of_mem h⟩,h⟩⟩

noncomputable def combine (op : Band → Band → Band) (p q : ℕ → Family) (c : ℕ) :=
  clean ((range (c+1)).biUnion fun i =>
    (p i ×ˢ q (c-i)).image (fun ij => op ij.1 ij.2))

lemma combine_iff (op : Band → Band → Band) (p q : ℕ → Family) (c : ℕ) (x : ℝ) :
    Hits (combine op p q c) x ↔ ∃ i ≤ c, ∃ I ∈ p i, ∃ J ∈ q (c-i), Mem (op I J) x := by
  unfold combine
  rw [(clean_ok _).2.2]
  constructor
  · rintro ⟨z,m,h⟩
    obtain ⟨i,l,t⟩ := mem_biUnion.mp m
    obtain ⟨⟨I,J⟩,a,rfl⟩ := mem_image.mp t
    exact ⟨i,Nat.le_of_lt_succ (mem_range.mp l),I,(mem_product.mp a).1,J,(mem_product.mp a).2,h⟩
  · rintro ⟨i,l,I,a,J,b,t⟩
    exact ⟨_,mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),
      mem_image.mpr ⟨(I,J),mem_product.mpr ⟨a,b⟩,rfl⟩⟩,t⟩

inductive Plan where
  | blank
  | edge (w : ℝ) (h : 0 ≤ w)
  | par (p q : Plan)
  | ser (p q : Plan)

noncomputable def eval (io : Bool) : Plan → ℕ → Family
  | .blank, _ => {⟨0,0,True,le_rfl⟩}
  | .edge w h, c => if c = 0 then {⟨w,w,False,h⟩}
      else if io then {⟨w,0,True,h⟩} else {⟨0,0,True,le_rfl⟩}
  | .par p q, c => combine meet (eval io p) (eval io q) c
  | .ser p q, c => combine star (eval io p) (eval io q) c

theorem ready (io : Bool) (p : Plan) (c : ℕ) :
    Valid (eval io p c) ∧ Separate (eval io p c) := by
  cases p with
  | blank => simp [eval,Valid,Separate,Good]
  | edge w h =>
    simp only [eval]
    split_ifs <;> simp [Valid,Separate,Good]
  | par p q | ser p q =>
    simp only [eval,combine]
    exact ⟨(clean_ok _).1,(clean_ok _).2.1⟩

def Exact (io : Bool) (p : Plan) (P : ℝ → ℕ → Prop) :=
  ∀ c x, Hits (eval io p c) x ↔ P x c

variable {V : Type*} [DecidableEq V] {S : Finset V} {E : List (Edge V)}
   {u v : V} {x : ℝ} {i j : ℕ} {io : Bool}

omit [DecidableEq V] in
lemma more (a : Feas S E u v x i io) (h : i ≤ j) : Feas S E u v x j io := by
  obtain ⟨d,p,e,l,k⟩ := a
  exact ⟨d,p,e,l.trans h,k⟩

lemma leaf {w : ℝ} (ne : u ≠ v) (h : 0 ≤ w) (io : Bool) :
    Exact io (.edge w h) (fun x c => Feas {u,v} [⟨u,v,w⟩] u v x c io) := by
  intro c x
  dsimp only
  rw [leaf_iff u v ne]
  cases io <;> cases c <;> simp [eval,Hits,Mem] <;> constructor <;> intro z <;> grind

lemma blank (ne : u ≠ v) (io : Bool) :
    Exact io .blank (fun x c => Feas {u,v} [] u v x c io) := by
  intro c x
  dsimp only
  rw [FreeLeaf.empty_iff u v ne]
  simp [eval,Hits,Mem]

variable {T : Finset V} {F : List (Edge V)} {m : V} {p q : Plan}

lemma par (a : Exact io p (fun x c => Feas S E u v x c io))
    (b : Exact io q (fun x c => Feas T F u v x c io))
    (hu : u ∈ S ∩ T) (hv : v ∈ S ∩ T) (meetEq : S ∩ T ⊆ {u,v})
    (e : ∀ z ∈ E, z.a ∈ S ∧ z.b ∈ S) (f : ∀ z ∈ F, z.a ∈ T ∧ z.b ∈ T) :
    Exact io (.par p q) (fun x c => Feas (S ∪ T) (E++F) u v x c io) := by
  intro c x
  dsimp only
  rw [eval,combine_iff,par_iff S T E F u v hu hv meetEq e f]
  constructor
  · rintro ⟨i,l,I,h,J,k,z⟩
    obtain ⟨s,t⟩ := (meet_iff x).mp z
    exact ⟨i,c-i,by omega,(a i x).mp ⟨I,h,s⟩,(b _ x).mp ⟨J,k,t⟩⟩
  · rintro ⟨i,j,l,s,t⟩
    obtain ⟨I,h,r⟩ := (a i x).mpr s
    obtain ⟨J,k,d⟩ := (b (c-i) x).mpr (more t (by omega))
    exact ⟨i,by omega,I,h,J,k,(meet_iff x).mpr ⟨r,d⟩⟩

lemma ser (a : Exact io p (fun x c => Feas S E u m x c io))
    (b : Exact io q (fun x c => Feas T F m v x c io))
    (hu : u ∈ S) (hm : m ∈ S) (hn : m ∈ T) (hv : v ∈ T) (meetEq : S ∩ T ⊆ {m})
    (um : u ≠ m) (mv : m ≠ v) (uv : u ≠ v)
    (e : ∀ z ∈ E, z.a ∈ S ∧ z.b ∈ S) (f : ∀ z ∈ F, z.a ∈ T ∧ z.b ∈ T) :
    Exact io (.ser p q) (fun x c => Feas (S ∪ T) (E++F) u v x c io) := by
  intro c z
  dsimp only
  rw [eval,combine_iff,ser_iff S T E F u m v hu hm hn hv meetEq um mv uv e f]
  constructor
  · rintro ⟨i,l,I,h,J,k,w⟩
    obtain ⟨x,y,r,s,xi,yi,_,t1,t2,t3⟩ :=
      (star_iff I J ((ready io p i).1 I h) ((ready io q _).1 J k) z).mp w
    exact ⟨x,y,i,c-i,by omega,xi,yi,t1,t2,t3,(a i x).mp ⟨I,h,r⟩,(b _ y).mp ⟨J,k,s⟩⟩
  · rintro ⟨x,y,i,j,l,xi,yi,t1,t2,t3,s,t⟩
    obtain ⟨I,h,r⟩ := (a i x).mpr s
    obtain ⟨J,k,d⟩ := (b (c-i) y).mpr (more t (by omega))
    exact ⟨i,by omega,I,h,J,k,(star_iff I J (good_of_mem r) (good_of_mem d) z).mpr
      ⟨x,y,r,d,xi,yi,by linarith,t1,t2,t3⟩⟩

end Gilbert.IntervalProgram
#print axioms Gilbert.IntervalProgram.ser
#print axioms Gilbert.IntervalProgram.par
