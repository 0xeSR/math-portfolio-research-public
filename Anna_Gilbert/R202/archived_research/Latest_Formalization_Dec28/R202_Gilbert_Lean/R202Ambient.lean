import GilbertQ7Fit
namespace R202Ambient
open GilbertQ7Core
open GilbertQ7Core.Vx
variable {N:Nat}

def leftDown (N:Nat):(i:Nat)→Walk (l (N:=N) i) (l 0)
 | 0 => .nil _
 | i+1 => .cons (v:=l i) (by exact Or.inr rfl) (leftDown N i)
def rightDown (N:Nat):(i:Nat)→Walk (r (N:=N) i) (r 0)
 | 0 => .nil _
 | i+1 => .cons (v:=r i) (by exact Or.inr rfl) (rightDown N i)
theorem leftDown_len (N i:Nat):(leftDown N i).len=i := by
  induction i with
  | zero=>rfl
  | succ i ih=>simp [leftDown,Walk.len,ih]
theorem rightDown_len (N i:Nat):(rightDown N i).len=i := by
  induction i with
  | zero=>rfl
  | succ i ih=>simp [rightDown,Walk.len,ih]

def side : Vx N→Bool
 | A _ | r _ => true
 | B _ | l _ | c _ => false
def bottom (N:Nat)(s:Bool):Vx N:=if s then r 0 else l 0
def toBottom (v:Vx N):Walk v (bottom N (side v)) :=
  match v with
  | A _ => .cons (v:=r 0) (by rfl) (.nil _)
  | B _ => .cons (v:=l 0) (by rfl) (.nil _)
  | l i => leftDown N i
  | r i => rightDown N i
  | c i => .cons (v:=l (i+1)) (by rfl) (leftDown N (i+1))

theorem toBottom_len (v:Vx N)(hv:keep v):(toBottom v).len≤N+2 := by
  cases v with
  | A j => simp [toBottom,Walk.len]
  | B j => simp [toBottom,Walk.len]
  | l i => change (leftDown N i).len≤N+2;rw [leftDown_len];simp [keep] at hv;omega
  | r i => change (rightDown N i).len≤N+2;rw [rightDown_len];simp [keep] at hv;omega
  | c i => change (leftDown N (i+1)).len+1≤N+2;rw [leftDown_len];simp [keep] at hv;omega

def joinBottom (N:Nat)(a b:Bool):Walk (bottom N a) (bottom N b) :=
  match a,b with
  | false,false => .nil _
  | true,true => .nil _
  | false,true => .cons (v:=r 0) (by exact ⟨rfl,rfl⟩) (.nil _)
  | true,false => .cons (v:=l 0) (by exact ⟨rfl,rfl⟩) (.nil _)

theorem joinBottom_len (N:Nat)(a b:Bool):(joinBottom N a b).len≤1 := by
  cases a <;> cases b <;> simp [joinBottom,Walk.len]

/-- Actual ambient ladder diameter witness, not just the marked metric. -/
theorem ambient_walk_bound (u v:{x:Vx N//keep x}):
    ∃p:FiniteWalk u v,p.val.len≤2*N+5 := by
  let p:Walk u.val v.val :=
    ((toBottom u.val).append (joinBottom N (side u.val) (side v.val))).append (toBottom v.val).reverse
  have hp:p.len≤2*N+5 := by
    dsimp [p]
    rw [Walk.len_append,Walk.len_append,Walk.len_reverse]
    have h1:=toBottom_len u.val u.property
    have h2:=toBottom_len v.val v.property
    have h3:=joinBottom_len N (side u.val) (side v.val)
    omega
  have hu:=fixed u.val u.property
  have hv:=fixed v.val v.property
  let q:Walk u.val v.val:=p.finiteFold.cast hu hv
  have hq:q.len=p.len := by dsimp [q];rw [Walk.cast_len,Walk.fold_len]
  refine ⟨⟨q,?_⟩,by rw [hq];exact hp⟩
  intro x hx
  change x∈(p.finiteFold.cast hu hv).support at hx
  rw [Walk.cast_support] at hx
  exact p.fold_support x hx

abbrev Vertex (N:Nat):= {x:Vx N//keep x}
noncomputable def ambientDist (u v:Vertex N):Nat :=
  Classical.choose (nat_minimum (fun k=>∃p:FiniteWalk u v,p.val.len=k)
    (by obtain ⟨p,hp⟩:=ambient_walk_bound u v;exact ⟨p.val.len,p,rfl⟩))

theorem ambientDist_spec (u v:Vertex N):
    (∃p:FiniteWalk u v,p.val.len=ambientDist u v) ∧
      ∀p:FiniteWalk u v,ambientDist u v≤p.val.len := by
  unfold ambientDist
  have h:=Classical.choose_spec (nat_minimum (fun k=>∃p:FiniteWalk u v,p.val.len=k)
    (by obtain ⟨p,hp⟩:=ambient_walk_bound u v;exact ⟨p.val.len,p,rfl⟩))
  exact ⟨h.1,fun p=>h.2 _ ⟨p,rfl⟩⟩

theorem ambientDist_bound (u v:Vertex N):ambientDist u v≤2*N+5 := by
  obtain ⟨p,hp⟩:=ambient_walk_bound u v
  exact Nat.le_trans ((ambientDist_spec u v).2 p) hp

theorem ambientDist_marked (i j:Idx N):
    ambientDist (mark i) (mark j)=dm i j := by
  obtain ⟨p,hp⟩:=(finite_marked_exact i j).1
  obtain ⟨q,hq⟩:=(ambientDist_spec (mark i) (mark j)).1
  have h1:ambientDist (mark i) (mark j)≤dm i j := by rw [←hp];exact (ambientDist_spec _ _).2 p
  have h2:dm i j≤ambientDist (mark i) (mark j) := by rw [←hq];exact (finite_marked_exact i j).2 q
  omega

structure AmbientTriangle (i j k:Vertex N) where
  p:FiniteWalk i j
  q:FiniteWalk j k
  s:FiniteWalk k i
  hp:p.val.len=ambientDist i j
  hq:q.val.len=ambientDist j k
  hs:s.val.len=ambientDist k i

theorem ambientTriangle_exists (i j k:Vertex N):Nonempty (AmbientTriangle i j k) := by
  obtain ⟨p,hp⟩:=(ambientDist_spec i j).1
  obtain ⟨q,hq⟩:=(ambientDist_spec j k).1
  obtain ⟨s,hs⟩:=(ambientDist_spec k i).1
  exact ⟨⟨p,q,s,hp,hq,hs⟩⟩

def AmbientNear {i j k:Vertex N}(p:FiniteWalk i j)(q:FiniteWalk j k)(s:FiniteWalk k i)(delta:Nat):Prop :=
  ∀v∈p.val.support,∃u,(u∈q.val.support∨u∈s.val.support)∧
    ∃w:Walk v u,w.len≤delta∧∀x∈w.support,keep x
def AmbientSlimLE {i j k:Vertex N}(T:AmbientTriangle i j k)(delta:Nat):Prop :=
  AmbientNear T.p T.q T.s delta ∧ AmbientNear T.q T.s T.p delta ∧ AmbientNear T.s T.p T.q delta

theorem ambientNear_diameter {i j k:Vertex N}(p:FiniteWalk i j)(q:FiniteWalk j k)(s:FiniteWalk k i):
    AmbientNear p q s (2*N+5) := by
  intro v hv
  let u:Vertex N:=⟨v,p.property v hv⟩
  obtain ⟨w,hw⟩:=ambient_walk_bound u j
  exact ⟨j.val,Or.inl q.val.begin_mem,w.val,hw,w.property⟩

theorem ambientSlimLE_diameter {i j k:Vertex N}(T:AmbientTriangle i j k):
    AmbientSlimLE T (2*N+5) :=
  ⟨ambientNear_diameter T.p T.q T.s,ambientNear_diameter T.q T.s T.p,ambientNear_diameter T.s T.p T.q⟩

noncomputable def ambientSlim {i j k:Vertex N}(T:AmbientTriangle i j k):Nat:=
  Classical.choose (nat_minimum (AmbientSlimLE T) ⟨2*N+5,ambientSlimLE_diameter T⟩)
theorem ambientSlim_spec {i j k:Vertex N}(T:AmbientTriangle i j k):
    AmbientSlimLE T (ambientSlim T) ∧ ∀delta,AmbientSlimLE T delta→ambientSlim T≤delta :=
  Classical.choose_spec (nat_minimum (AmbientSlimLE T) ⟨2*N+5,ambientSlimLE_diameter T⟩)
theorem ambientSlim_bound {i j k:Vertex N}(T:AmbientTriangle i j k):ambientSlim T≤2*N+5 :=
  (ambientSlim_spec T).2 _ (ambientSlimLE_diameter T)

def markedTriangle {i j k:Idx N}(T:AmbientTriangle (mark i) (mark j) (mark k)):Triangle i j k :=
  ⟨T.p,T.q,T.s,by rw [T.hp,ambientDist_marked],by rw [T.hq,ambientDist_marked],by rw [T.hs,ambientDist_marked]⟩

theorem ambientSlim_marked_equal {i j k:Idx N}(T:AmbientTriangle (mark i) (mark j) (mark k)):
    ambientSlim T=slim (markedTriangle T) := by
  have h1:=ambientSlim_spec T
  have h2:=slim_minimal (markedTriangle T)
  have h3:AmbientSlimLE T (slim (markedTriangle T)):=h2.1
  have h4:SlimLE (markedTriangle T) (ambientSlim T):=h1.1
  exact Nat.le_antisymm (h1.2 _ h3) (h2.2 _ h4)

#print axioms ambient_walk_bound
#print axioms ambientDist_marked
#print axioms ambientSlim_bound
#print axioms ambientSlim_marked_equal
end R202Ambient
