import GilbertPlanMetric
import GilbertBagElimination
namespace GilbertWalkMetric
open Lean.Grind GilbertQ3 GilbertWidthCompletion GilbertMetricGlue GilbertPlanMetric GilbertBagElimination
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {V:Type}
inductive Walk (D:V→V→Prop):V→V→Type where
 |nil (x:V):Walk D x x
 |cons {x y z:V}(e:D x y)(p:Walk D y z):Walk D x z
def walkVertices {D:V→V→Prop}{x y:V}:Walk D x y→List V
 |.nil x=>[x]
 |.cons e p=>x::walkVertices p
def walkWeight {D:V→V→Prop}(w:V→V→K){x y:V}:Walk D x y→K
 |.nil _=>0
 |.cons (x:=x) (y:=z) _ p=>w x z+walkWeight w p
def appendWalk {D:V→V→Prop}{x y z:V}(p:Walk D x y)(q:Walk D y z):Walk D x z:=
 match p with
 |.nil _=>q
 |.cons e p=>.cons e (appendWalk p q)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem append_weight {D:V→V→Prop}(w:V→V→K){x y z:V}(p:Walk D x y)(q:Walk D y z):
 walkWeight w (appendWalk p q)=walkWeight w p+walkWeight w q:=by
 induction p with
 |nil x=>simp[appendWalk,walkWeight];grind
 |cons e p ih=>simp[appendWalk,walkWeight,ih];grind
def reverseWalk {D:V→V→Prop}(h:∀x y,D x y→D y x){x y:V}(p:Walk D x y):Walk D y x:=
 match p with
 |.nil x=>.nil x
 |.cons (x:=x) (y:=z) e q=>appendWalk (reverseWalk h q) (.cons (h x z e) (.nil x))
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem reverse_weight {D:V→V→Prop}(h:∀x y,D x y→D y x)(w:V→V→K)(hW:∀x y,D x y→w x y=w y x)
 {x y:V}(p:Walk D x y):walkWeight w (reverseWalk h p)=walkWeight w p:=by
 induction p with
 |nil x=>rfl
 | @cons x z y e p ih=>
   change walkWeight w (appendWalk (reverseWalk h p) (.cons (h x z e) (.nil x)))=w x z+walkWeight w p
   rw[append_weight,ih]
   change walkWeight w p+(w z x+0)=w x z+walkWeight w p
   rw[←hW x z e]
   grind
theorem weight_nonneg {D:V→V→Prop}(w:V→V→K)(hW:∀x y,D x y→0≤w x y){x y:V}(p:Walk D x y):0≤walkWeight w p:=by
 induction p with
 |nil x=>change (0:K)≤0;grind
 | @cons x z y e p ih=>
   change 0≤w x z+walkWeight w p
   have H:=hW x z e
   grind
theorem suffix_walk {D:V→V→Prop}(w:V→V→K)(hW:∀x y,D x y→0≤w x y){x y:V}(p:Walk D x y)
 (a:V)(ha:a∈walkVertices p):
 ∃q:Walk D a y,(walkVertices p).Nodup→(walkVertices q).Nodup∧walkWeight w q≤walkWeight w p:=by
 induction p with
 |nil x=>
   have he:a=x:=by simpa[walkVertices] using ha
   subst a
   exact ⟨.nil x,fun h=>⟨h,Std.le_refl _⟩⟩
 | @cons x z y e p ih=>
   change a∈x::walkVertices p at ha
   rcases List.mem_cons.mp ha with he|ha
   · subst a;exact ⟨.cons e p,fun h=>⟨h,Std.le_refl _⟩⟩
   · obtain ⟨q,hq⟩:=ih ha
     refine ⟨q,?_⟩
     intro h
     have hN:(walkVertices p).Nodup:=(List.nodup_cons.mp h).2
     have H:=hq hN
     refine ⟨H.1,?_⟩
     change walkWeight w q≤w x z+walkWeight w p
     have hE:=hW x z e
     grind
theorem simplify_walk {D:V→V→Prop}(w:V→V→K)(hW:∀x y,D x y→0≤w x y){x y:V}(p:Walk D x y):
 ∃q:Walk D x y,(walkVertices q).Nodup∧walkWeight w q≤walkWeight w p:=by
 induction p with
 |nil x=>exact ⟨.nil x,by simp[walkVertices],Std.le_refl _⟩
 | @cons x z y e p ih=>
   obtain ⟨q,hN,hq⟩:=ih
   by_cases hx:x∈walkVertices q
   · obtain ⟨r,hr⟩:=suffix_walk w hW q x hx
     have hh:=hr hN
     refine ⟨r,hh.1,?_⟩
     have hE:=hW x z e
     change walkWeight w r≤w x z+walkWeight w p
     grind
   · refine ⟨.cons e q,List.nodup_cons.mpr ⟨hx,hN⟩,?_⟩
     change w x z+walkWeight w q≤w x z+walkWeight w p
     grind
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem walk_inside {D:V→V→Prop}{S:V→Prop}(h:∀x y,D x y→S x∧S y){x y:V}(p:Walk D x y)(hx:S x):
 ∀a,a∈walkVertices p→S a:=by
 induction p with
 |nil x=>
   intro a ha
   have he:a=x:=by simpa[walkVertices] using ha
   exact he.symm▸hx
 | @cons x z y e p ih=>
   intro a ha
   change a∈x::walkVertices p at ha
   rcases List.mem_cons.mp ha with rfl|ha
   · exact hx
   · exact ih (h x z e).2 a ha
def words (L:List V):Nat→List (List V)
 |0=>[[]]
 |n+1=>[]::(L.flatMap (fun v=>(words L n).map (fun w=>v::w)))
theorem words_complete (L W:List V)(n:Nat)(hL:W.length≤n)(hS:∀x,x∈W→x∈L):W∈words L n:=by
 induction n generalizing W with
 |zero=>have h:W=[]:=List.length_eq_zero_iff.mp (by omega);subst W;exact by simp[words]
 |succ n ih=>
   cases W with
   |nil=>simp[words]
   |cons x W=>
     have hx:=hS x (by simp)
     have hW:=ih W (by simp at hL;omega) (fun y hy=>hS y (by simp[hy]))
     unfold words
     apply List.mem_cons.mpr
     right
     apply List.mem_flatMap.mpr
     exact ⟨x,hx,List.mem_map.mpr ⟨W,hW,rfl⟩⟩
theorem walk_word {D:V→V→Prop}{S:V→Prop}(h:∀x y,D x y→S x∧S y)(L:List V)(hL:∀x,S x→x∈L)
 {x y:V}(p:Walk D x y)(hx:S x)(hn:(walkVertices p).Nodup):
 walkVertices p∈words L L.length:=by
 have H:∀a,a∈walkVertices p→a∈L:=fun a ha=>hL a (walk_inside h p hx a ha)
 have hLen:=List.Nodup.length_le_of_subset hn H
 exact words_complete L _ _ hLen H
def listWeight (w:V→V→K):List V→K
 |a::b::t=>w a b+listWeight w (b::t)
 | _=>0
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem walk_listWeight {D:V→V→Prop}(w:V→V→K){x y:V}(p:Walk D x y):listWeight w (walkVertices p)=walkWeight w p:=by
 induction p with
 |nil x=>rfl
 | @cons x z y e p ih=>
   cases p with
   |nil z=>rfl
   | @cons z a y e' q=>
     change w x z+listWeight w (z::walkVertices q)=w x z+walkWeight w (.cons e' q)
     exact congrArg (fun a=>w x z+a) ih
noncomputable def candidate {D:V→V→Prop}(w:V→V→K)(cap:K)(x y:V)(W:List V):K:=open Classical in
 if ∃p:Walk D x y,walkVertices p=W then listWeight w W else cap
noncomputable def minList : K→List K→K
 |c,[]=>c
 |c,a::l=>minK a (minList c l)
theorem minList_cap (c:K)(L:List K):minList c L≤c:=by
 induction L with
 |nil=>exact Std.le_refl _
 |cons a L ih=>exact Std.le_trans (min_le_both _ _).2 ih
theorem minList_le (c:K)(L:List K)(a:K)(ha:a∈L):minList c L≤a:=by
 induction L with
 |nil=>contradiction
 |cons b L ih=>
   rcases List.mem_cons.mp ha with rfl|ha
   · exact (min_le_both _ _).1
   · exact Std.le_trans (min_le_both _ _).2 (ih ha)
omit [Field K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem minList_realized (c:K)(L:List K):minList c L=c∨minList c L∈L:=by
 induction L with
 |nil=>exact Or.inl rfl
 |cons a L ih=>
   have H:=min_either a (minList c L)
   change minK a (minList c L)=c∨minK a (minList c L)∈a::L
   rcases H with h|h
   · exact Or.inr (List.mem_cons.mpr (Or.inl h))
   · rw[h]
     rcases ih with h|h
     · exact Or.inl h
     · exact Or.inr (List.mem_cons.mpr (Or.inr h))
noncomputable def distance {D:V→V→Prop}(w:V→V→K)(cap:K)(L:List V)(x y:V):K:=
 minList cap ((words L L.length).map (candidate (D:=D) w cap x y))
theorem distance_cap {D:V→V→Prop}(w:V→V→K)(cap:K)(L:List V)(x y:V):distance (D:=D) w cap L x y≤cap:=minList_cap _ _
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem distance_realized {D:V→V→Prop}(w:V→V→K)(cap:K)(L:List V)(x y:V):
 distance (D:=D) w cap L x y=cap∨∃p:Walk D x y,distance (D:=D) w cap L x y=walkWeight w p:=by
 have H:=minList_realized cap ((words L L.length).map (candidate (D:=D) w cap x y))
 change distance (D:=D) w cap L x y=cap∨distance (D:=D) w cap L x y∈_ at H
 rcases H with h|h
 · exact Or.inl h
 · obtain ⟨W,hW,he⟩:=List.mem_map.mp h
   unfold candidate at he
   by_cases h:∃p:Walk D x y,walkVertices p=W
   · rw[if_pos h] at he
     obtain ⟨p,hp⟩:=h
     rw[←hp,walk_listWeight] at he
     exact Or.inr ⟨p,he.symm⟩
   · rw[if_neg h] at he
     exact Or.inl he.symm
theorem distance_le_walk {D:V→V→Prop}{S:V→Prop}(h:∀x y,D x y→S x∧S y)(L:List V)(hL:∀x,S x→x∈L)
 (w:V→V→K)(hW:∀x y,D x y→0≤w x y)(cap:K){x y:V}(hx:S x)(p:Walk D x y):
 distance (D:=D) w cap L x y≤walkWeight w p:=by
 obtain ⟨q,hn,hq⟩:=simplify_walk w hW p
 have hQ:=walk_word h L hL q hx hn
 have H:=minList_le cap ((words L L.length).map (candidate (D:=D) w cap x y)) (candidate w cap x y (walkVertices q)) (List.mem_map.mpr ⟨_,hQ,rfl⟩)
 have he:candidate (D:=D) w cap x y (walkVertices q)=walkWeight w q:=by
   unfold candidate
   rw[if_pos ⟨q,rfl⟩,walk_listWeight]
 rw[he] at H
 exact Std.le_trans H hq
theorem distance_PM {D:V→V→Prop}{S:V→Prop}(h:∀x y,D x y→S x∧S y)(hSym:∀x y,D x y→D y x)(L:List V)(hL:∀x,S x→x∈L)
 (w:V→V→K)(hW:∀x y,D x y→0≤w x y)(hWS:∀x y,D x y→w x y=w y x)(cap:K)(hCap:0≤cap):
 PM S (distance (D:=D) w cap L):=by
 let d:=distance (D:=D) w cap L
 have hN:∀x y,0≤d x y:=by
   intro x y
   rcases distance_realized (D:=D) w cap L x y with he|⟨p,he⟩
   · change d x y=cap at he;rw[he];exact hCap
   · change d x y=walkWeight w p at he;rw[he];exact weight_nonneg w hW p
 have hC:∀x y,d x y≤cap:=distance_cap w cap L
 have hP:∀x y,S x→∀p:Walk D x y,d x y≤walkWeight w p:=fun _ _ hx p=>distance_le_walk h L hL w hW cap hx p
 refine ⟨?_,?_,?_⟩
 · intro x hx
   have H:=hP x x hx (.nil x)
   change d x x≤0 at H
   exact Std.le_antisymm H (hN x x)
 · intro x hx y hy
   have H:∀x y,S y→d y x≤d x y:=by
     intro x y hy
     rcases distance_realized (D:=D) w cap L x y with he|⟨p,he⟩
     · change d x y=cap at he;rw[he];exact hC _ _
     · change d x y=walkWeight w p at he;rw[he]
       have hh:=hP y x hy (reverseWalk hSym p)
       rwa[reverse_weight hSym w hWS] at hh
   exact Std.le_antisymm (H y x hx) (H x y hy)
 · intro x hx y hy z hz
   change d x z≤d x y+d y z
   rcases distance_realized (D:=D) w cap L x y with hxy|⟨p,hxy⟩
   · change d x y=cap at hxy;rw[hxy];have h1:=hC x z;have h2:=hN y z;grind
   · rcases distance_realized (D:=D) w cap L y z with hyz|⟨q,hyz⟩
     · change d y z=cap at hyz;rw[hyz];have h1:=hC x z;have h2:=hN x y;grind
     · change d x y=walkWeight w p at hxy
       change d y z=walkWeight w q at hyz
       rw[hxy,hyz]
       have H:=hP x z hx (appendWalk p q)
       rwa[append_weight] at H
def Consistent (D:V→V→Prop)(w:V→V→K):Prop:=∀x y,D x y→∀p:Walk D x y,w x y≤walkWeight w p
theorem distance_edge {D:V→V→Prop}{S:V→Prop}(h:∀x y,D x y→S x∧S y)(L:List V)(hL:∀x,S x→x∈L)
 (w:V→V→K)(hW:∀x y,D x y→0≤w x y)(cap:K)(hCap:∀x y,D x y→w x y≤cap)(hCon:Consistent D w)
 (x y:V)(he:D x y):distance (D:=D) w cap L x y=w x y:=by
 have H:=distance_le_walk h L hL w hW cap (h x y he).1 (.cons he (.nil y))
 change distance (D:=D) w cap L x y≤w x y+0 at H
 have H1:distance (D:=D) w cap L x y≤w x y:=by grind
 apply Std.le_antisymm H1
 rcases distance_realized (D:=D) w cap L x y with hh|⟨p,hh⟩
 · rw[hh];exact hCap x y he
 · rw[hh];exact hCon x y he p
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem walk_end {D:V→V→Prop}{S:V→Prop}(h:∀x y,D x y→S x∧S y){x y:V}(p:Walk D x y)(hx:S x):S y:=by
 induction p with
 |nil x=>exact hx
 | @cons x z y e p ih=>exact ih (h x z e).2
theorem PM_walk {D:V→V→Prop}{S:V→Prop}(h:∀x y,D x y→S x∧S y)(w:V→V→K)(d:V→V→K)(hd:PM S d)
 (hEq:∀x y,D x y→d x y=w x y):Consistent D w:=by
 have H:∀x y,S x→∀p:Walk D x y,d x y≤walkWeight w p:=by
   intro x y hx p
   induction p with
   |nil x=>rw[hd.zero x hx];exact Std.le_refl _
   | @cons x z y e p ih=>
     have hz: S z:=(h x z e).2
     have hy:S y:=walk_end h p hz
     have T:=hd.tri x hx z hz y hy
     rw[hEq x z e] at T
     have hI:=ih hz
     change d x y≤w x z+walkWeight w p
     grind
 intro x y he p
 rw[←hEq x y he]
 exact H x y (h x y he).1 p
end GilbertWalkMetric
#print axioms GilbertWalkMetric.distance_PM
#print axioms GilbertWalkMetric.distance_edge
#print axioms GilbertWalkMetric.PM_walk
