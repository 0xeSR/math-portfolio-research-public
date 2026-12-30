import GilbertSix
set_option linter.unusedSimpArgs false
namespace GilbertSixFaces
open GilbertSix
abbrev D (M:Nat):=Fin M×Bool
abbrev Loc (N:Nat):=Fin N×Fin 3
abbrev Dart (N M:Nat):=E N M×Bool
def flip {M:Nat}(d:D M):D M:=(d.1,!d.2)
def slotOf {N M:Nat}(H:Host N M)(d:D M):Loc N:=(H.atVertex d.1 d.2,H.port d.1 d.2)
theorem slot_inj {N M:Nat}(H:Host N M)(d f:D M)(h:slotOf H d=slotOf H f):d=f:=by
 have hv:=congrArg Prod.fst h
 have hp:=congrArg Prod.snd h
 exact Prod.ext (H.port_distinct _ _ _ _ hv hp).1 (H.port_distinct _ _ _ _ hv hp).2
noncomputable def occ {N M:Nat}(H:Host N M)(i:Loc N):Option (D M):=by
 classical
 exact if h:∃d,slotOf H d=i then some (Classical.choose h) else none
theorem occ_used {N M:Nat}(H:Host N M)(d:D M):occ H (slotOf H d)=some d:=by
 classical
 unfold occ
 have h:∃f,slotOf H f=slotOf H d:=⟨d,rfl⟩
 rw [dif_pos h]
 exact congrArg some (slot_inj H _ _ (Classical.choose_spec h))
theorem occ_label {N M:Nat}(H:Host N M)(i:Loc N)(d:D M)(h:occ H i=some d):slotOf H d=i:=by
 classical
 unfold occ at h
 split at h
 · rename_i hx
   have he:=Option.some.inj h
   rw [←he]
   exact Classical.choose_spec hx
 · contradiction
noncomputable def mate {N M:Nat}(H:Host N M)(i:Loc N):Loc N:=
 match occ H i with | some d=>slotOf H (flip d) | none=>i
theorem mate_used {N M:Nat}(H:Host N M)(d:D M):mate H (slotOf H d)=slotOf H (flip d):=by
 simp [mate,occ_used]
theorem mate_invol {N M:Nat}(H:Host N M)(i:Loc N):mate H (mate H i)=i:=by
 cases h:occ H i with
 | none=>simp [mate,h]
 | some d=>
   have hh:=occ_label H i d h
   rw [←hh,mate_used,mate_used]
   cases d with
   | mk e r=>cases r <;> rfl
def nextP (p:Fin 3):Fin 3:=⟨(p.val+1)%3,by omega⟩
def next {N:Nat}(i:Loc N):Loc N:=(i.1,nextP i.2)
theorem next_port (p:Fin 3):A (nextP p)=B p:=by decide +revert
def locA {N M:Nat}(i:Loc N):V N M:=.loc i.1 (A i.2)
def locB {N M:Nat}(i:Loc N):V N M:=.loc i.1 (B i.2)
theorem next_vertex {N M:Nat}(i:Loc N):locA (M:=M) (next i)=locB i:=by
 simp [locA,locB,next,next_port]
def dsrc {N M:Nat}(H:Host N M)(d:Dart N M):V N M:=if d.2 then (ends H d.1).2 else (ends H d.1).1
def ddst {N M:Nat}(H:Host N M)(d:Dart N M):V N M:=if d.2 then (ends H d.1).1 else (ends H d.1).2
def opp {N M:Nat}(d:Dart N M):Dart N M:=(d.1,!d.2)
def revWord {N M:Nat}(L:List (Dart N M)):List (Dart N M):=L.reverse.map opp
inductive OTrail {N M:Nat}(H:Host N M):V N M→V N M→List (Dart N M)→Prop where
 | nil (u):OTrail H u u []
 | dart (d:Dart N M):OTrail H (dsrc H d) (ddst H d) [d]
 | cat {u v z L R}:OTrail H u v L→OTrail H v z R→OTrail H u z (L++R)
theorem opp_src {N M:Nat}(H:Host N M)(d:Dart N M):dsrc H (opp d)=ddst H d:=by
 cases d with | mk e r=>cases r <;> rfl
theorem opp_dst {N M:Nat}(H:Host N M)(d:Dart N M):ddst H (opp d)=dsrc H d:=by
 cases d with | mk e r=>cases r <;> rfl
theorem trail_rev {N M:Nat}{H:Host N M}{u v:V N M}{L:List (Dart N M)}
 (h:OTrail H u v L):OTrail H v u (revWord L):=by
 induction h with
 | nil => exact .nil _
 | dart d =>
   simpa [revWord,opp_src,opp_dst] using (OTrail.dart (H:=H) (opp d))
 | cat _ _ ih1 ih2 =>
   simpa [revWord,List.reverse_append,List.map_append] using OTrail.cat ih2 ih1
def rim {N M:Nat}(v:Fin N)(p:Fin 3):List (Dart N M):=
 if p=0 then [(.chain v 1,false),(.chain v 2,false)]
 else if p=1 then [(.chain v 3,false),(.chain v 4,false),(.chain v 5,false)]
 else [(.heavy v,true),(.chain v 0,false)]
theorem rim_trail {N M:Nat}(H:Host N M)(v:Fin N)(p:Fin 3):
 OTrail H (locA (v,p)) (locB (v,p)) (rim v p):=by
 have hp:p=0∨p=1∨p=2:=by omega
 rcases hp with rfl|rfl|rfl
 · exact .cat (.dart (.chain v 1,false)) (.dart (.chain v 2,false))
 · exact .cat (.dart (.chain v 3,false)) (.cat (.dart (.chain v 4,false)) (.dart (.chain v 5,false)))
 · exact .cat (.dart (.heavy v,true)) (.dart (.chain v 0,false))
def strand {N M:Nat}(d:D M):List (Dart N M):=
 if d.2 then [(.stripHeavy d.1,true)] else [(.strip1 d.1,false),(.strip2 d.1,false),(.strip3 d.1,false)]
theorem strand_trail {N M:Nat}(H:Host N M)(d:D M):
 OTrail H (locB (slotOf H d)) (locA (slotOf H (flip d))) (strand d):=by
 cases d with
 | mk e r=>
   cases r
   · exact .cat (.dart (.strip1 e,false)) (.cat (.dart (.strip2 e,false)) (.dart (.strip3 e,false)))
   · exact .dart (.stripHeavy e,true)
def portword {N M:Nat}(d:D M):List (Dart N M):=[(.port d.1 d.2,false)]
theorem port_trail {N M:Nat}(H:Host N M)(d:D M):
 OTrail H (locA (slotOf H d)) (locB (slotOf H d)) (portword d):=OTrail.dart (.port d.1 d.2,false)
def cent {N M:Nat}(v:Fin N):List (Dart N M):=revWord (rim v 0++rim v 1++rim v 2)
theorem cent_closed {N M:Nat}(H:Host N M)(v:Fin N):
 OTrail H (V.loc v 1) (V.loc v 1) (cent v):=by
 exact trail_rev (.cat (.cat (rim_trail H v 0) (rim_trail H v 1)) (rim_trail H v 2))
def ear {N M:Nat}(H:Host N M)(d:D M):List (Dart N M):=
 rim (slotOf H d).1 (slotOf H d).2 ++ revWord (portword d)
theorem ear_closed {N M:Nat}(H:Host N M)(d:D M):
 OTrail H (locA (slotOf H d)) (locA (slotOf H d)) (ear H d):=
 .cat (rim_trail H _ _) (trail_rev (port_trail H d))
def strip {N M:Nat}(e:Fin M):List (Dart N M):=
 portword (e,false)++strand (e,false)++portword (e,true)++strand (e,true)
theorem strip_closed {N M:Nat}(H:Host N M)(e:Fin M):
 OTrail H (locA (slotOf H (e,false))) (locA (slotOf H (e,false))) (strip e):=
 .cat (.cat (.cat (port_trail H (e,false)) (strand_trail H (e,false))) (port_trail H (e,true))) (strand_trail H (e,true))
noncomputable def outer {N M:Nat}(H:Host N M)(i:Loc N):List (Dart N M):=
 match occ H i with |none=>rim i.1 i.2 |some d=>revWord (strand d)
noncomputable def outNext {N M:Nat}(H:Host N M)(i:Loc N):Loc N:=mate H (next i)
theorem outer_trail {N M:Nat}(H:Host N M)(i:Loc N):
 OTrail H (locA (mate H i)) (locA (mate H (outNext H i))) (outer H i):=by
 unfold outNext
 rw [mate_invol,next_vertex]
 cases h:occ H i with
 | none => simpa [mate,outer,h] using rim_trail H i.1 i.2
 | some d =>
   have hh:=occ_label H i d h
   rw [←hh]
   simpa [mate_used,outer,occ_used] using trail_rev (strand_trail H d)
#print axioms cent_closed
#print axioms ear_closed
#print axioms strip_closed
#print axioms outer_trail
inductive Row (N M:Nat) where
 | central (v:Fin N)
 | portEar (d:D M)
 | stripFace (e:Fin M)
 | lifted (i:Loc N)
 deriving DecidableEq
noncomputable def word {N M:Nat}(H:Host N M):Row N M→List (Dart N M)
 | .central v=>cent v
 | .portEar d=>ear H d
 | .stripFace e=>strip e
 | .lifted i=>outer H i
def rimP (i:Fin 6):Fin 3 :=if i=0 then 2 else if i.val<3 then 0 else 1
noncomputable def rimOwner {N M:Nat}(H:Host N M)(i:Loc N):Row N M:=
 match occ H i with |some d=>.portEar d |none=>.lifted i
noncomputable def owner {N M:Nat}(H:Host N M):Dart N M→Row N M
 | (.chain v i,b)=>if b then .central v else rimOwner H (v,rimP i)
 | (.heavy v,b)=>if b then rimOwner H (v,2) else .central v
 | (.port e r,b)=>if b then .portEar (e,r) else .stripFace e
 | (.strip1 e,b)=>if b then .lifted (slotOf H (e,false)) else .stripFace e
 | (.strip2 e,b)=>if b then .lifted (slotOf H (e,false)) else .stripFace e
 | (.strip3 e,b)=>if b then .lifted (slotOf H (e,false)) else .stripFace e
 | (.stripHeavy e,b)=>if b then .stripFace e else .lifted (slotOf H (e,true))
theorem rim_chain_mem {N M:Nat}(v:Fin N)(i:Fin 6):(.chain v i,false)∈rim (M:=M) v (rimP i):=by
 have h:i=0∨i=1∨i=2∨i=3∨i=4∨i=5:=by omega
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rim,rimP,show 3≤(3:Fin 6).val by decide,show 3≤(4:Fin 6).val by decide,show 3≤(5:Fin 6).val by decide,show ¬(3:Fin 6).val<3 by decide,show ¬(4:Fin 6).val<3 by decide,show ¬(5:Fin 6).val<3 by decide]
theorem rim_heavy_mem {N M:Nat}(v:Fin N):(.heavy v,true)∈rim (M:=M) v 2:=by simp [rim]
theorem opp_opp {N M:Nat}(d:Dart N M):opp (opp d)=d:=by
 cases d with |mk e r=>cases r <;> rfl
theorem mem_revword {N M:Nat}(d:Dart N M)(l:List (Dart N M)):d∈revWord l↔opp d∈l:=by
 simp only [revWord,List.mem_map,List.mem_reverse]
 constructor
 · rintro ⟨x,h,he⟩
   rw [←he,opp_opp]
   exact h
 · intro h
   exact ⟨opp d,h,opp_opp _⟩
theorem rim_owner_mem {N M:Nat}(H:Host N M)(i:Loc N)(x:Dart N M)(h:x∈rim i.1 i.2):
 x∈word H (rimOwner H i):=by
 cases he:occ H i with
 |none=>simpa [rimOwner,he,word,outer] using h
 |some d=>
   have hh:=occ_label H i d he
   rw [←hh] at h
   simp [rimOwner,he,word,ear,h]
theorem owner_mem {N M:Nat}(H:Host N M)(x:Dart N M):x∈word H (owner H x):=by
 rcases x with ⟨e,b⟩
 cases e <;> cases b
 · exact rim_owner_mem H _ _ (rim_chain_mem _ _)
 · rename_i v i
   have h:=rim_chain_mem (M:=M) v i
   have hi:rimP i=0∨rimP i=1∨rimP i=2:=by omega
   rcases hi with he|he|he <;> rw [he] at h <;>
     simp [owner,word,cent,mem_revword,opp,h]
 · simp [owner,word,cent,mem_revword,opp,rim]
 · exact rim_owner_mem H _ _ (rim_heavy_mem _)
 · rename_i e r
   cases r <;> simp [owner,word,strip,portword,strand]
 · simp [owner,word,ear,mem_revword,opp,portword]
 · simp [owner,word,strip,portword,strand]
 · simp [owner,word,outer,occ_used,mem_revword,opp,strand]
 · simp [owner,word,strip,portword,strand]
 · simp [owner,word,outer,occ_used,mem_revword,opp,strand]
 · simp [owner,word,strip,portword,strand]
 · simp [owner,word,outer,occ_used,mem_revword,opp,strand]
 · simp [owner,word,outer,occ_used,mem_revword,opp,strand]
 · simp [owner,word,strip,portword,strand]
#print axioms owner_mem
theorem owner_rim {N M:Nat}(H:Host N M)(v:Fin N)(p:Fin 3)(x:Dart N M)(hx:x∈rim v p):
 owner H x=rimOwner H (v,p) ∧ owner H (opp x)=.central v:=by
 have hp:p=0∨p=1∨p=2:=by omega
 rcases hp with rfl|rfl|rfl
 · simp [rim] at hx
   rcases hx with rfl|rfl <;> simp [owner,opp,rimP]
 · simp [rim] at hx
   rcases hx with rfl|rfl|rfl <;> simp [owner,opp,rimP,show ¬(3:Fin 6).val<3 by decide,show ¬(4:Fin 6).val<3 by decide,show ¬(5:Fin 6).val<3 by decide]
 · simp [rim] at hx
   rcases hx with rfl|rfl <;> simp [owner,opp,rimP]
theorem owner_strand {N M:Nat}(H:Host N M)(d:D M)(x:Dart N M)(hx:x∈strand d):
 owner H x=.stripFace d.1 ∧ owner H (opp x)=.lifted (slotOf H d):=by
 cases d with
 | mk e r =>
   cases r
   · simp [strand] at hx
     rcases hx with rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
   · simp [strand] at hx
     subst x
     exact ⟨rfl,rfl⟩
theorem owner_port {N M:Nat}(H:Host N M)(d:D M)(x:Dart N M)(hx:x∈portword d):
 owner H x=.stripFace d.1 ∧ owner H (opp x)=.portEar d:=by
 simp [portword] at hx
 subst x
 cases d
 exact ⟨rfl,rfl⟩
theorem word_owner {N M:Nat}(H:Host N M)(r:Row N M)(x:Dart N M)(hx:x∈word H r):
 owner H x=r:=by
 cases r with
 | central v =>
   change x∈revWord (rim v 0++rim v 1++rim v 2) at hx
   rw [mem_revword] at hx
   simp only [List.mem_append] at hx
   rcases hx with (h|h)|h
   all_goals
     have hh:owner H (opp (opp x))=.central v:=(owner_rim H _ _ _ h).2
     simpa [opp_opp] using hh
 | portEar d =>
   change x∈rim (slotOf H d).1 (slotOf H d).2 ++ revWord (portword d) at hx
   rw [List.mem_append] at hx
   rcases hx with h|h
   · have hh:owner H x=rimOwner H (slotOf H d):=(owner_rim H _ _ _ h).1
     exact hh.trans (by simp [rimOwner,occ_used])
   · rw [mem_revword] at h
     simpa [opp_opp] using (owner_port H d (opp x) h).2
 | stripFace e =>
   change x∈portword (e,false)++strand (e,false)++portword (e,true)++strand (e,true) at hx
   simp only [List.mem_append] at hx
   rcases hx with ((h|h)|h)|h
   · exact (owner_port H _ _ h).1
   · exact (owner_strand H _ _ h).1
   · exact (owner_port H _ _ h).1
   · exact (owner_strand H _ _ h).1
 | lifted i =>
   change x∈outer H i at hx
   cases he:occ H i with
   |none =>
     have h:x∈rim i.1 i.2:=by simpa [outer,he] using hx
     exact (owner_rim H _ _ _ h).1.trans (by simp [rimOwner,he])
   |some d =>
     have h:opp x∈strand d:=by simpa [outer,he,mem_revword] using hx
     have hh:owner H (opp (opp x))=.lifted (slotOf H d):=(owner_strand H _ _ h).2
     simpa [opp_opp,occ_label H i d he] using hh
theorem unique_owner {N M:Nat}(H:Host N M)(x:Dart N M):
 ∃r:Row N M,x∈word H r∧∀s,x∈word H s→s=r:=
 ⟨owner H x,owner_mem H x,fun s h=>(word_owner H s x h).symm⟩
theorem word_nodup {N M:Nat}(H:Host N M)(r:Row N M):(word H r).Nodup:=by
 cases r with
 | central v=>simp [word,cent,rim,revWord,opp]
 | portEar d=>
   have hp:(slotOf H d).2=0∨(slotOf H d).2=1∨(slotOf H d).2=2:=by omega
   simp [word,ear,rim,revWord,portword,opp]
   rcases hp with h|h|h <;> rw [h] <;> simp
 | stripFace e=>simp [word,strip,portword,strand]
 | lifted i=>
   change (outer H i).Nodup
   cases he:occ H i with
   |none=>
     have hp:i.2=0∨i.2=1∨i.2=2:=by omega
     rcases hp with h|h|h <;> simp [outer,he,rim,h]
   |some d=>
     cases d with
     |mk e b=>cases b <;> simp [outer,he,strand,revWord,opp]
#print axioms unique_owner
#print axioms word_nodup
inductive SlotTrail {N M:Nat}(H:Host N M):Loc N→Loc N→List (Loc N)→Prop where
 | nil (i):SlotTrail H i i []
 | cons {i j L}:SlotTrail H (outNext H i) j L→SlotTrail H i j (i::L)
theorem lift_slot_trail {N M:Nat}{H:Host N M}{i j:Loc N}{L:List (Loc N)}
 (p:SlotTrail H i j L):
 OTrail H (locA (mate H i)) (locA (mate H j)) (L.flatMap (outer H)):=by
 induction p with
 | nil => exact .nil _
 | cons h ih => exact .cat (outer_trail H _) ih
structure SourceFaces {N M:Nat}(H:Host N M) where
 cycles:List (List (Loc N))
 closed:∀L∈cycles, L≠[] ∧ ∃i,SlotTrail H i i L
 unique:cycles.flatten.Nodup
 complete:∀i:Loc N,i∈cycles.flatten
def leftD (M:Nat):List (D M):=(List.finRange M).map (fun e=>(e,false))
def rightD (M:Nat):List (D M):=(List.finRange M).map (fun e=>(e,true))
def allD (M:Nat):List (D M):=leftD M++rightD M
theorem allD_mem {M:Nat}(d:D M):d∈allD M:=by
 cases d with |mk e b=>cases b <;> simp [allD,leftD,rightD,List.mem_finRange]
theorem nodup_map_inj {A B:Type}(f:A→B)(L:List A)(h:L.Nodup)(hi:∀x y,f x=f y→x=y):(L.map f).Nodup:=by
 induction L with
 |nil=>simp
 |cons a l ih=>
   rw [List.nodup_cons] at h
   simp only [List.map_cons,List.nodup_cons,List.mem_map]
   refine ⟨?_,ih h.2⟩
   rintro ⟨x,hx,he⟩
   rw [hi _ _ he] at hx
   exact h.1 hx
theorem allD_nodup (M:Nat):(allD M).Nodup:=by
 unfold allD
 rw [List.nodup_append]
 refine ⟨nodup_map_inj _ _ (List.nodup_finRange _) (fun _ _ h=>Prod.mk.inj h|>.1),
    nodup_map_inj _ _ (List.nodup_finRange _) (fun _ _ h=>Prod.mk.inj h|>.1),?_⟩
 intro a ha b hb he
 obtain ⟨e,_,rfl⟩:=List.mem_map.mp ha
 obtain ⟨f,_,rfl⟩:=List.mem_map.mp hb
 have hh:=congrArg Prod.snd he
 contradiction
noncomputable def allRows {N M:Nat}{H:Host N M}(S:SourceFaces H):List (Row N M):=
 (List.finRange N).map Row.central ++ (allD M).map Row.portEar ++
 (List.finRange M).map Row.stripFace ++ S.cycles.flatten.map Row.lifted
theorem allRows_mem {N M:Nat}{H:Host N M}(S:SourceFaces H)(r:Row N M):
 r∈allRows S:=by
 unfold allRows
 rw [List.mem_append,List.mem_append,List.mem_append]
 cases r with
 |central v=>exact Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨v,List.mem_finRange _,rfl⟩)))
 |portEar d=>exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨d,allD_mem d,rfl⟩)))
 |stripFace e=>exact Or.inl (Or.inr (List.mem_map.mpr ⟨e,List.mem_finRange _,rfl⟩))
 |lifted i=>exact Or.inr (List.mem_map.mpr ⟨i,S.complete i,rfl⟩)
theorem allRows_nodup {N M:Nat}{H:Host N M}(S:SourceFaces H):(allRows S).Nodup:=by
 unfold allRows
 repeat rw [List.nodup_append]
 refine ⟨⟨⟨nodup_map_inj _ _ (List.nodup_finRange _) (fun _ _ h=>Row.central.inj h),
   nodup_map_inj _ _ (allD_nodup _) (fun _ _ h=>Row.portEar.inj h),?_⟩,
   nodup_map_inj _ _ (List.nodup_finRange _) (fun _ _ h=>Row.stripFace.inj h),?_⟩,
   nodup_map_inj _ _ S.unique (fun _ _ h=>Row.lifted.inj h),?_⟩
 all_goals
   intro a ha b hb h
   simp only [List.mem_append,List.mem_map] at ha hb
   grind
theorem flatmap_unique {A B:Type}(f:A→List B)(L:List A)
 (hn:L.Nodup)(hrow:∀a,(f a).Nodup)(hdis:∀a b x,x∈f a→x∈f b→a=b):
 (L.flatMap f).Nodup:=by
 induction L with
 |nil=>simp
 |cons a L ih=>
   rw [List.nodup_cons] at hn
   simp only [List.flatMap_cons,List.nodup_append]
   refine ⟨hrow a,ih hn.2,?_⟩
   intro x hx y hy he
   subst y
   obtain ⟨b,hb,hy⟩:=List.mem_flatMap.mp hy
   rw [←hdis a b x hx hy] at hb
   exact hn.1 hb
theorem allSegments_nodup {N M:Nat}{H:Host N M}(S:SourceFaces H):
 ((allRows S).flatMap (word H)).Nodup:=
 flatmap_unique (word H) (allRows S) (allRows_nodup S) (word_nodup H)
   (fun _ _ x h1 h2=>(word_owner H _ x h1).symm.trans (word_owner H _ x h2))
theorem allSegments_mem {N M:Nat}{H:Host N M}(S:SourceFaces H)(d:Dart N M):
 d∈(allRows S).flatMap (word H):=
 List.mem_flatMap.mpr ⟨owner H d,allRows_mem S _,owner_mem H d⟩
noncomputable def targetFaces {N M:Nat}{H:Host N M}(S:SourceFaces H):List (List (Dart N M)):=
 (List.finRange N).map cent ++ (allD M).map (ear H) ++
 (List.finRange M).map strip ++ S.cycles.map (fun L=>L.flatMap (outer H))
theorem target_closed {N M:Nat}{H:Host N M}(S:SourceFaces H)(L:List (Dart N M))
 (h:L∈targetFaces S):∃u,OTrail H u u L:=by
 simp only [targetFaces,List.mem_append,List.mem_map] at h
 rcases h with ((⟨v,_,rfl⟩|⟨d,_,rfl⟩)|⟨e,_,rfl⟩)|⟨F,hF,rfl⟩
 · exact ⟨_,cent_closed H v⟩
 · exact ⟨_,ear_closed H d⟩
 · exact ⟨_,strip_closed H e⟩
 · obtain ⟨i,hi⟩:=(S.closed F hF).2
   exact ⟨_,lift_slot_trail hi⟩
theorem flatten_flatmap {A B:Type}(f:A→List B)(L:List (List A)):
 (L.map (fun x=>x.flatMap f)).flatten=L.flatten.flatMap f:=by
 induction L with
 |nil=>rfl
 |cons a l ih=>simp [ih,List.flatMap_append]
theorem target_flatten {N M:Nat}{H:Host N M}(S:SourceFaces H):
 (targetFaces S).flatten=(allRows S).flatMap (word H):=by
 have hh:List.flatMap (fun L=>L.flatMap (outer H)) S.cycles=S.cycles.flatten.flatMap (outer H):=by
   rw [List.flatMap_def,flatten_flatmap]
 simp only [targetFaces,allRows,List.flatten_append,List.flatMap_append,List.flatMap_map,←List.flatMap_def,word,hh]
theorem target_nodup {N M:Nat}{H:Host N M}(S:SourceFaces H):
 (targetFaces S).flatten.Nodup:=by rw [target_flatten];exact allSegments_nodup S
theorem target_complete {N M:Nat}{H:Host N M}(S:SourceFaces H)(d:Dart N M):
 d∈(targetFaces S).flatten:=by rw [target_flatten];exact allSegments_mem S d
theorem target_count {N M:Nat}{H:Host N M}(S:SourceFaces H):
 (targetFaces S).length=N+3*M+S.cycles.length:=by
 simp [targetFaces,allD,leftD,rightD]
 omega
theorem euler_count {N M:Nat}{H:Host N M}(S:SourceFaces H)
 (h:N+S.cycles.length=M+2):
 (7*N+2*M)+(targetFaces S).length=(7*N+6*M)+2:=by
 rw [target_count];omega
#print axioms target_closed
#print axioms target_nodup
#print axioms target_complete
#print axioms euler_count
def prevP (p:Fin 3):Fin 3:=⟨(p.val+2)%3,by omega⟩
theorem prev_next (p:Fin 3):prevP (nextP p)=p:=by decide +revert
theorem next_prev (p:Fin 3):nextP (prevP p)=p:=by decide +revert
def firstR {N M:Nat}(v:Fin N)(p:Fin 3):Dart N M:=
 if p=0 then (.chain v 1,false) else if p=1 then (.chain v 3,false) else (.heavy v,true)
def lastR {N M:Nat}(v:Fin N)(p:Fin 3):Dart N M:=
 if p=0 then (.chain v 2,false) else if p=1 then (.chain v 5,false) else (.chain v 0,false)
def firstStr {N M:Nat}(d:D M):Dart N M:=if d.2 then (.stripHeavy d.1,true) else (.strip1 d.1,false)
def lastStr {N M:Nat}(d:D M):Dart N M:=if d.2 then (.stripHeavy d.1,true) else (.strip3 d.1,false)
def pdart {N M:Nat}(d:D M):Dart N M:=(.port d.1 d.2,false)
noncomputable def extraPrev {N M:Nat}(H:Host N M)(i:Loc N):List (Dart N M):=
 match occ H i with |none=>[] |some d=>[opp (pdart d),firstStr d]
noncomputable def extraCurr {N M:Nat}(H:Host N M)(i:Loc N):List (Dart N M):=
 match occ H i with |none=>[] |some d=>[opp (lastStr (flip d)),pdart d]
noncomputable def cornerRot {N M:Nat}(H:Host N M)(i:Loc N):List (Dart N M):=
 [firstR i.1 i.2,opp (lastR i.1 (prevP i.2))]++extraPrev H (i.1,prevP i.2)++extraCurr H i
noncomputable def rotation {N M:Nat}(H:Host N M):V N M→List (Dart N M)
 | .mid e j => if j=0 then [(.strip2 e,false),(.strip1 e,true)] else [(.strip3 e,false),(.strip2 e,true)]
 | .loc v j =>
   if j=0 then [(.chain v 0,false),(.heavy v,false)]
   else if j=1 then cornerRot H (v,0)
   else if j=2 then [(.chain v 2,false),(.chain v 1,true)]
   else if j=3 then cornerRot H (v,1)
   else if j=4 then [(.chain v 4,false),(.chain v 3,true)]
   else if j=5 then [(.chain v 5,false),(.chain v 4,true)]
   else cornerRot H (v,2)
theorem rotation_corner {N M:Nat}(H:Host N M)(i:Loc N):
 rotation H (locA i)=cornerRot H i:=by
 rcases i with ⟨v,p⟩
 have hp:p=0∨p=1∨p=2:=by omega
 rcases hp with rfl|rfl|rfl <;> rfl
theorem rotation_cornerB {N M:Nat}(H:Host N M)(i:Loc N):
 rotation H (locB i)=cornerRot H (next i):=by rw [←next_vertex,rotation_corner]
theorem firstR_src {N M:Nat}(H:Host N M)(v:Fin N)(p:Fin 3):
 dsrc H (firstR v p)=locA (v,p):=by
 have hp:p=0∨p=1∨p=2:=by omega
 rcases hp with rfl|rfl|rfl <;> rfl
theorem lastR_dst {N M:Nat}(H:Host N M)(v:Fin N)(p:Fin 3):
 ddst H (lastR v p)=locB (v,p):=by
 have hp:p=0∨p=1∨p=2:=by omega
 rcases hp with rfl|rfl|rfl <;> rfl
theorem firstStr_src {N M:Nat}(H:Host N M)(d:D M):
 dsrc H (firstStr d)=locB (slotOf H d):=by cases d with |mk e r=>cases r <;> rfl
theorem lastStr_dst {N M:Nat}(H:Host N M)(d:D M):
 ddst H (lastStr d)=locA (slotOf H (flip d)):=by cases d with |mk e r=>cases r <;> rfl
theorem corner_first_mem {N M:Nat}(H:Host N M)(v:Fin N)(p:Fin 3):
 firstR (M:=M) v p∈rotation H (locA (v,p)):=by rw [rotation_corner];simp [cornerRot]
theorem corner_last_mem {N M:Nat}(H:Host N M)(v:Fin N)(p:Fin 3):
 opp (lastR (M:=M) v p)∈rotation H (locB (v,p)):=by
 rw [rotation_cornerB]
 simp [cornerRot,next,prev_next]
theorem corner_curr_mem {N M:Nat}(H:Host N M)(d:D M):
 pdart (N:=N) d∈rotation H (locA (slotOf H d)) ∧
 opp (lastStr (N:=N) (flip d))∈rotation H (locA (slotOf H d)):=by
 rw [rotation_corner]
 simp [cornerRot,extraCurr,occ_used]
theorem corner_prev_mem {N M:Nat}(H:Host N M)(d:D M):
 opp (pdart (N:=N) d)∈rotation H (locB (slotOf H d)) ∧
 firstStr (N:=N) d∈rotation H (locB (slotOf H d)):=by
 rw [rotation_cornerB]
 have hh:((slotOf H d).1,(slotOf H d).2)=slotOf H d:=rfl
 simp [cornerRot,extraPrev,next,prev_next,hh,occ_used]
theorem rotation_all {N M:Nat}(H:Host N M)(d:Dart N M):d∈rotation H (dsrc H d):=by
 rcases d with ⟨e,b⟩
 cases e <;> cases b
 · rename_i v j
   have hj:j=0∨j=1∨j=2∨j=3∨j=4∨j=5:=by omega
   rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
   · simp [rotation,dsrc,ends,ci]
   · exact corner_first_mem H v 0
   · simp [rotation,dsrc,ends,ci]
   · exact corner_first_mem H v 1
   · change (.chain v 4,false)∈rotation H (.loc v 4);simp [rotation]
   · change (.chain v 5,false)∈rotation H (.loc v 5);simp [rotation]
 · rename_i v j
   have hj:j=0∨j=1∨j=2∨j=3∨j=4∨j=5:=by omega
   rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
   · exact corner_last_mem H v 2
   · simp [rotation,dsrc,ends,cj]
   · exact corner_last_mem H v 0
   · change (.chain v 3,true)∈rotation H (.loc v 4);simp [rotation]
   · change (.chain v 4,true)∈rotation H (.loc v 5);simp [rotation]
   · exact corner_last_mem H v 1
 · simp [rotation,dsrc,ends]
 · exact corner_first_mem H _ 2
 · rename_i e r; exact (corner_curr_mem H (e,r)).1
 · rename_i e r; exact (corner_prev_mem H (e,r)).1
 · exact (corner_prev_mem H (_,false)).2
 · simp [rotation,dsrc,ends]
 · simp [rotation,dsrc,ends]
 · simp [rotation,dsrc,ends]
 · simp [rotation,dsrc,ends]
 · exact (corner_curr_mem H (_,true)).2
 · exact (corner_curr_mem H (_,false)).2
 · exact (corner_prev_mem H (_,true)).2
#print axioms rotation_all
theorem prev_ne (p:Fin 3):prevP p≠p:=by decide +revert
theorem opp_flip {M:Nat}(d:D M):flip (flip d)=d:=by cases d with |mk e b=>cases b <;> rfl
theorem corner_darts_distinct {N M:Nat}(H:Host N M)(i:Loc N)(d f:D M)
 (hd:occ H (i.1,prevP i.2)=some d)(hf:occ H i=some f):d.1≠f.1:=by
 have h1:=occ_label H _ _ hd
 have h2:=occ_label H _ _ hf
 have hv:=congrArg Prod.fst h1
 have hv2:=congrArg Prod.fst h2
 have hp:=congrArg Prod.snd h1
 have hp2:=congrArg Prod.snd h2
 rcases d with ⟨e,b⟩
 rcases f with ⟨g,c⟩
 intro he
 dsimp at he
 subst g
 cases b <;> cases c
 · exact prev_ne i.2 (hp.symm.trans hp2)
 · exact host_distinct H e (hv.trans hv2.symm)
 · exact host_distinct H e (hv2.trans hv.symm)
 · exact prev_ne i.2 (hp.symm.trans hp2)
theorem corner_nodup {N M:Nat}(H:Host N M)(i:Loc N):(cornerRot H i).Nodup:=by
 rcases i with ⟨v,p⟩
 have hp:p=0∨p=1∨p=2:=by omega
 cases hd:occ H (v,prevP p) with
 |none =>
   cases hf:occ H (v,p) with
   |none =>
     simp only [cornerRot,extraPrev,extraCurr,hd,hf,List.append_nil]
     rcases hp with rfl|rfl|rfl <;> simp [firstR,lastR,prevP,opp]
   |some f =>
     rcases f with ⟨e,b⟩
     simp only [cornerRot,extraPrev,extraCurr,hd,hf,List.append_nil]
     cases b <;> rcases hp with rfl|rfl|rfl <;> simp [firstR,lastR,prevP,opp,pdart,lastStr,flip]
 |some d =>
   cases hf:occ H (v,p) with
   |none =>
     rcases d with ⟨e,b⟩
     simp only [cornerRot,extraPrev,extraCurr,hd,hf,List.append_nil]
     cases b <;> rcases hp with rfl|rfl|rfl <;> simp [firstR,lastR,prevP,opp,pdart,firstStr]
   |some f =>
     have hdif:=corner_darts_distinct H (v,p) d f hd hf
     rcases d with ⟨e,b⟩
     rcases f with ⟨g,c⟩
     simp only [cornerRot,extraPrev,extraCurr,hd,hf]
     have hne:e≠g:=hdif
     cases b <;> cases c <;> rcases hp with rfl|rfl|rfl <;>
       simp [firstR,lastR,prevP,opp,pdart,firstStr,lastStr,flip,hne,Ne.symm hne]
#print axioms corner_nodup
theorem corner_only {N M:Nat}(H:Host N M)(i:Loc N)(d:Dart N M)(h:d∈cornerRot H i):
 dsrc H d=locA i:=by
 rcases i with ⟨v,p⟩
 simp only [cornerRot,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with ((rfl|rfl)|h)|h
 · exact firstR_src H v p
 · rw [opp_src,lastR_dst,←next_vertex,next]
   rw [next_prev]
 · cases ho:occ H (v,prevP p) with
   |none=>simp [extraPrev,ho] at h
   |some f=>
     have he:=occ_label H _ _ ho
     simp [extraPrev,ho] at h
     rcases h with rfl|rfl
     · rw [opp_src]
       change locB (slotOf H f)=locA (v,p)
       rw [he,←next_vertex,next]
       rw [next_prev]
     · rw [firstStr_src,he,←next_vertex,next]
       rw [next_prev]
 · cases ho:occ H (v,p) with
   |none=>simp [extraCurr,ho] at h
   |some f=>
     have he:=occ_label H _ _ ho
     simp [extraCurr,ho] at h
     rcases h with rfl|rfl
     · rw [opp_src,lastStr_dst,opp_flip,he]
     · change locA (slotOf H f)=locA (v,p)
       rw [he]
theorem rotation_only {N M:Nat}(H:Host N M)(u:V N M)(d:Dart N M)(h:d∈rotation H u):
 dsrc H d=u:=by
 cases u with
 |loc v j=>
   have hj:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6:=by omega
   rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · simp [rotation] at h; rcases h with rfl|rfl <;> rfl
   · exact corner_only H (v,0) d h
   · simp [rotation] at h; rcases h with rfl|rfl <;> rfl
   · exact corner_only H (v,1) d h
   · simp [rotation] at h; rcases h with rfl|rfl <;> rfl
   · simp [rotation] at h; rcases h with rfl|rfl <;> rfl
   · exact corner_only H (v,2) d h
 |mid e j=>
   have hj:j=0∨j=1:=by omega
   rcases hj with rfl|rfl <;> simp [rotation] at h <;> rcases h with rfl|rfl <;> rfl
theorem rotation_nodup {N M:Nat}(H:Host N M)(u:V N M):(rotation H u).Nodup:=by
 cases u with
 |loc v j=>
   have hj:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6:=by omega
   rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · simp [rotation]
   · exact corner_nodup H (v,0)
   · simp [rotation]
   · exact corner_nodup H (v,1)
   · simp [rotation]
   · simp [rotation]
   · exact corner_nodup H (v,2)
 |mid e j=>
   have hj:j=0∨j=1:=by omega
   rcases hj with rfl|rfl <;> simp [rotation]
theorem rotation_iff {N M:Nat}(H:Host N M)(u:V N M)(d:Dart N M):
 d∈rotation H u↔dsrc H d=u:=by
 constructor
 · exact rotation_only H u d
 · intro h;rw [←h];exact rotation_all H d
#print axioms rotation_iff
#print axioms rotation_nodup
def CNext {α:Type}(L:List α)(a b:α):Prop:=
 (∃ pre post,L=pre++a::b::post) ∨ (∃ mid,L=b::(mid++[a]))
theorem cnext_adj {α:Type}(a b:α)(pre post:List α):
 CNext (pre++a::b::post) a b:=Or.inl ⟨pre,post,rfl⟩
theorem cnext_wrap {α:Type}(a b:α)(mid:List α):
 CNext (b::(mid++[a])) a b:=Or.inr ⟨mid,rfl⟩
def Step {N M:Nat}(H:Host N M)(a b:Dart N M):Prop:=
 CNext (rotation H (ddst H a)) (opp a) b
theorem step_pair {N M:Nat}(H:Host N M)(a b:Dart N M)
 (he:rotation H (ddst H a)=[opp a,b]∨rotation H (ddst H a)=[b,opp a]):Step H a b:=by
 rcases he with he|he <;> rw [Step,he]
 · exact cnext_adj _ _ [] []
 · exact cnext_wrap _ _ []
inductive DPath {N M:Nat}(H:Host N M):Dart N M→Dart N M→List (Dart N M)→Prop where
 | single (d):DPath H d d [d]
 | cons {a b z L}:Step H a b→DPath H b z L→DPath H a z (a::L)
theorem dpath_cat {N M:Nat}{H:Host N M}{a b c d:Dart N M}{L R:List (Dart N M)}
 (h:DPath H a b L)(h':DPath H c d R)(s:Step H b c):DPath H a d (L++R):=by
 induction h with
 | single e=>exact .cons s h'
 | cons h p ih=>exact .cons h (ih s)
theorem rim_path {N M:Nat}(H:Host N M)(v:Fin N)(p:Fin 3):
 DPath H (firstR v p) (lastR v p) (rim v p):=by
 have hp:p=0∨p=1∨p=2:=by omega
 rcases hp with rfl|rfl|rfl
 · apply DPath.cons _ (.single (.chain v 2,false))
   apply step_pair
   right
   rfl
 · apply DPath.cons _ (DPath.cons _ (.single (.chain v 5,false)))
   all_goals apply step_pair;right;rfl
 · apply DPath.cons _ (.single (.chain v 0,false))
   apply step_pair
   right
   rfl
theorem rim_rev_path {N M:Nat}(H:Host N M)(v:Fin N)(p:Fin 3):
 DPath H (opp (lastR v p)) (opp (firstR v p)) (revWord (rim v p)):=by
 have hp:p=0∨p=1∨p=2:=by omega
 rcases hp with rfl|rfl|rfl
 · apply DPath.cons _ (.single (.chain v 1,true))
   apply step_pair
   left
   rfl
 · apply DPath.cons _ (DPath.cons _ (.single (.chain v 3,true)))
   all_goals apply step_pair;left;rfl
 · apply DPath.cons _ (.single (.heavy v,false))
   apply step_pair
   left
   rfl
theorem strand_path {N M:Nat}(H:Host N M)(d:D M):
 DPath H (firstStr d) (lastStr d) (strand d):=by
 cases d with |mk e r=>
  cases r
  · apply DPath.cons _ (DPath.cons _ (.single (.strip3 e,false)))
    all_goals apply step_pair;right;rfl
  · exact .single _
theorem strand_rev_path {N M:Nat}(H:Host N M)(d:D M):
 DPath H (opp (lastStr d)) (opp (firstStr d)) (revWord (strand d)):=by
 cases d with |mk e r=>
  cases r
  · apply DPath.cons _ (DPath.cons _ (.single (.strip1 e,true)))
    all_goals apply step_pair;left;rfl
  · exact .single _
theorem central_step {N M:Nat}(H:Host N M)(v:Fin N)(p:Fin 3):
 Step H (opp (firstR v p)) (opp (lastR v (prevP p))):=by
 unfold Step
 rw [opp_opp,opp_dst,firstR_src,rotation_corner]
 unfold cornerRot
 exact cnext_adj _ _ [] _
theorem ear_in_step {N M:Nat}(H:Host N M)(d:D M):
 Step H (opp (pdart d)) (firstR (slotOf H d).1 (slotOf H d).2):=by
 unfold Step
 rw [opp_opp,opp_dst]
 change CNext (rotation H (locA (slotOf H d))) (pdart d) (firstR (slotOf H d).1 (slotOf H d).2)
 rw [rotation_corner]
 have he:extraCurr H (slotOf H d)=[opp (lastStr (flip d)),pdart d]:=by simp [extraCurr,occ_used]
 rw [cornerRot,he]
 simp only [List.cons_append,List.nil_append,List.append_assoc]
 refine Or.inr ⟨opp (lastR (slotOf H d).1 (prevP (slotOf H d).2)) :: (extraPrev H ((slotOf H d).1,prevP (slotOf H d).2)++[opp (lastStr (flip d))]),?_⟩
 simp [List.append_assoc]
theorem ear_out_step {N M:Nat}(H:Host N M)(d:D M):
 Step H (lastR (slotOf H d).1 (slotOf H d).2) (opp (pdart d)):=by
 unfold Step
 change CNext (rotation H (ddst H (lastR (slotOf H d).1 (slotOf H d).2))) _ _
 rw [lastR_dst]
 have hs:((slotOf H d).1,(slotOf H d).2)=slotOf H d:=rfl
 rw [hs,rotation_cornerB]
 have he:extraPrev H ((next (slotOf H d)).1,prevP (next (slotOf H d)).2)=[opp (pdart d),firstStr d]:=by
   simp [next,prev_next,extraPrev,hs,occ_used]
 rw [cornerRot,he]
 simp only [next,prev_next,List.cons_append,List.nil_append]
 exact cnext_adj _ _ [_] _
theorem strip_to_strand {N M:Nat}(H:Host N M)(d:D M):
 Step H (pdart d) (firstStr d):=by
 unfold Step
 change CNext (rotation H (locB (slotOf H d))) _ _
 rw [rotation_cornerB]
 have hs:((slotOf H d).1,(slotOf H d).2)=slotOf H d:=rfl
 have he:extraPrev H ((next (slotOf H d)).1,prevP (next (slotOf H d)).2)=[opp (pdart d),firstStr d]:=by
   simp [next,prev_next,extraPrev,hs,occ_used]
 rw [cornerRot,he]
 simp only [List.cons_append,List.nil_append]
 exact cnext_adj _ _ [_,_] _
theorem strand_to_strip {N M:Nat}(H:Host N M)(d:D M):
 Step H (lastStr d) (pdart (flip d)):=by
 unfold Step
 rw [lastStr_dst,rotation_corner,cornerRot]
 have he:extraCurr H (slotOf H (flip d))=[opp (lastStr d),pdart (flip d)]:=by simp [extraCurr,occ_used,opp_flip]
 rw [he]
 exact cnext_adj _ _ _ []
#print axioms rim_path
#print axioms rim_rev_path
#print axioms strand_path
#print axioms central_step
#print axioms ear_in_step
#print axioms ear_out_step
#print axioms strip_to_strand
#print axioms strand_to_strip

theorem cent_cyclic {N M:Nat}(H:Host N M)(v:Fin N):
 DPath H (opp (lastR v 2)) (opp (firstR v 0)) (cent v) ∧
 Step H (opp (firstR v 0)) (opp (lastR v 2)):=by
 constructor
 · change DPath H _ _ (revWord (rim v 2)++revWord (rim v 1)++revWord (rim v 0))
   exact dpath_cat (dpath_cat (rim_rev_path H v 2) (rim_rev_path H v 1) (central_step H v 2)) (rim_rev_path H v 0) (central_step H v 1)
 · exact central_step H v 0
theorem ear_cyclic {N M:Nat}(H:Host N M)(d:D M):
 DPath H (firstR (slotOf H d).1 (slotOf H d).2) (opp (pdart d)) (ear H d)∧
 Step H (opp (pdart d)) (firstR (slotOf H d).1 (slotOf H d).2):=
 ⟨dpath_cat (rim_path H _ _) (.single _) (ear_out_step H d),ear_in_step H d⟩
theorem strip_cyclic {N M:Nat}(H:Host N M)(e:Fin M):
 DPath H (pdart (e,false)) (lastStr (e,true)) (strip e)∧
 Step H (lastStr (e,true)) (pdart (e,false)):=by
 constructor
 · exact dpath_cat (dpath_cat (dpath_cat (.single _) (strand_path H (e,false)) (strip_to_strand H (e,false))) (.single _) (strand_to_strip H (e,false))) (strand_path H (e,true)) (strip_to_strand H (e,true))
 · exact strand_to_strip H (e,true)
noncomputable def firstO {N M:Nat}(H:Host N M)(i:Loc N):Dart N M:=
 match occ H i with |none=>firstR i.1 i.2 |some d=>opp (lastStr d)
noncomputable def lastO {N M:Nat}(H:Host N M)(i:Loc N):Dart N M:=
 match occ H i with |none=>lastR i.1 i.2 |some d=>opp (firstStr d)
theorem outer_path {N M:Nat}(H:Host N M)(i:Loc N):
 DPath H (firstO H i) (lastO H i) (outer H i):=by
 cases he:occ H i with
 |none=>simpa [firstO,lastO,outer,he] using rim_path H i.1 i.2
 |some d=>simpa [firstO,lastO,outer,he] using strand_rev_path H d
theorem outer_dst {N M:Nat}(H:Host N M)(i:Loc N):ddst H (lastO H i)=locB i:=by
 cases he:occ H i with
 |none=>simpa [lastO,he] using lastR_dst H i.1 i.2
 |some d=>simp [lastO,he,opp_dst,firstStr_src,occ_label H i d he]
theorem next_first {N M:Nat}(H:Host N M)(i:Loc N):
 firstO H (outNext H i)=
 match occ H (next i) with |none=>firstR (next i).1 (next i).2 |some d=>opp (lastStr (flip d)):=by
 unfold outNext
 cases he:occ H (next i) with
 |none=>simp [mate,he,firstO]
 |some d=>simp [mate,he,firstO,occ_used]
theorem outer_step {N M:Nat}(H:Host N M)(i:Loc N):
 Step H (lastO H i) (firstO H (outNext H i)):=by
 unfold Step
 rw [outer_dst,rotation_cornerB,next_first]
 have hs:((next i).1,prevP (next i).2)=i:=by simp [next,prev_next]
 rw [cornerRot,hs]
 cases he:occ H i with
 |none=>
   cases hf:occ H (next i) with
   |none=>
     simp only [he,hf,lastO,extraPrev,extraCurr,List.append_nil]
     have hh:(next i).1=i.1:=rfl
     have hp:prevP (next i).2=i.2:=prev_next _
     rw [hh,hp]
     exact cnext_wrap _ _ []
   |some f=>
     simp only [he,hf,lastO,extraPrev,extraCurr,List.append_nil]
     have hh:(next i).1=i.1:=rfl
     have hp:prevP (next i).2=i.2:=prev_next _
     rw [hh,hp]
     exact cnext_adj _ _ [_] _
 |some d=>
   cases hf:occ H (next i) with
   |none=>
     simp only [he,hf,lastO,extraPrev,extraCurr,List.append_nil,opp_opp]
     exact cnext_wrap _ _ [_,_]
   |some f=>
     simp only [he,hf,lastO,extraPrev,extraCurr,opp_opp]
     exact cnext_adj _ _ [_,_,_] _
#print axioms cent_cyclic
#print axioms ear_cyclic
#print axioms strip_cyclic
#print axioms outer_path
#print axioms outer_step

theorem lift_slot_rotation {N M:Nat}{H:Host N M}{i j:Loc N}{L:List (Loc N)}
 (p:SlotTrail H i j L)(hn:L≠[]):
 ∃z,DPath H (firstO H i) z (L.flatMap (outer H))∧Step H z (firstO H j):=by
 induction p with
 |nil=>contradiction
 |@cons i j L p ih=>
   cases he:L with
   |nil=>
     subst L
     cases p
     exact ⟨lastO H i,by simpa using outer_path H i,outer_step H i⟩
   |cons a l=>
     obtain ⟨z,hz,hs⟩:=ih (by rw [he];simp)
     rw [he] at hz
     exact ⟨z,dpath_cat (outer_path H i) hz (outer_step H i),hs⟩
theorem target_cyclic {N M:Nat}{H:Host N M}(S:SourceFaces H)(L:List (Dart N M))
 (h:L∈targetFaces S):∃a z,DPath H a z L∧Step H z a:=by
 simp only [targetFaces,List.mem_append,List.mem_map] at h
 rcases h with ((⟨v,_,rfl⟩|⟨d,_,rfl⟩)|⟨e,_,rfl⟩)|⟨F,hF,rfl⟩
 · exact ⟨_,_,cent_cyclic H v⟩
 · exact ⟨_,_,ear_cyclic H d⟩
 · exact ⟨_,_,strip_cyclic H e⟩
 · obtain ⟨hn,i,hi⟩:=S.closed F hF
   obtain ⟨z,hp,hs⟩:=lift_slot_rotation hi hn
   exact ⟨_,z,hp,hs⟩
theorem target_rotation_certificate {N M:Nat}{H:Host N M}(S:SourceFaces H)
 (h:N+S.cycles.length=M+2):
 (∀u d,d∈rotation H u↔dsrc H d=u)∧
 (∀u,(rotation H u).Nodup)∧
 (∀L∈targetFaces S,∃a z,DPath H a z L∧Step H z a)∧
 (targetFaces S).flatten.Nodup∧
 (∀d,d∈(targetFaces S).flatten)∧
 (7*N+2*M)+(targetFaces S).length=(7*N+6*M)+2:=
 ⟨rotation_iff H,rotation_nodup H,target_cyclic S,target_nodup S,target_complete S,euler_count S h⟩
#print axioms target_rotation_certificate

def vLocs (N M:Nat):List (V N M):=(List.finRange N).flatMap (fun v=>(List.finRange 7).map (V.loc v))
def vMids (N M:Nat):List (V N M):=(List.finRange M).flatMap (fun e=>(List.finRange 2).map (V.mid e))
def vertices (N M:Nat):List (V N M):=vLocs N M++vMids N M
def eLocs (N M:Nat):List (E N M):=(List.finRange N).flatMap (fun v=>((List.finRange 6).map (E.chain v))++[.heavy v])
def eStrips (N M:Nat):List (E N M):=(List.finRange M).flatMap (fun e=>[.port e false,.port e true,.strip1 e,.strip2 e,.strip3 e,.stripHeavy e])
def edges (N M:Nat):List (E N M):=eLocs N M++eStrips N M
theorem vertices_complete {N M:Nat}(u:V N M):u∈vertices N M:=by
 cases u <;> simp [vertices,vLocs,vMids,List.mem_flatMap,List.mem_map]
theorem edges_complete {N M:Nat}(e:E N M):e∈edges N M:=by
 cases e <;> simp [edges,eLocs,eStrips,List.mem_flatMap,List.mem_map]
 case port e r=>cases r <;> simp
theorem vertices_nodup (N M:Nat):(vertices N M).Nodup:=by
 unfold vertices
 rw [List.nodup_append]
 refine ⟨flatmap_unique _ _ (List.nodup_finRange _) ?_ ?_,flatmap_unique _ _ (List.nodup_finRange _) ?_ ?_,?_⟩
 · intro a; exact nodup_map_inj _ _ (List.nodup_finRange _) (fun _ _ h=>(V.loc.inj h).2)
 · intro a b x hx hy
   obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
   obtain ⟨j,_,hh⟩:=List.mem_map.mp hy
   exact (V.loc.inj hh).1.symm
 · intro a; exact nodup_map_inj _ _ (List.nodup_finRange _) (fun _ _ h=>(V.mid.inj h).2)
 · intro a b x hx hy
   obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
   obtain ⟨j,_,hh⟩:=List.mem_map.mp hy
   exact (V.mid.inj hh).1.symm
 · intro x hx y hy he
   obtain ⟨v,_,hx⟩:=List.mem_flatMap.mp hx
   obtain ⟨e,_,hy⟩:=List.mem_flatMap.mp hy
   obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
   obtain ⟨j,_,rfl⟩:=List.mem_map.mp hy
   cases he
theorem edges_nodup (N M:Nat):(edges N M).Nodup:=by
 unfold edges
 rw [List.nodup_append]
 refine ⟨flatmap_unique _ _ (List.nodup_finRange _) ?_ ?_,flatmap_unique _ _ (List.nodup_finRange _) ?_ ?_,?_⟩
 · intro v
   rw [List.nodup_append]
   refine ⟨nodup_map_inj _ _ (List.nodup_finRange _) (fun _ _ h=>(E.chain.inj h).2),by simp,?_⟩
   intro x hx y hy he
   obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
   simp at hy
   grind
 · intro a b x hx hy
   simp only [List.mem_append,List.mem_map,List.mem_singleton] at hx hy
   rcases hx with ⟨i,_,rfl⟩|rfl <;> rcases hy with ⟨j,_,h⟩|h <;> grind
 · intro e
   simp
 · intro a b x hx hy
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
   grind
 · intro x hx y hy he
   obtain ⟨v,_,hx⟩:=List.mem_flatMap.mp hx
   obtain ⟨e,_,hy⟩:=List.mem_flatMap.mp hy
   simp only [List.mem_append,List.mem_map,List.mem_singleton] at hx
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
   rcases hx with ⟨i,_,rfl⟩|rfl <;> grind
theorem length_const_flat {α β:Type}(f:α→List β)(L:List α)(n:Nat)
 (h:∀a,(f a).length=n):(L.flatMap f).length=L.length*n:=by
 induction L with
 |nil=>simp
 |cons a l ih=>simp [List.flatMap_cons,h,ih,Nat.add_mul,Nat.add_comm]
theorem vertex_count (N M:Nat):(vertices N M).length=7*N+2*M:=by
 unfold vertices vLocs vMids
 rw [List.length_append,length_const_flat _ _ 7 (by simp),length_const_flat _ _ 2 (by simp)]
 simp [Nat.mul_comm]
theorem edge_count (N M:Nat):(edges N M).length=7*N+6*M:=by
 unfold edges eLocs eStrips
 rw [List.length_append,length_const_flat _ _ 7 (by simp),length_const_flat _ _ 6 (by simp)]
 simp [Nat.mul_comm]
#print axioms vertices_complete
#print axioms edges_complete
#print axioms vertices_nodup
#print axioms edges_nodup
#print axioms vertex_count
#print axioms edge_count

def Reach {N M:Nat}(H:Host N M)(u v:V N M):Prop:=∃L,OTrail H u v L
theorem reach_refl {N M:Nat}(H:Host N M)(u:V N M):Reach H u u:=⟨[],.nil _⟩
theorem reach_trans {N M:Nat}{H:Host N M}{u v w:V N M}(hu:Reach H u v)(hv:Reach H v w):Reach H u w:=by
 obtain ⟨L,hL⟩:=hu
 obtain ⟨R,hR⟩:=hv
 exact ⟨L++R,.cat hL hR⟩
theorem reach_symm {N M:Nat}{H:Host N M}{u v:V N M}(h:Reach H u v):Reach H v u:=by
 obtain ⟨L,hL⟩:=h
 exact ⟨revWord L,trail_rev hL⟩
theorem reach_dart {N M:Nat}(H:Host N M)(d:Dart N M):Reach H (dsrc H d) (ddst H d):=⟨_,.dart d⟩
theorem local_reach {N M:Nat}(H:Host N M)(v:Fin N)(j:Fin 7):
 Reach H (.loc v 0) (.loc v j):=by
 have h0:Reach H (.loc v 0) (.loc v 0):=reach_refl H _
 have h1:Reach H (.loc v 0) (.loc v 1):=reach_dart H (.chain v 0,false)
 have h2:Reach H (.loc v 0) (.loc v 2):=reach_trans h1 (reach_dart H (.chain v 1,false))
 have h3:Reach H (.loc v 0) (.loc v 3):=reach_trans h2 (reach_dart H (.chain v 2,false))
 have h4:Reach H (.loc v 0) (.loc v 4):=reach_trans h3 (reach_dart H (.chain v 3,false))
 have h5:Reach H (.loc v 0) (.loc v 5):=reach_trans h4 (reach_dart H (.chain v 4,false))
 have h6:Reach H (.loc v 0) (.loc v 6):=reach_dart H (.heavy v,false)
 have hj:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6:=by omega
 rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
theorem host_edge_reach {N M:Nat}(H:Host N M)(e:Fin M):
 Reach H (.loc (H.left e) 0) (.loc (H.right e) 0):=by
 have hl:Reach H (.loc (H.left e) 0) (locB (slotOf H (e,false))):=local_reach H _ _
 have hr:Reach H (.loc (H.right e) 0) (locA (slotOf H (e,true))):=local_reach H _ _
 exact reach_trans (reach_trans hl ⟨strand (e,false),strand_trail H (e,false)⟩) (reach_symm hr)
inductive HostReach {N M:Nat}(H:Host N M):Fin N→Fin N→Prop where
 | refl (v):HostReach H v v
 | edge (e:Fin M):HostReach H (H.left e) (H.right e)
 | symm {u v}:HostReach H u v→HostReach H v u
 | trans {u v w}:HostReach H u v→HostReach H v w→HostReach H u w
theorem lift_host_reach {N M:Nat}{H:Host N M}{u v:Fin N}(h:HostReach H u v):
 Reach H (.loc u 0) (.loc v 0):=by
 induction h with
 |refl=>exact reach_refl H _
 |edge e=>exact host_edge_reach H e
 |symm _ ih=>exact reach_symm ih
 |trans _ _ ih1 ih2=>exact reach_trans ih1 ih2
def anchor {N M:Nat}(H:Host N M):V N M→Fin N
 |.loc v _=>v
 |.mid e _=>H.left e
theorem anchor_reach {N M:Nat}(H:Host N M)(u:V N M):
 Reach H (.loc (anchor H u) 0) u:=by
 cases u with
 |loc v j=>exact local_reach H v j
 |mid e j=>
   have hl:Reach H (.loc (H.left e) 0) (locB (slotOf H (e,false))):=local_reach H _ _
   have h0:Reach H (.loc (H.left e) 0) (.mid e 0):=reach_trans hl (reach_dart H (.strip1 e,false))
   have h1:Reach H (.loc (H.left e) 0) (.mid e 1):=reach_trans h0 (reach_dart H (.strip2 e,false))
   have hj:j=0∨j=1:=by omega
   rcases hj with rfl|rfl <;> assumption
theorem target_connected {N M:Nat}(H:Host N M)(h:∀u v,HostReach H u v):
 ∀u v,Reach H u v:=fun u v=>reach_trans (reach_trans (reach_symm (anchor_reach H u)) (lift_host_reach (h _ _))) (anchor_reach H v)
theorem actual_euler {N M:Nat}{H:Host N M}(S:SourceFaces H)(h:N+S.cycles.length=M+2):
 (vertices N M).length+(targetFaces S).length=(edges N M).length+2:=by
 rw [vertex_count,edge_count]
 exact euler_count S h
#print axioms target_connected
#print axioms actual_euler

theorem actual_planar_rotation {N M:Nat}{H:Host N M}(S:SourceFaces H)
 (hc:∀u v,HostReach H u v)(he:N+S.cycles.length=M+2):
 (∀u,u∈vertices N M)∧(vertices N M).Nodup∧
 (∀e,e∈edges N M)∧(edges N M).Nodup∧
 (∀u v,Reach H u v)∧
 (∀u d,d∈rotation H u↔dsrc H d=u)∧
 (∀u,(rotation H u).Nodup)∧
 (∀L∈targetFaces S,∃a z,DPath H a z L∧Step H z a)∧
 (targetFaces S).flatten.Nodup∧
 (∀d,d∈(targetFaces S).flatten)∧
 (vertices N M).length+(targetFaces S).length=(edges N M).length+2:=
 ⟨vertices_complete,vertices_nodup N M,edges_complete,edges_nodup N M,target_connected H hc,
 rotation_iff H,rotation_nodup H,target_cyclic S,target_nodup S,target_complete S,actual_euler S he⟩
#print axioms actual_planar_rotation
end GilbertSixFaces
