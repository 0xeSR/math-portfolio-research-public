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
end GilbertSixFaces
