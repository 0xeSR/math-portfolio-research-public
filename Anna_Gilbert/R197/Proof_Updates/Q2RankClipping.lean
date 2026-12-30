import Q2PriorityRecurrence
import Q2UnclippedBridge
namespace GilbertQ2RankClipping
open GilbertQ2JointReplay GilbertQ2Sentinel GilbertQ2PriorityOrigins GilbertQ2PriorityRecurrence
set_option autoImplicit false
set_option maxHeartbeats 4000000

/- Values at or above K represent no finite upper origin. In a
   normalized clipped rank their freshness flag is true; genuine
   finite upper values and all signed demand labels are unchanged. -/
def clipRank (K:Int) (a:Ranked) : Ranked := if a.v<K then a else fresh K

def clipR (K:Int) (r:R) : R := {r with da:=clipRank K r.da,db:=clipRank K r.db,dc:=clipRank K r.dc}

def nonpos (r:R) : Prop := r.ra.v≤0∧r.rb.v≤0∧r.rc.v≤0

def unclipRankStep (K:Int) (p:R) : Op→R
  | .keepA w => ⟨p.da,plusRank w p.db,plusRank w p.dc,p.ra,prefer (fresh 0) (prefer (plusRank w p.rb) (marking (-w) p.db)),prefer (fresh 0) (prefer (plusRank w p.rc) (marking (-w) p.dc))⟩
  | .keepB w => ⟨plusRank w p.da,p.db,plusRank w p.dc,prefer (fresh 0) (prefer (plusRank w p.ra) (marking (-w) p.da)),p.rb,prefer (fresh 0) (prefer (plusRank w p.rc) (marking (-w) p.dc))⟩
  | .keepC w => ⟨plusRank w p.da,plusRank w p.db,p.dc,prefer (fresh 0) (prefer (plusRank w p.ra) (marking (-w) p.da)),prefer (fresh 0) (prefer (plusRank w p.rb) (marking (-w) p.db)),p.rc⟩
  | o=>rankStep K p o

theorem clip_prefer (K:Int) (a b:Ranked) : clipRank K (prefer a b)=prefer (clipRank K a) (clipRank K b) := by
  cases a with
  | mk av af =>
    cases b with
    | mk bv bf =>
      by_cases ha:av<K <;> by_cases hb:bv<K <;> by_cases hc:av<bv <;> by_cases hd:bv<av <;>
        simp [clipRank,prefer,fresh,ha,hb,hc,hd] <;> try omega <;>
        (try have he:av=bv:=by omega) <;> (try have he':¬K<av:=by omega) <;> (try have he'':¬K<bv:=by omega) <;>
        simp_all

theorem clip_fresh (K w:Int) (h:w≤K) : clipRank K (fresh w)=fresh w := by
  by_cases hw:w<K
  · simp [clipRank,fresh,hw]
  · have he:w=K:=by omega
    simp [he,clipRank,fresh]

theorem clip_plus (K w:Int) (a:Ranked) (hw:0≤w) :
    clipRank K (plusRank w a)=prefer (fresh K) (plusRank w (clipRank K a)) := by
  cases a with
  | mk v f =>
    by_cases hv:v<K
    · by_cases h1:w+v<K
      · have h2:¬K<w+v:=by omega
        simp [clipRank,plusRank,prefer,fresh,hv,h1,h2]
      · simp [clipRank,plusRank,prefer,fresh,hv,h1]
    · have hn:¬w+v<K:=by omega
      have h0:¬w+K<K:=by omega
      simp [clipRank,plusRank,prefer,fresh,hv,hn,h0]

theorem clip_idempotent (K:Int) (a:Ranked) : clipRank K (clipRank K a)=clipRank K a := by
  by_cases h:a.v<K
  · simp [clipRank,h]
  · simp [clipRank,h,fresh]

theorem cap_shift_clip (K w:Int) (a b:Ranked) (hw:0≤w) :
    clipRank K (prefer a (plusRank w b))=prefer (clipRank K a) (plusRank w (clipRank K b)) := by
  cases a with
  | mk av af => cases b with
    | mk bv bf =>
      by_cases ha:av<K <;> by_cases hb:bv<K <;> by_cases hc:av<w+bv <;> by_cases hd:w+bv<av <;>
        simp [clipRank,plusRank,prefer,fresh,ha,hb,hc,hd] <;> try omega <;>
        (try have he:av=w+bv:=by omega) <;> (try have h1:av<w+K:=by omega) <;>
        (try have h2:¬w+K<K:=by omega) <;> (try have h3:¬w+bv<K:=by omega) <;>
        (try have h4:w+bv<K:=by omega) <;> (try have h5:¬K<w+bv:=by omega) <;>
        (try have h6:¬w+K<av:=by omega) <;> simp_all
      all_goals have hn:¬w+bv<K:=by omega
      all_goals have hm:¬w+K<K:=by omega
      all_goals simp [hn,hm]
      all_goals split <;> simp

theorem mark_clip_safe (K w:Int) (a d:Ranked) (hw:w<K) (ha:a.v≤0) :
    prefer a (marking (-w) d)=prefer a (marking (-w) (clipRank K d)) := by
  by_cases h:d.v<K
  · simp [clipRank,h]
  · have h1:a.v< -w+d.v:=by omega
    have h2:a.v< -w+K:=by omega
    simp [clipRank,h,marking,fresh,prefer,h1,h2]

theorem choose_zero_above (a b:Ranked) (hb:0<b.v) :
    prefer (fresh 0) (prefer a b)=prefer (fresh 0) a := by
  by_cases ha:a.v≤0
  · have hab:a.v<b.v:=by omega
    simp [prefer,hab]
  · by_cases hab:a.v<b.v
    · simp [prefer,hab]
    · by_cases hba:b.v<a.v
      · have hp:0<a.v:=by omega
        simp [prefer,hab,hba,fresh,hb,hp]
      · have hp:0<a.v:=by omega
        simp [prefer,hab,hba,fresh,hp]

theorem mark_clip_zero (K w:Int) (a d:Ranked) (hw:w<K) :
    prefer (fresh 0) (prefer a (marking (-w) d))=
      prefer (fresh 0) (prefer a (marking (-w) (clipRank K d))) := by
  by_cases h:d.v<K
  · simp [clipRank,h]
  · have h1:0<(marking (-w) d).v:=by simp [marking,fresh];omega
    have h2:0<(marking (-w) (clipRank K d)).v:=by simp [marking,fresh,clipRank,h];omega
    rw [choose_zero_above a _ h1,choose_zero_above a _ h2]

theorem cap_fresh_clip (K w:Int) (a:Ranked) (hw:w≤K) :
    clipRank K (prefer a (fresh w))=prefer (clipRank K a) (fresh w) := by
  rw [clip_prefer,clip_fresh K w hw]

theorem mark_zero_direct (K w:Int) (d:Ranked) (hw:w<K) :
    prefer (fresh 0) (marking (-w) d)=prefer (fresh 0) (marking (-w) (clipRank K d)) :=
  mark_clip_safe K w (fresh 0) d hw (by simp [fresh])

theorem rank_clipped_step (K:Int) (p:R) (o:Op) (hn:nonpos p) (hw:0≤amount o) (hK:amount o<K) :
    clipR K (unclipRankStep K p o)=rankStep K (clipR K p) o := by
  rcases hn with ⟨ha,hb,hc⟩
  cases o <;> simp only [clipR,unclipRankStep,rankStep,amount,R.mk.injEq,true_and,and_true] at *
  all_goals repeat' (first | apply And.intro | rfl | apply cap_fresh_clip <;> omega | apply cap_shift_clip <;> omega | apply clip_plus <;> omega | apply clip_fresh <;> omega | apply mark_clip_safe <;> omega | apply mark_clip_zero <;> omega | apply mark_zero_direct <;> omega)

theorem prefer_le_left (a b:Ranked) : (prefer a b).v≤a.v := (prefer_first a b).1

theorem unclipRank_nonpos (K:Int) (p:R) (o:Op) (hn:nonpos p) : nonpos (unclipRankStep K p o) := by
  rcases hn with ⟨ha,hb,hc⟩
  cases o <;> simp only [nonpos,unclipRankStep,rankStep] <;>
    repeat' (first | apply And.intro | assumption | exact Int.le_trans (prefer_le_left _ _) ha | exact Int.le_trans (prefer_le_left _ _) hb | exact Int.le_trans (prefer_le_left _ _) hc | exact prefer_le_left (fresh 0) _)

def unclipRankRun (K:Int) (p:R) : List Op→R
  | []=>p
  | o::t=>unclipRankRun K (unclipRankStep K p o) t

def rankLocalOK (K:Int) : List Op→Prop
  | []=>True
  | o::t=>0≤amount o∧amount o<K∧rankLocalOK K t

theorem rank_clipped_run (K:Int) (p:R) (ops:List Op) (hn:nonpos p) (hw:rankLocalOK K ops) :
    clipR K (unclipRankRun K p ops)=rankRun K (clipR K p) ops := by
  induction ops generalizing p with
  | nil=>rfl
  | cons o t ih=>
    have hh:0≤amount o∧amount o<K∧rankLocalOK K t:=hw
    simp only [unclipRankRun,rankRun]
    rw [ih _ (unclipRank_nonpos K p o hn) hh.2.2,rank_clipped_step K p o hn hh.1 hh.2.1]

#print axioms rank_clipped_run
#print axioms rank_clipped_step
end GilbertQ2RankClipping
