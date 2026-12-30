import scripts.DefectActualSameMateCut
/-! Average the true single-edge cut comparison between the original
graph and its physical root minor over an unconditioned uniform edge.
Both ends may be correlated. Only the old remote-to-root sup leg is
needed; the second leg is paid by one Ward factor. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualSameMateCut Vu.DefectActualRegularSwitchLaw Vu.DefectUniformGraphEndpoint
  Vu.DefectOrientedCovariance Vu.DefectActualSameEdgePuncture Vu.DefectActualSpectralLog Vu.DefectActualRemoteRemainderMoment
namespace Vu.DefectActualSameMateMean
variable {N d:ℕ}
def site {G:Graph N d} (e:OrientedEdge G) (i:I 1):Fin N:=endpoint i.2 e.1 e.2.val
def keep {G:Graph N d} (T:Set (Fin N)) (e:OrientedEdge G):Prop:=∀i,site e i∉T
def keptF {G:Graph N d} (T:Set (Fin N)) (e:OrientedEdge G) (he:keep T e) (i:I 1):(Tᶜ:Set (Fin N)):=⟨site e i,he i⟩
def score (G:Graph N d) (T:Set (Fin N)) (z:ℂ) (E:OrientedEdge G→Prop) (i j:I 1) (e:OrientedEdge G):ℝ:=
  if he:keep T e then if E e then
    ‖green (G.val.adjMatrix ℂ-edges (site e)) z (site e i) (site e j)-
     green (principal G T-edges (keptF T e he)) z (keptF T e he i) (keptF T e he j)‖^2 else 0 else 0
theorem actual (G:Graph N d) (hd:0<d) (T:Set (Fin N)) (z m h:ℂ) (hz:0<z.im) (ε B C δ:ℝ)
    (hh:‖h‖≤1) (ht:h*(1+m*h)=m) (hε:0≤ε) (hs:ε≤1/16) (hB:0≤B)
    (hb:∀u v:T,‖((green (G.val.adjMatrix ℂ) z).submatrix (Subtype.val : T→Fin N) (Subtype.val : T→Fin N))⁻¹ u v‖≤B)
    (hc:∀u:T,(green (G.val.adjMatrix ℂ) z u.val u.val).im≤C)
    (E:OrientedEdge G→Prop) (i j:I 1)
    (hcap:∀e,E e→∀k:I 1,∀u:T,‖green (G.val.adjMatrix ℂ) z (site e k) u.val‖≤δ)
    (ho:∀e,E e→∀a b,‖green (G.val.adjMatrix ℂ) z (site e a) (site e b)-K₀ m h a b‖≤ε)
    (hp:∀e,E e→∀a b,‖maskedDeletedGreen (G.val.adjMatrix ℂ) T z (site e a) (site e b)-K₀ m h a b‖≤ε):
    (𝔼 e:OrientedEdge G,score G T z E i j e)≤
      331776*((Fintype.card (T×T):ℝ)^2*B^2*δ^2*(C/z.im)/(N:ℝ)):=by
  let D:=fun (e:OrientedEdge G) (a b:I 1)=>if E e then
    ‖green (G.val.adjMatrix ℂ) z (site e a) (site e b)-maskedDeletedGreen (G.val.adjMatrix ℂ) T z (site e a) (site e b)‖^2 else 0
  let A:=(Fintype.card (T×T):ℝ)^2*B^2*δ^2*(C/z.im)/(N:ℝ)
  have hD (a b:I 1):(𝔼 e:OrientedEdge G,D e a b)≤A:=actual_single_puncture G hd T z hz B C δ hB hb hc E a.2 b.2 (fun e he u=>hcap e he a u)
  have hn (e:OrientedEdge G):0≤82944*∑a:I 1,∑b:I 1,D e a b:=by
    apply mul_nonneg (by norm_num);apply Finset.sum_nonneg;intro a _;apply Finset.sum_nonneg;intro b _;unfold D;split <;> positivity
  have hrow(e:OrientedEdge G):score G T z E i j e≤82944*∑a,∑b,D e a b:=by
    by_cases hk:keep T e
    · by_cases he:E e
      · have heq(a b:I 1):maskedDeletedGreen (G.val.adjMatrix ℂ) T z (site e a) (site e b)=
          green (principal G T) z (keptF T e hk a) (keptF T e hk b):=by
            simp only [maskedDeletedGreen,dif_pos (hk a),dif_pos (hk b),principal,keptF]
        have hp':=hp e he
        simp only [heq] at hp'
        simpa only [score,dif_pos hk,if_pos he,D,heq] using cut _ (shifted_adjacency_hermitian G)
          (principal G T) ((shifted_adjacency_hermitian G).submatrix _) z hz (site e) (keptF T e hk)
          m h ε hh ht hε hs (ho e he) hp' i j
      · simpa only [score,dif_pos hk,if_neg he] using hn e
    · simpa only [score,dif_neg hk] using hn e
  have hw:=Finset.expect_le_expect (s:=Finset.univ) (fun e _=>hrow e)
  rw [←Finset.mul_expect] at hw
  simp only [Finset.expect_sum_comm] at hw
  refine hw.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun b _=>hD a b))) (by norm_num : (0:ℝ)≤82944)).trans_eq ?_)
  change 82944*(∑ _:I 1,∑ _:I 1,A)=331776*A
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];norm_num [I,Fintype.card_prod];ring
#print axioms actual
end Vu.DefectActualSameMateMean
