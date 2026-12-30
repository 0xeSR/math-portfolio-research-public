import AC2Law

namespace AC2
noncomputable section

structure Edge (V:Type*) where
  left : V
  right : V
  weight : ℝ
structure Neighbor (V:Type*) where
  vertex : V
  weight : ℝ
  copies : ℕ

def edgeEnergy {V:Type*}(x:V→ℝ)(e:Edge V):ℝ:=e.weight*(x e.left-x e.right)^2
def energy {V:Type*}(x:V→ℝ)(es:List (Edge V)):ℝ:=(es.map (edgeEnergy x)).sum
def sumN {V:Type*}(ns:List (Neighbor V))(f:Neighbor V→ℝ):ℝ:=(ns.map f).sum
def dmass {V:Type*}(ns:List (Neighbor V)):ℝ:=sumN ns Neighbor.weight
def firstM {V:Type*}(x:V→ℝ)(ns:List (Neighbor V)):ℝ:=sumN ns (fun a=>a.weight*x a.vertex)
def secondM {V:Type*}(x:V→ℝ)(ns:List (Neighbor V)):ℝ:=sumN ns (fun a=>a.weight*(x a.vertex)^2)
def suffixQuad {V:Type*}(x:V→ℝ)(i:V)(ns:List (Neighbor V)):ℝ:=
  sumN ns (fun a=>a.weight*(x i-x a.vertex)^2)
def cliqueNumer {V:Type*}(x:V→ℝ):List (Neighbor V)→ℝ
  | []=>0
  | a::ns=>a.weight*suffixQuad x a.vertex ns+cliqueNumer x ns

def validN {V:Type*}(ns:List (Neighbor V)):Prop:=∀a∈ns,0<a.weight∧0<a.copies

lemma energy_append {V:Type*}(x:V→ℝ)(a b:List (Edge V)):energy x (a++b)=energy x a+energy x b:=by simp [energy]
lemma energy_cons {V:Type*}(x:V→ℝ)(a:Edge V)(b:List (Edge V)):energy x (a::b)=edgeEnergy x a+energy x b:=rfl
lemma sumN_add {V:Type*}(ns:List (Neighbor V))(f g:Neighbor V→ℝ):
    sumN ns (fun a=>f a+g a)=sumN ns f+sumN ns g:=by
  induction ns with
  |nil=>simp [sumN]
  |cons a ns ih=>simp [sumN,ih] <;> ring
lemma sumN_mul {V:Type*}(ns:List (Neighbor V))(f:Neighbor V→ℝ)(c:ℝ):
    sumN ns (fun a=>c*f a)=c*sumN ns f:=by
  induction ns with
  |nil=>simp [sumN]
  |cons a ns ih=>simp [sumN] at ih ⊢;rw [ih];ring
lemma sumN_nonneg {V:Type*}(ns:List (Neighbor V))(f:Neighbor V→ℝ)(h:∀a∈ns,0≤f a):
    0≤sumN ns f:=by
  induction ns with
  |nil=>simp [sumN]
  |cons a ns ih=>exact add_nonneg (h a (by simp)) (ih (fun b hb=>h b (by simp [hb])))
lemma dmass_pos {V:Type*}(ns:List (Neighbor V))(h:validN ns)(ne:ns≠[]):0<dmass ns:=by
  cases ns with
  |nil=>contradiction
  |cons a ns=>exact add_pos_of_pos_of_nonneg (h a (by simp)).1 (sumN_nonneg _ _ fun b hb=>(h b (by simp [hb])).1.le)

lemma suffix_expand {V:Type*}(x:V→ℝ)(i:V)(ns:List (Neighbor V)):
    suffixQuad x i ns=dmass ns*(x i)^2-2*x i*firstM x ns+secondM x ns:=by
  induction ns with
  |nil=>simp [suffixQuad,dmass,firstM,secondM,sumN]
  |cons a ns ih=>
    change a.weight*(x i-x a.vertex)^2+suffixQuad x i ns=
      (a.weight+dmass ns)*x i^2-2*x i*(a.weight*x a.vertex+firstM x ns)+(a.weight*(x a.vertex)^2+secondM x ns)
    rw [ih];ring

lemma clique_identity {V:Type*}(x:V→ℝ)(ns:List (Neighbor V)):
    cliqueNumer x ns=dmass ns*secondM x ns-(firstM x ns)^2:=by
  induction ns with
  |nil=>simp [cliqueNumer,dmass,firstM,secondM,sumN]
  |cons a ns ih=>
    change a.weight*suffixQuad x a.vertex ns+cliqueNumer x ns=
      (a.weight+dmass ns)*(a.weight*(x a.vertex)^2+secondM x ns)-
      (a.weight*x a.vertex+firstM x ns)^2
    rw [suffix_expand,ih];ring

def pivotEnergy {V:Type*}(x:V→ℝ)(v:V)(ns:List (Neighbor V)):ℝ:=
  (dmass ns*x v-firstM x ns)^2/dmass ns

/-- Scalar quadratic form of exact Schur elimination on an actual star. -/
theorem star_pivot_identity {V:Type*}(x:V→ℝ)(v:V)(ns:List (Neighbor V))(hd:0<dmass ns):
    suffixQuad x v ns=pivotEnergy x v ns+cliqueNumer x ns/dmass ns:=by
  rw [suffix_expand,clique_identity]
  unfold pivotEnergy
  field_simp
  ring

def drawNeighbors {V:Type*}(ns:List (Neighbor V)):Law (Neighbor V):=
  ns.map fun a=>(a,a.weight/dmass ns)

lemma expect_drawNeighbors {V:Type*}(ns:List (Neighbor V))(f:Neighbor V→ℝ):
    expect (drawNeighbors ns) f=sumN ns (fun a=>a.weight*f a)/dmass ns:=by
  unfold expect drawNeighbors
  simp only [List.map_map,Function.comp_apply]
  have he:(fun a:Neighbor V=>a.weight/dmass ns*f a)=fun a=> (dmass ns)⁻¹*(a.weight*f a):=by funext a;rw [div_eq_mul_inv];ring
  change (ns.map (fun a=>a.weight/dmass ns*f a)).sum=_
  rw [he]
  change sumN ns _=_
  rw [sumN_mul,div_eq_mul_inv]
  ring

lemma drawNeighbors_good {V:Type*}(ns:List (Neighbor V))(h:validN ns)(ne:ns≠[]):
    good (drawNeighbors ns):=by
  constructor
  · intro z hz;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
    exact div_nonneg (h a ha).1.le (dmass_pos ns h ne).le
  · unfold mass
    rw [expect_drawNeighbors]
    have he:(fun a:Neighbor V=>a.weight*(1:ℝ))=Neighbor.weight:=by funext a;ring
    rw [he]
    exact div_self (ne_of_gt (dmass_pos ns h ne))

def sourceCopies {V:Type*}(a:Neighbor V):ℕ:=min a.copies 2

/-- One draw of SM2.3: the denominator d is original star mass; the
remaining mass determines sample weight; merging uses t=min(copies,2). -/
def sampleOne {V:Type*}(d:ℝ)(a:Neighbor V)(ns:List (Neighbor V)):Law (Edge V):=
  mapL (drawNeighbors ns) fun b=>⟨a.vertex,b.vertex,(a.weight/sourceCopies a)*dmass ns/d⟩

lemma sampleOne_good {V:Type*}(d:ℝ)(a:Neighbor V)(ns:List (Neighbor V))(h:validN ns)(ne:ns≠[]):
    good (sampleOne d a ns):=good_map _ (drawNeighbors_good ns h ne) _

lemma sampleOne_expect {V:Type*}(d:ℝ)(a:Neighbor V)(ns:List (Neighbor V))(x:V→ℝ)
    (h:validN ns)(ne:ns≠[]):
    expect (sampleOne d a ns) (edgeEnergy x)=(a.weight/sourceCopies a)*suffixQuad x a.vertex ns/d:=by
  unfold sampleOne
  rw [expect_map,expect_drawNeighbors]
  have hd:dmass ns≠0:=ne_of_gt (dmass_pos ns h ne)
  have he:(fun b:Neighbor V=>b.weight*edgeEnergy x ⟨a.vertex,b.vertex,(a.weight/sourceCopies a)*dmass ns/d⟩)=
      fun b=> ((a.weight/sourceCopies a)*dmass ns/d)*(b.weight*(x a.vertex-x b.vertex)^2):=by
    funext b;unfold edgeEnergy;ring
  change sumN ns (fun b=>b.weight*edgeEnergy x _)/dmass ns=_
  rw [he,sumN_mul]
  change ((a.weight/sourceCopies a)*dmass ns/d)*suffixQuad x a.vertex ns/dmass ns=_
  field_simp <;> ring

def draws {A:Type*}(D:Law A):ℕ→Law (List A)
  | 0=>pureL []
  | k+1=>bindL D fun a=>mapL (draws D k) (fun es=>a::es)

lemma draws_good {A:Type*}(D:Law A)(h:good D)(k:ℕ):good (draws D k):=by
  induction k with
  |zero=>exact good_pure _
  |succ k ih=>exact good_bind _ h _ (fun _ _=>good_map _ ih _)

lemma draws_energy {V:Type*}(D:Law (Edge V))(h:good D)(x:V→ℝ)(k:ℕ):
    expect (draws D k) (energy x)=(k:ℝ)*expect D (edgeEnergy x):=by
  induction k with
  |zero=>simp [draws,expect_pure,energy]
  |succ k ih=>
    simp only [draws,expect_bind,expect_map,Function.comp_def,energy_cons]
    have he (a:Edge V):expect (draws D k) (fun es=>edgeEnergy x a+energy x es)=
        edgeEnergy x a+expect (draws D k) (energy x):=by
      rw [expect_add,expect_const,(draws_good D h k).2,one_mul]
    simp_rw [he,ih,expect_add,expect_const,h.2,one_mul]
    push_cast;ring

/-- Actual split/merge-two sampler as a finite product of the source
neighbor draws. The last neighbor has no remaining target. -/
def sampler {V:Type*}(d:ℝ):List (Neighbor V)→Law (List (Edge V))
  | []=>pureL []
  | a::ns=>if ns=[] then pureL [] else
      bindL (draws (sampleOne d a ns) (sourceCopies a))
        (fun es=>mapL (sampler d ns) (fun rest=>es++rest))

lemma sampler_good {V:Type*}(d:ℝ)(ns:List (Neighbor V))(h:validN ns):good (sampler d ns):=by
  induction ns with
  |nil=>exact good_pure _
  |cons a ns ih=>
    have hb:validN ns:=fun b hb=>h b (by simp [hb])
    by_cases hn:ns=[]
    · simp [sampler,hn,good_pure]
    · simp only [sampler,if_neg hn]
      exact good_bind _ (draws_good _ (sampleOne_good d a ns hb hn) _) _ (fun _ _=>good_map _ (ih hb) _)

theorem sampler_expect {V:Type*}(d:ℝ)(ns:List (Neighbor V))(h:validN ns)(x:V→ℝ):
    expect (sampler d ns) (energy x)=cliqueNumer x ns/d:=by
  induction ns with
  |nil=>simp [sampler,expect_pure,energy,cliqueNumer]
  |cons a ns ih=>
    have hb:validN ns:=fun b hb=>h b (by simp [hb])
    by_cases hn:ns=[]
    · subst ns;simp [sampler,expect_pure,energy,cliqueNumer,suffixQuad,sumN]
    · simp only [sampler,if_neg hn,expect_bind,expect_map,Function.comp_def,energy_append]
      have he (es:List (Edge V)):expect (sampler d ns) (fun rest=>energy x es+energy x rest)=
          energy x es+expect (sampler d ns) (energy x):=by
        rw [expect_add,expect_const,(sampler_good d ns hb).2,one_mul]
      simp_rw [he,ih hb,expect_add,expect_const,
        (draws_good _ (sampleOne_good d a ns hb hn) _).2,one_mul,
        draws_energy _ (sampleOne_good d a ns hb hn),sampleOne_expect d a ns x hb hn]
      have ht:0<(sourceCopies a:ℝ):=by exact_mod_cast (show 0<sourceCopies a from Nat.lt_min.mpr ⟨(h a (by simp)).2,by decide⟩)
      change (sourceCopies a:ℝ)*(a.weight/sourceCopies a*suffixQuad x a.vertex ns/d)+cliqueNumer x ns/d=
        (a.weight*suffixQuad x a.vertex ns+cliqueNumer x ns)/d
      field_simp <;> ring

#print axioms star_pivot_identity
#print axioms sampler_good
#print axioms sampler_expect
end
end AC2
