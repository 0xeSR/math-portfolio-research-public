import SmartTorus
namespace SmartTests
open Lean.Grind SmartTorus
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [HasSquareRoots K]
def shift2 (H:Quad2 (K:=K))(e:K):Quad2 (K:=K):=⟨H.a+2*e,H.b+2*e,H.c⟩
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [HasSquareRoots K] in
theorem shift_quad2 (H:Quad2 (K:=K))(e:K)(v:P2 (K:=K)):Q2 (shift2 H e) v=Q2 H v+2*e*norm2 v:=by
 unfold Q2 shift2 norm2 dot2
 grind
def Taylor2 (f:P2 (K:=K)→K)(x p:P2 (K:=K))(H:Quad2 (K:=K)):Prop:=
 ∀ε:K,0<ε→∃δ:K,0<δ∧∀y,disk y→ds2 y x<δ*δ→
 -ε*ds2 y x≤f y-f x-dot2 p (minus2 y x)-Q2 H (minus2 y x)/2∧
 f y-f x-dot2 p (minus2 y x)-Q2 H (minus2 y x)/2≤ε*ds2 y x
def UpperContact2 (u f:P2 (K:=K)→K)(x:P2 (K:=K)):Prop:=
 ∃r:K,0<r∧∀y,disk y→ds2 y x<r*r→u y-u x≤f y-f x
def UpperTest2 (u:P2 (K:=K)→K)(x p:P2 (K:=K))(H:Quad2 (K:=K)):Prop:=
 ∃f:P2 (K:=K)→K,Taylor2 f x p H∧UpperContact2 u f x
omit [HasSquareRoots K] in
theorem test_jet2 (u:P2 (K:=K)→K)(x p:P2 (K:=K))(H:Quad2 (K:=K))(h:UpperTest2 u x p H):Jet2 u x p H:=by
 obtain ⟨f,ht,δ,hδ,hc⟩:=h
 intro ε hε
 obtain ⟨s,hs,hT⟩:=ht ε hε
 obtain ⟨r,hr,hr1,hr2⟩:=SmartTight.minpos δ s hδ hs
 have h1:=SmartTight.sq_lt_of_between r δ (by grind) hr1
 have h2:=SmartTight.sq_lt_of_between r s (by grind) hr2
 refine ⟨r,hr,?_⟩
 intro y hy hnear
 have hcon:=hc y hy (by grind)
 have hTay:=(hT y hy (by grind)).2
 grind
def quadratic2 (p:P2 (K:=K))(H:Quad2 (K:=K))(x y:P2 (K:=K)):K:=dot2 p (minus2 y x)+Q2 H (minus2 y x)/2
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [HasSquareRoots K] in
theorem quad_at_self2 (p x:P2 (K:=K))(H:Quad2 (K:=K)):quadratic2 p H x x=0:=by
 unfold quadratic2 dot2 Q2 minus2
 grind
omit [HasSquareRoots K] in
theorem ds_nonneg2 (x y:P2 (K:=K)):0≤ds2 y x:=by
 unfold ds2 norm2 dot2
 have h1:=SmartTight.sq_nonneg (y.1-x.1)
 have h2:=SmartTight.sq_nonneg (y.2-x.2)
 unfold minus2
 grind
omit [HasSquareRoots K] in
theorem quadratic_taylor2 (p x:P2 (K:=K))(H:Quad2 (K:=K)):Taylor2 (quadratic2 p H x) x p H:=by
 intro ε he
 refine ⟨1,by grind,?_⟩
 intro y hy hnear
 rw[quad_at_self2]
 unfold quadratic2
 have hp:=OrderedRing.mul_nonneg (by grind:0≤ε) (ds_nonneg2 x y)
 grind
omit [HasSquareRoots K] in
theorem jet_shift_test2 (u:P2 (K:=K)→K)(x p:P2 (K:=K))(H:Quad2 (K:=K))(hJ:Jet2 u x p H)(e:K)(he:0<e):UpperTest2 u x p (shift2 H e):=by
 obtain ⟨r,hr,h⟩:=hJ e he
 refine ⟨quadratic2 p (shift2 H e) x,quadratic_taylor2 p x (shift2 H e),r,hr,?_⟩
 intro y hy hnear
 have hh:=h y hy hnear
 rw[quad_at_self2]
 unfold quadratic2
 rw[shift_quad2]
 unfold ds2 at hh
 grind
def TestSub2 (u g:P2 (K:=K)→K):Prop:=∀x,disk x→∀p H,UpperTest2 u x p H→
 (0<norm2 p→g x*norm2 p≤Q2 H p)∧
 (norm2 p=0→∀ε:K,0<ε→∃e:P2 (K:=K),norm2 e=1∧g x-ε≤Q2 H e)
omit [HasSquareRoots K] in
theorem jetSub_testSub2 (u g:P2 (K:=K)→K)(h:Sub2 u g):TestSub2 u g:=by
 intro x hx p H ht
 exact h x hx p H (test_jet2 u x p H ht)
omit [HasSquareRoots K] in
theorem testSub_jetSub2 (u g:P2 (K:=K)→K)(h:TestSub2 u g):Sub2 u g:=by
 intro x hx p H hJ
 constructor
 · intro hp
   by_cases hh:g x*norm2 p≤Q2 H p
   · exact hh
   · let gap:=g x*norm2 p-Q2 H p
     have hgap:0<gap:=by unfold gap;grind
     have hd:0<2*norm2 p+1:=by grind
     let e:=gap/(2*norm2 p+1)
     have he:0<e:=SmartTight.positive_div _ _ hgap hd
     have hsub:=(h x hx p (shift2 H e) (jet_shift_test2 u x p H hJ e he)).1 hp
     rw[shift_quad2] at hsub
     have heq:(2*norm2 p+1)*e=gap:=by unfold e;grind
     unfold gap at heq
     grind
 · intro hp ε hε
   let e:=ε/4
   have he:0<e:=SmartTight.positive_div _ _ hε (by grind)
   obtain ⟨v,hv,hv'⟩:=(h x hx p (shift2 H e) (jet_shift_test2 u x p H hJ e he)).2 hp (ε/2) (SmartTight.positive_div _ _ hε (by grind))
   rw[shift_quad2,hv] at hv'
   refine ⟨v,hv,?_⟩
   unfold e at hv'
   grind
omit [HasSquareRoots K] in
theorem jet_test_equiv2 (u g:P2 (K:=K)→K):Sub2 u g↔TestSub2 u g:=⟨jetSub_testSub2 u g,testSub_jetSub2 u g⟩
def shift3 (H:Quad3 (K:=K))(e:K):Quad3 (K:=K):=⟨H.a+2*e,H.b+2*e,H.c+2*e,H.d,H.e,H.f⟩
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [HasSquareRoots K] in
theorem shift_quad3 (H:Quad3 (K:=K))(e:K)(v:P3 (K:=K)):Q3 (shift3 H e) v=Q3 H v+2*e*norm3 v:=by
 unfold Q3 shift3 norm3 dot3
 grind
def Taylor3 (f:P3 (K:=K)→K)(x p:P3 (K:=K))(H:Quad3 (K:=K)):Prop:=
 ∀ε:K,0<ε→∃δ:K,0<δ∧∀y,torus y→ds3 y x<δ*δ→
 -ε*ds3 y x≤f y-f x-dot3 p (minus3 y x)-Q3 H (minus3 y x)/2∧
 f y-f x-dot3 p (minus3 y x)-Q3 H (minus3 y x)/2≤ε*ds3 y x
def UpperContact3 (u f:P3 (K:=K)→K)(x:P3 (K:=K)):Prop:=
 ∃r:K,0<r∧∀y,torus y→ds3 y x<r*r→u y-u x≤f y-f x
def UpperTest3 (u:P3 (K:=K)→K)(x p:P3 (K:=K))(H:Quad3 (K:=K)):Prop:=
 ∃f:P3 (K:=K)→K,Taylor3 f x p H∧UpperContact3 u f x
theorem test_jet3 (u:P3 (K:=K)→K)(x p:P3 (K:=K))(H:Quad3 (K:=K))(h:UpperTest3 u x p H):Jet3 u x p H:=by
 obtain ⟨f,ht,δ,hδ,hc⟩:=h
 intro ε hε
 obtain ⟨s,hs,hT⟩:=ht ε hε
 obtain ⟨r,hr,hr1,hr2⟩:=SmartTight.minpos δ s hδ hs
 have h1:=SmartTight.sq_lt_of_between r δ (by grind) hr1
 have h2:=SmartTight.sq_lt_of_between r s (by grind) hr2
 refine ⟨r,hr,?_⟩
 intro y hy hnear
 have hcon:=hc y hy (by grind)
 have hTay:=(hT y hy (by grind)).2
 grind
def quadratic3 (p:P3 (K:=K))(H:Quad3 (K:=K))(x y:P3 (K:=K)):K:=dot3 p (minus3 y x)+Q3 H (minus3 y x)/2
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [HasSquareRoots K] in
theorem quad_at_self3 (p x:P3 (K:=K))(H:Quad3 (K:=K)):quadratic3 p H x x=0:=by
 unfold quadratic3 dot3 Q3 minus3
 grind
omit [HasSquareRoots K] in
theorem ds_nonneg3 (x y:P3 (K:=K)):0≤ds3 y x:=by
 unfold ds3 norm3 dot3
 have h1:=SmartTight.sq_nonneg (y.1-x.1)
 have h2:=SmartTight.sq_nonneg (y.2.1-x.2.1)
 have h3:=SmartTight.sq_nonneg (y.2.2-x.2.2)
 unfold minus3
 grind
theorem quadratic_taylor3 (p x:P3 (K:=K))(H:Quad3 (K:=K)):Taylor3 (quadratic3 p H x) x p H:=by
 intro ε he
 refine ⟨1,by grind,?_⟩
 intro y hy hnear
 rw[quad_at_self3]
 unfold quadratic3
 have hp:=OrderedRing.mul_nonneg (by grind:0≤ε) (ds_nonneg3 x y)
 grind
theorem jet_shift_test3 (u:P3 (K:=K)→K)(x p:P3 (K:=K))(H:Quad3 (K:=K))(hJ:Jet3 u x p H)(e:K)(he:0<e):UpperTest3 u x p (shift3 H e):=by
 obtain ⟨r,hr,h⟩:=hJ e he
 refine ⟨quadratic3 p (shift3 H e) x,quadratic_taylor3 p x (shift3 H e),r,hr,?_⟩
 intro y hy hnear
 have hh:=h y hy hnear
 rw[quad_at_self3]
 unfold quadratic3
 rw[shift_quad3]
 unfold ds3 at hh
 grind
def TestSub3 (u g:P3 (K:=K)→K):Prop:=∀x,torus x→∀p H,UpperTest3 u x p H→
 (0<norm3 p→g x*norm3 p≤Q3 H p)∧
 (norm3 p=0→∀ε:K,0<ε→∃e:P3 (K:=K),norm3 e=1∧g x-ε≤Q3 H e)
theorem jetSub_testSub3 (u g:P3 (K:=K)→K)(h:Sub3 u g):TestSub3 u g:=by
 intro x hx p H ht
 exact h x hx p H (test_jet3 u x p H ht)
theorem testSub_jetSub3 (u g:P3 (K:=K)→K)(h:TestSub3 u g):Sub3 u g:=by
 intro x hx p H hJ
 constructor
 · intro hp
   by_cases hh:g x*norm3 p≤Q3 H p
   · exact hh
   · let gap:=g x*norm3 p-Q3 H p
     have hgap:0<gap:=by unfold gap;grind
     have hd:0<2*norm3 p+1:=by grind
     let e:=gap/(2*norm3 p+1)
     have he:0<e:=SmartTight.positive_div _ _ hgap hd
     have hsub:=(h x hx p (shift3 H e) (jet_shift_test3 u x p H hJ e he)).1 hp
     rw[shift_quad3] at hsub
     have heq:(2*norm3 p+1)*e=gap:=by unfold e;grind
     unfold gap at heq
     grind
 · intro hp ε hε
   let e:=ε/4
   have he:0<e:=SmartTight.positive_div _ _ hε (by grind)
   obtain ⟨v,hv,hv'⟩:=(h x hx p (shift3 H e) (jet_shift_test3 u x p H hJ e he)).2 hp (ε/2) (SmartTight.positive_div _ _ hε (by grind))
   rw[shift_quad3,hv] at hv'
   refine ⟨v,hv,?_⟩
   unfold e at hv'
   grind
theorem jet_test_equiv3 (u g:P3 (K:=K)→K):Sub3 u g↔TestSub3 u g:=⟨jetSub_testSub3 u g,testSub_jetSub3 u g⟩
def TestSol2 (u g:P2 (K:=K)→K):Prop:=TestSub2 u g∧TestSub2 (fun x=> -u x) (fun x=> -g x)
def TestSol3 (u g:P3 (K:=K)→K):Prop:=TestSub3 u g∧TestSub3 (fun x=> -u x) (fun x=> -g x)
theorem test_solution_lift (u g:P2 (K:=K)→K)(h:TestSol2 u g):TestSol3 (lift u) (lift g):=by
 have h2:Sol2 u g:=⟨testSub_jetSub2 u g h.1,testSub_jetSub2 _ _ h.2⟩
 have h3:=sol_lift u g h2
 exact ⟨jetSub_testSub3 _ _ h3.1,jetSub_testSub3 _ _ h3.2⟩
theorem test_counterexample (a b g:P2 (K:=K)→K)
 (ha:TestSol2 a g)(hb:TestSol2 b g)(hca:Continuous2 a)(hcb:Continuous2 b)
 (hg:∃L:K,Lip2 g L)(hbd:∀x,diskBoundary x→a x=0∧b x=0)
 (hne:∃x,disk x∧b x<a x):
 ∃C:Counterexample (K:=K),TestSol3 C.u C.g∧TestSol3 C.v C.g:=by
 have ha':Sol2 a g:=⟨testSub_jetSub2 _ _ ha.1,testSub_jetSub2 _ _ ha.2⟩
 have hb':Sol2 b g:=⟨testSub_jetSub2 _ _ hb.1,testSub_jetSub2 _ _ hb.2⟩
 obtain ⟨C⟩:=pointwise_comparison_counterexample a b g ha' hb' hca hcb hg hbd hne
 exact ⟨C,⟨jetSub_testSub3 _ _ C.solU.1,jetSub_testSub3 _ _ C.solU.2⟩,⟨jetSub_testSub3 _ _ C.solV.1,jetSub_testSub3 _ _ C.solV.2⟩⟩
#print axioms SmartTests.test_counterexample
#print axioms SmartTests.jet_test_equiv2
#print axioms SmartTests.jet_test_equiv3
#print axioms SmartTests.test_solution_lift
end Field
end SmartTests
