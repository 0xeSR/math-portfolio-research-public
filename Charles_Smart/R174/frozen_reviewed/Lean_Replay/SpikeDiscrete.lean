import Std
namespace SpikeDiscrete
open Lean.Grind
variable {K X:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
structure GameData (K X:Type)[Field K][LE K][LT K] where
 eps:K
 epsPos:0<eps
 inside:X→Prop
 nbr:X→X→Prop
 rho:X→X→K
 refl:∀x,inside x→nbr x x
 sym:∀x y,nbr x y→nbr y x
 rhoPos:∀x y,inside x→nbr x y→0<rho x y
 rhoBound:∀x y,inside x→nbr x y→rho x y≤eps
 rhoInterior:∀x y,inside x→inside y→nbr x y→rho x y=eps
def BoundaryZero (G:GameData K X)(u:X→K):Prop:=∀x,¬G.inside x→u x=0
def UpSpec (G:GameData K X)(u:X→K)(x:X)(s:K):Prop:=
 0≤s∧(∀y,G.nbr x y→u y-u x≤G.rho x y*s)∧
 ∃y,G.nbr x y∧u y-u x=G.rho x y*s
def DownSpec (G:GameData K X)(u:X→K)(x:X)(s:K):Prop:=UpSpec G (fun y=>-u y) x s
structure Solution (G:GameData K X)(f u:X→K) where
 up:X→K
 dn:X→K
 upper:∀x,G.inside x→UpSpec G u x (up x)
 lower:∀x,G.inside x→DownSpec G u x (dn x)
 eq:∀x,G.inside x→dn x-up x=G.eps*f x
 bd:BoundaryZero G u
theorem div_pos (a b:K)(ha:0<a)(hb:0<b):0<a/b:=by
 have hi:0<b⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hb
 have h:=OrderedRing.mul_pos ha hi
 grind
theorem div_nonneg (a b:K)(ha:0≤a)(hb:0<b):0≤a/b:=by
 have hi:0≤b⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (show 0≤b by grind)
 have h:=OrderedRing.mul_nonneg ha hi
 grind
theorem mul_cancel_le (a b c:K)(hc:0<c)(h:c*a≤c*b):a≤b:=by
 by_cases he:a≤b
 · exact he
 · have hh:=OrderedRing.mul_lt_mul_of_pos_left (show b<a by grind) hc
   grind
theorem near_max_slopes (G:GameData K X)(f f' u v:X→K)
 (U:Solution G f u)(V:Solution G f' v)(x:X)(hx:G.inside x)(M e:K)
 (hM:∀y,u y-v y≤M)(he:0≤e)(hdef:M-(u x-v x)≤e)(hPos:0<u x-v x):
 U.up x≤V.up x+e/G.eps∧V.dn x≤U.dn x+e/G.eps:=by
 have hUpU:=U.upper x hx
 have hUpV:=V.upper x hx
 have hDnU:=U.lower x hx
 have hDnV:=V.lower x hx
 have hE:0≤e/G.eps:=div_nonneg _ _ he G.epsPos
 have hCan:G.eps*(e/G.eps)=e:=by have h:=Field.div_mul_cancel (x:=e) (y:=G.eps) (by have:=G.epsPos;grind);grind
 constructor
 · obtain ⟨y,hy,hEq⟩:=hUpU.2.2
   have hV:=hUpV.2.1 y hy
   by_cases hI:G.inside y
   · have hR:=G.rhoInterior x y hx hI hy
     rw[hR] at hEq hV
     have hW:=hM y
     apply mul_cancel_le _ _ _ G.epsPos
     grind
   · have hU0:=U.bd y hI
     have hV0:=V.bd y hI
     have hR:=G.rhoPos x y hx hy
     have hS:U.up x≤V.up x:=mul_cancel_le _ _ _ hR (by grind)
     grind
 · obtain ⟨y,hy,hEq⟩:=hDnV.2.2
   have hU:=hDnU.2.1 y hy
   dsimp at hEq hU
   by_cases hI:G.inside y
   · have hR:=G.rhoInterior x y hx hI hy
     rw[hR] at hEq hU
     have hW:=hM y
     apply mul_cancel_le _ _ _ G.epsPos
     grind
   · have hU0:=U.bd y hI
     have hV0:=V.bd y hI
     have hR:=G.rhoPos x y hx hy
     have hS:V.dn x≤U.dn x:=mul_cancel_le _ _ _ hR (by grind)
     grind
theorem near_max_balance (G:GameData K X)(f f' u v:X→K)(U:Solution G f u)(V:Solution G f' v)
 (x:X)(hx:G.inside x)(M e θ:K)(hM:∀y,u y-v y≤M)(he:0≤e)(hdef:M-(u x-v x)≤e)
 (hPos:0<u x-v x)(hθ:f x-f' x≤θ):
 G.eps*(f' x-f x)≤2*(e/G.eps)∧V.up x-U.up x≤G.eps*θ+e/G.eps:=by
 have h:=near_max_slopes G f f' u v U V x hx M e hM he hdef hPos
 have h1:=U.eq x hx
 have h2:=V.eq x hx
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left hθ (show 0≤G.eps by have:=G.epsPos;grind)
 constructor <;> grind
theorem boundary_max_excluded (G:GameData K X)(f f' u v:X→K)(U:Solution G f u)(V:Solution G f' v)
 (x y:X)(hx:G.inside x)(hy:G.nbr x y)(hB:¬G.inside y)
 (M e θ:K)(hM:∀z,u z-v z≤M)(he:0≤e)(hdef:M-(u x-v x)≤e)
 (hθ:f x-f' x≤θ)(hPos:G.eps*G.eps*θ+e<u x-v x)(hθ0:0≤θ)
 (hEq:u y-u x=G.rho x y*U.up x):False:=by
 have hE:0≤G.eps*G.eps*θ+e:=by
   have hp:=G.epsPos
   have h1:=OrderedRing.mul_nonneg (show 0≤G.eps by grind) (show 0≤G.eps by grind)
   have h2:=OrderedRing.mul_nonneg h1 hθ0
   grind
 have h:=near_max_balance G f f' u v U V x hx M e θ hM he hdef (by grind) hθ
 have hU0:=U.bd y hB
 have hV0:=V.bd y hB
 have hV:=(V.upper x hx).2.1 y hy
 have hR:=G.rhoBound x y hx hy
 have hRp:=G.rhoPos x y hx hy
 have hGain:u x-v x≤G.rho x y*(V.up x-U.up x):=by grind
 have hG:0<V.up x-U.up x:=by
   by_cases hp:0<V.up x-U.up x
   · exact hp
   · have hN:=OrderedRing.mul_nonneg (show 0≤G.rho x y by grind) (show 0≤ -(V.up x-U.up x) by grind)
     grind
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hR (show 0≤V.up x-U.up x by grind)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h.2 (show 0≤G.eps by have:=G.epsPos;grind)
 have hCan:G.eps*(e/G.eps)=e:=by have hh:=Field.div_mul_cancel (x:=e) (y:=G.eps) (by have:=G.epsPos;grind);grind
 grind
theorem near_max_transport (G:GameData K X)(f f' u v:X→K)(U:Solution G f u)(V:Solution G f' v)
 (x y:X)(hx:G.inside x)(hy:G.nbr x y)(M e θ δ:K)
 (hM:∀z,u z-v z≤M)(he:0≤e)(hdef:M-(u x-v x)≤e)
 (hθ:f x-f' x≤θ)(hθ0:0≤θ)(hPos:G.eps*G.eps*θ+e<u x-v x)
 (hNear:∀z,G.nbr x z→u z≤u y+δ):
 u x-v x-δ-G.eps*G.eps*θ-e≤u y-v y:=by
 have hE:0≤G.eps*G.eps*θ+e:=by
   have hp:=G.epsPos
   have h1:=OrderedRing.mul_nonneg (show 0≤G.eps by grind) (show 0≤G.eps by grind)
   have h2:=OrderedRing.mul_nonneg h1 hθ0
   grind
 have h:=near_max_balance G f f' u v U V x hx M e θ hM he hdef (by grind) hθ
 obtain ⟨z,hz,hEq⟩:=(U.upper x hx).2.2
 have hI:G.inside z:=by
   by_cases he:G.inside z
   · exact he
   · exact False.elim (boundary_max_excluded G f f' u v U V x z hx hz he M e θ hM (by grind) hdef hθ hPos hθ0 hEq)
 rw[G.rhoInterior x z hx hI hz] at hEq
 have hNear':=hNear z hz
 have hVup:=V.upper x hx
 have hV:=hVup.2.1 y hy
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right (G.rhoBound x y hx hy) hVup.1
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h.2 (show 0≤G.eps by have:=G.epsPos;grind)
 have hCan:G.eps*(e/G.eps)=e:=by have hh:=Field.div_mul_cancel (x:=e) (y:=G.eps) (by have:=G.epsPos;grind);grind
 grind
end SpikeDiscrete
#print axioms SpikeDiscrete.near_max_slopes
#print axioms SpikeDiscrete.near_max_balance
#print axioms SpikeDiscrete.boundary_max_excluded
#print axioms SpikeDiscrete.near_max_transport

