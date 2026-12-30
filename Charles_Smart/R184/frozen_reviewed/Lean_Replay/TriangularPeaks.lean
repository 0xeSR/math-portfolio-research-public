import Std
namespace TriangularPeaks
open Lean.Grind
def H (m i j:Int):Int:=
 m*(j/m)*(i/m)+(j/m)*(i%m)+(i/m)*(j%m)+min (i%m) (j%m)
def ceilHalf (n:Int):Int:=(n+1)/2
def O (m i j:Int):Int:=i*j+ceilHalf (i*j+H m i j)
def lap (u:Int→Int→Int)(i j:Int):Int:=
 u (i+1) j+u (i-1) j+u i (j+1)+u i (j-1)+u (i+1) (j+1)+u (i-1) (j-1)-6*u i j
theorem half_identity (n:Int):2*ceilHalf n=n+n%2:=by unfold ceilHalf;omega
theorem half_shift (n t:Int):ceilHalf (n+2*t)=ceilHalf n+t:=by
 unfold ceilHalf
 have he:n+2*t+1=n+1+t*2:=by grind
 rw[he,Int.add_mul_ediv_right _ _ (by decide)]
theorem H_shift (m i j p q:Int)(hm:0<m):
 H m (i+m*q) (j+m*p)=H m i j+p*i+q*j+m*p*q:=by
 unfold H
 rw[Int.add_mul_ediv_left _ _ (by omega),Int.add_mul_ediv_left _ _ (by omega)]
 rw[Int.add_mul_emod_self_left,Int.add_mul_emod_self_left]
 have h1:=Int.ediv_mul_add_emod i m
 have h2:=Int.ediv_mul_add_emod j m
 grind
theorem O_shift (m i j p q:Int)(hm:0<m)(ho:m%2=1):
 O m (i+m*q) (j+m*p)=O m i j+((3*m+1)/2)*(p*i+q*j+m*p*q):=by
 unfold O
 rw[H_shift m i j p q hm]
 let s:=p*i+q*j+m*p*q
 have hm2:2*((m+1)/2)=m+1:=by omega
 have hm3:2*((3*m+1)/2)=3*m+1:=by omega
 have hArg:(i+m*q)*(j+m*p)+(H m i j+p*i+q*j+m*p*q)=i*j+H m i j+2*(((m+1)/2)*s):=by unfold s;grind
 rw[hArg,half_shift]
 unfold s
 grind
theorem lap_affine_shift (u:Int→Int→Int)(a b c i j:Int):
 lap (fun x y=>u x y+a*x+b*y+c) i j=lap u i j:=by unfold lap;grind
theorem lap_periodic (m i j p q:Int)(hm:0<m)(ho:m%2=1):
 lap (O m) (i+m*q) (j+m*p)=lap (O m) i j:=by
 unfold lap
 have h1:(i+m*q+1)=(i+1)+m*q:=by omega
 have h2:(i+m*q-1)=(i-1)+m*q:=by omega
 have h3:(j+m*p+1)=(j+1)+m*p:=by omega
 have h4:(j+m*p-1)=(j-1)+m*p:=by omega
 rw[h1,h2,h3,h4]
 rw[O_shift m (i+1) j p q hm ho,O_shift m (i-1) j p q hm ho,
 O_shift m i (j+1) p q hm ho,O_shift m i (j-1) p q hm ho,
 O_shift m (i+1) (j+1) p q hm ho,O_shift m (i-1) (j-1) p q hm ho,O_shift m i j p q hm ho]
 grind
theorem H_face (m i j:Int)(hm:0<m)(hi:0≤i)(hi2:i≤m)(hj:0≤j)(hj2:j≤m):
 H m i j=min i j:=by
 by_cases he:i=m
 · subst i
   by_cases hj0:j=m
   · subst j
     unfold H
     rw[Int.ediv_self (by omega),Int.emod_self]
     grind
   · have hJ:j<m:=by omega
     unfold H
     rw[Int.ediv_self (by omega),Int.emod_self,Int.ediv_eq_zero_of_lt hj hJ,Int.emod_eq_of_lt hj hJ]
     omega
 · have hI:i<m:=by omega
   by_cases hj0:j=m
   · subst j
     unfold H
     rw[Int.ediv_self (by omega),Int.emod_self,Int.ediv_eq_zero_of_lt hi hI,Int.emod_eq_of_lt hi hI]
     omega
   · have hJ:j<m:=by omega
     unfold H
     rw[Int.ediv_eq_zero_of_lt hi hI,Int.emod_eq_of_lt hi hI,Int.ediv_eq_zero_of_lt hj hJ,Int.emod_eq_of_lt hj hJ]
     omega
def FaceO (i j:Int):Int:=i*j+ceilHalf (i*j+min i j)
theorem O_face (m i j:Int)(hm:0<m)(hi:0≤i)(hi2:i≤m)(hj:0≤j)(hj2:j≤m):
 O m i j=FaceO i j:=by unfold O FaceO;rw[H_face m i j hm hi hi2 hj hj2]
theorem lap_face_interior (m i j:Int)(hm:0<m)(hi:1≤i)(hi2:i<m)(hj:1≤j)(hj2:j<m):
 lap (O m) i j=lap FaceO i j:=by
 unfold lap
 rw[O_face m (i+1) j hm (by omega) (by omega) (by omega) (by omega),
 O_face m (i-1) j hm (by omega) (by omega) (by omega) (by omega),
 O_face m i (j+1) hm (by omega) (by omega) (by omega) (by omega),
 O_face m i (j-1) hm (by omega) (by omega) (by omega) (by omega),
 O_face m (i+1) (j+1) hm (by omega) (by omega) (by omega) (by omega),
 O_face m (i-1) (j-1) hm (by omega) (by omega) (by omega) (by omega),
 O_face m i j hm (by omega) (by omega) (by omega) (by omega)]
theorem mod2_mul (a b:Int):(a*b)%2=(a%2)*(b%2):=by
 rw[Int.mul_emod]
 have ha:0≤a%2∧a%2≤1:=by omega
 have hb:0≤b%2∧b%2≤1:=by omega
 by_cases h:a%2=0
 · rw[h];omega
 · have he:a%2=1:=by omega
   rw[he]
   omega
def parity (i j:Int):Int:=(i*j+min i j)%2
theorem face_twice (i j:Int):
 2*FaceO i j=3*i*j+min i j+parity i j:=by
 unfold FaceO parity
 have h:=half_identity (i*j+min i j)
 grind
theorem lap_face_twice (i j:Int):
 2*lap FaceO i j=6+lap (fun x y=>min x y) i j+lap parity i j:=by
 unfold lap
 have h0:=face_twice i j
 have h1:=face_twice (i+1) j
 have h2:=face_twice (i-1) j
 have h3:=face_twice i (j+1)
 have h4:=face_twice i (j-1)
 have h5:=face_twice (i+1) (j+1)
 have h6:=face_twice (i-1) (j-1)
 grind
theorem parity_less (i j:Int)(h:i≤j):parity i j=(i%2)*((j+1)%2):=by
 unfold parity
 rw[Int.min_eq_left h,show i*j+i=i*(j+1) by grind,mod2_mul]
theorem parity_greater (i j:Int)(h:j≤i):parity i j=(j%2)*((i+1)%2):=by
 unfold parity
 rw[Int.min_eq_right h,show i*j+j=j*(i+1) by grind,mod2_mul]
theorem lap_face_less (i j:Int)(h:i<j):
 lap FaceO i j=if i%2=1∧j%2=0 then 0 else 4:=by
 have hT:=lap_face_twice i j
 have hM:lap (fun x y=>min x y) i j=0:=by
   unfold lap
   dsimp
   rw[Int.min_eq_left (by omega:i+1≤j),Int.min_eq_left (by omega:i-1≤j),Int.min_eq_left (by omega:i≤j+1),
      Int.min_eq_left (by omega:i≤j-1),Int.min_eq_left (by omega:i+1≤j+1),Int.min_eq_left (by omega:i-1≤j-1),Int.min_eq_left (by omega:i≤j)]
   omega
 have hP:lap parity i j=if i%2=1∧j%2=0 then -6 else 2:=by
   unfold lap
   rw[parity_less _ _ (by omega:i+1≤j),parity_less _ _ (by omega:i-1≤j),parity_less _ _ (by omega:i≤j+1),
      parity_less _ _ (by omega:i≤j-1),parity_less _ _ (by omega:i+1≤j+1),parity_less _ _ (by omega:i-1≤j-1),parity_less _ _ (by omega:i≤j)]
   by_cases hi:i%2=0 <;> by_cases hj:j%2=0
   all_goals
     have hai: i%2=0∨i%2=1:=by omega
     have haj: j%2=0∨j%2=1:=by omega
     have h1:(i+1)%2=1-i%2:=by omega
     have h2:(i-1)%2=1-i%2:=by omega
     have h3:(j+1)%2=1-j%2:=by omega
     have h4:(j-1+1)%2=j%2:=by omega
     have h5:(j+1+1)%2=j%2:=by omega
     rw[h1,h2,h3,h4,h5]
     grind
 rw[hM,hP] at hT
 split <;> split at hT <;> omega
theorem face_sym (i j:Int):FaceO i j=FaceO j i:=by unfold FaceO;rw[Int.mul_comm,Int.min_comm]
theorem lap_face_sym (i j:Int):lap FaceO i j=lap FaceO j i:=by
 unfold lap
 rw[face_sym (i+1) j,face_sym (i-1) j,face_sym i (j+1),face_sym i (j-1),face_sym (i+1) (j+1),face_sym (i-1) (j-1),face_sym i j]
 omega
theorem lap_face_greater (i j:Int)(h:j<i):
 lap FaceO i j=if j%2=1∧i%2=0 then 0 else 4:=by rw[lap_face_sym,lap_face_less _ _ h]
theorem lap_face_diagonal (i:Int):lap FaceO i i=3:=by
 have hT:=lap_face_twice i i
 have hM:lap (fun x y=>min x y) i i= -2:=by
   unfold lap
   dsimp
   rw[Int.min_eq_right (by omega:i≤i+1),Int.min_eq_left (by omega:i-1≤i),Int.min_eq_left (by omega:i≤i+1),Int.min_eq_right (by omega:i-1≤i)]
   simp
   omega
 have hP:lap parity i i=2:=by
   unfold lap
   rw[parity_greater _ _ (by omega:i≤i+1),parity_less _ _ (by omega:i-1≤i),
      parity_less _ _ (by omega:i≤i+1),parity_greater _ _ (by omega:i-1≤i),
      parity_less _ _ (by omega:i+1≤i+1),parity_less _ _ (by omega:i-1≤i-1),parity_less _ _ (by omega:i≤i)]
   have h1:(i+1)%2=1-i%2:=by omega
   have h2:(i-1)%2=1-i%2:=by omega
   have h3:(i+1+1)%2=i%2:=by omega
   have h4:(i-1+1)%2=i%2:=by omega
   rw[h1,h2,h3,h4]
   have hp:i%2=0∨i%2=1:=by omega
   grind
 omega
#print axioms TriangularPeaks.O_shift
#print axioms TriangularPeaks.lap_periodic
#print axioms TriangularPeaks.lap_face_less
#print axioms TriangularPeaks.lap_face_diagonal

theorem H_sym (m i j:Int):H m i j=H m j i:=by unfold H;rw[Int.min_comm];grind
theorem O_sym (m i j:Int):O m i j=O m j i:=by unfold O;rw[H_sym];grind
theorem lap_O_sym (m i j:Int):lap (O m) i j=lap (O m) j i:=by
 unfold lap
 rw[O_sym m (i+1) j,O_sym m (i-1) j,O_sym m i (j+1),O_sym m i (j-1),
 O_sym m (i+1) (j+1),O_sym m (i-1) (j-1),O_sym m i j]
 omega
theorem H_left (m j:Int)(hm:2≤m)(hj:0≤j)(hj2:j<m):H m (-1) j=0:=by
 have h:=H_shift m (m-1) j 0 (-1) (by omega)
 have h1:H m (m-1) j=j:=by
   rw[H_face m (m-1) j (by omega) (by omega) (by omega) hj (by omega),Int.min_eq_right (by omega)]
 have he:(m-1)+m*(-1)= -1:=by omega
 have he2:j+m*0=j:=by omega
 rw[he,he2,h1] at h
 grind
theorem H_negdiag (m:Int)(hm:2≤m):H m (-1) (-1)=1:=by
 have h:=H_shift m (m-1) (m-1) (-1) (-1) (by omega)
 have h1:H m (m-1) (m-1)=m-1:=by
   rw[H_face m (m-1) (m-1) (by omega) (by omega) (by omega) (by omega) (by omega)]
   simp
 have he:(m-1)+m*(-1)= -1:=by omega
 rw[he,h1] at h
 grind
theorem lap_axis (m j:Int)(hm:2≤m)(hj:1≤j)(hj2:j<m):lap (O m) 0 j=5:=by
 have h0:H m 0 j=0:=by rw[H_face m 0 j (by omega) (by omega) (by omega) (by omega) (by omega)];omega
 have h1:H m 1 j=1:=by rw[H_face m 1 j (by omega) (by omega) (by omega) (by omega) (by omega)];omega
 have h2:H m (-1) j=0:=H_left m j hm (by omega) hj2
 have h3:H m 0 (j+1)=0:=by rw[H_face m 0 (j+1) (by omega) (by omega) (by omega) (by omega) (by omega)];omega
 have h4:H m 0 (j-1)=0:=by rw[H_face m 0 (j-1) (by omega) (by omega) (by omega) (by omega) (by omega)];omega
 have h5:H m 1 (j+1)=1:=by rw[H_face m 1 (j+1) (by omega) (by omega) (by omega) (by omega) (by omega)];omega
 have h6:H m (-1) (j-1)=0:=H_left m (j-1) hm (by omega) (by omega)
 unfold lap O
 simp only[Int.zero_add,Int.zero_sub]
 rw[h0,h1,h2,h3,h4,h5,h6]
 unfold ceilHalf
 omega
theorem lap_cross (m:Int)(hm:2≤m):lap (O m) 0 0=4:=by
 have h0:H m 0 0=0:=by rw[H_face m 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)];decide
 have h1:H m 1 0=0:=by rw[H_face m 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)];decide
 have h2:H m (-1) 0=0:=H_left m 0 hm (by omega) (by omega)
 have h3:H m 0 1=0:=by rw[H_sym, h1]
 have h4:H m 0 (-1)=0:=by rw[H_sym,h2]
 have h5:H m 1 1=1:=by rw[H_face m 1 1 (by omega) (by omega) (by omega) (by omega) (by omega)];decide
 have h6:H m (-1) (-1)=1:=H_negdiag m hm
 unfold lap O
 simp only[Int.zero_add,Int.zero_sub]
 rw[h0,h1,h2,h3,h4,h5,h6]
 decide
def height (m i j:Int):Int:=
 let x:=i%m
 let y:=j%m
 if x=0∧y=0 then 4 else if x=0∨y=0 then 5 else if x=y then 3
 else if min x y%2=1∧max x y%2=0 then 0 else 4
theorem height_exact (m i j:Int)(hm:2≤m)(ho:m%2=1):lap (O m) i j=height m i j:=by
 let x:=i%m
 let y:=j%m
 have hx:0≤x:=Int.emod_nonneg _ (by omega)
 have hy:0≤y:=Int.emod_nonneg _ (by omega)
 have hx2:x<m:=Int.emod_lt_of_pos _ (by omega)
 have hy2:y<m:=Int.emod_lt_of_pos _ (by omega)
 have he1:i=x+m*(i/m):=by unfold x;have h:=Int.emod_add_mul_ediv i m;omega
 have he2:j=y+m*(j/m):=by unfold y;have h:=Int.emod_add_mul_ediv j m;omega
 have hPer:lap (O m) i j=lap (O m) x y:=by
   have h:=lap_periodic m x y (j/m) (i/m) (by omega) ho
   rwa[←he1,←he2] at h
 rw[hPer]
 unfold height
 change lap (O m) x y=if x=0∧y=0 then 4 else if x=0∨y=0 then 5 else if x=y then 3
   else if min x y%2=1∧max x y%2=0 then 0 else 4
 by_cases hX:x=0
 · rw[hX]
   by_cases hY:y=0
   · rw[hY,lap_cross m hm];simp
   · rw[lap_axis m y hm (by omega) hy2]
     simp[hY]
 · by_cases hY:y=0
   · rw[hY]
     rw[lap_O_sym m x 0,lap_axis m x hm (by omega) hx2]
     simp[hX]
   · rw[if_neg (by simp[hX,hY]),if_neg (by simp[hX,hY]),lap_face_interior m x y (by omega) (by omega) hx2 (by omega) hy2]
     by_cases hxy:x=y
     · rw[hxy,if_pos rfl,lap_face_diagonal]
     · rw[if_neg hxy]
       by_cases h:x<y
       · rw[lap_face_less x y h,Int.min_eq_left (by omega),Int.max_eq_right (by omega)]
       · rw[lap_face_greater x y (by omega),Int.min_eq_right (by omega),Int.max_eq_left (by omega)]
theorem global_stable (m i j:Int)(hm:2≤m)(ho:m%2=1):lap (O m) i j≤5:=by
 rw[height_exact m i j hm ho]
 unfold height
 dsimp
 split <;> (try split) <;> (try split) <;> (try split) <;> omega
end TriangularPeaks
#print axioms TriangularPeaks.lap_axis
#print axioms TriangularPeaks.lap_cross
#print axioms TriangularPeaks.height_exact
#print axioms TriangularPeaks.global_stable

