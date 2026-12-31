# K063: exact rectangle reduction for the unresolved collision first moment

Use the notation of recovery_1830/polymer/K063_six_vertex_first_moment.md: t=pi/3, a=t/2=pi/6, normalized collision deficit moments I_0=4/5 and I_1=integral_1^3 b F_tilde(b) db. The normalized six-vertex tree B volume is (737/15+I_1)/648.

There is an alternative exact special-function expression on a fixed square:
  C(y,z) = arcsin(sin y cos z + sqrt(1/4−sin²y sin²z)),
  0<=y,z<=a.
Writing E for uniform average over the square,
  E[C/a] = 49/30,
  I_1 = (1/2) E[(C/a)^2] − 1/24.                                    (1)
Thus the arithmetic question for B becomes that of the second moment of this explicit inverse-trigonometric algebraic function, whose first moment is already known rational. It remains unresolved.

Proof. In the nonlinear excess integral of the earlier collision quadrature, let beta=2c and use y=c−A in place of the average inward-coordinate angle A. Its arccos integrand becomes
  Theta(c,y)=arccos[(sin² c+sin² y−1/4)/(2 sin c sin y)].
The two beta ranges in the earlier note together give, upon reversing integration order, the domain
  0<=y<=a, y+a<=c<=arcsin(sin y+1/2).
Indeed the lower bound A≥a for beta<=2t gives y<=c−a, while A≥c−a for beta>=2t gives y<=a; the upper A threshold gives sin y>=sin c−1/2. These combine exactly to the displayed domain. Theta decreases from a to zero along increasing c for every fixed y>0. Solving the corresponding quadratic for sin c at Theta=z gives c=C(y,z), with z∈[0,a]. The positive square-root branch is forced since the other branch is nonpositive (sin y≤1/2). Integration by parts, or the layer-cake formula, gives
  integral_{y+a}^{C(y,0)} Theta(c,y) dc = integral_0^a [C(y,z)−(y+a)] dz,
  integral_{y+a}^{C(y,0)} c Theta(c,y) dc = (1/2) integral_0^a [C(y,z)^2−(y+a)^2] dz.
The y=0 endpoints are immaterial for integration.

The polynomial baseline in F_tilde is 1/2 on b∈[1,2], and (3−b)^2/2 on b∈[2,3]. Its zeroth and first moments are 2/3 and 9/8, respectively. The nonlinear excess from the earlier quadrature is 4 times its inner integral. On normalizing beta/t, A/t, the zeroth excess becomes (8/t³) integral Theta dc dy, because d beta=2dc. Since t=2a, this equals E[C/a]−E[(y+a)/a] = E[C/a]−3/2. Thus I_0=4/5 implies E[C/a]=49/30. The first-moment excess includes beta/t=c/a, so it equals (1/2)(E[(C/a)^2]−E[((y+a)/a)^2]) = (1/2)(E[(C/a)^2]−7/3). Add 9/8 to prove (1).

This identity removes the moving integration bounds and arccos denominator. The remaining double integral is a period of a logarithmic/algebraic function. No irrationality follows merely from its integral representation, and there is no claimed closed-form evaluation of the second moment. No numeric-only assertion is counted as a proof.
