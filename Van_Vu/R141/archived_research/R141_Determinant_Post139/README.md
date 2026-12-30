# R141 — quantitative arbitrary-dimension simplex determinant
Private verification checkpoint 27 December 2026. 23 new named mathematical Lean declarations, strict compiler and independent leanchecker PASS. This is a fresh self-contained ordered-field reconstruction of the determinant perturbation ingredient in the manuscript's lower variance event, with no Mathlib determinant imported.

Define the determinant by its actual Laplace recursion on a square Fin n matrix, deleting the first row and indicated column. maxDet(B,n) and changeDet(B,e,n) are explicit recursive bounds. Lean proves:
* entry bound |M_ij| <= B implies |det M| <= maxDet(B,n);
* both matrices entry-bounded by B and per-entry difference <= e imply |det M - det N| <= changeDet(B,e,n);
* changeDet(B,e,n) = e changeDet(B,1,n), and the exact positive radius r = a^n/[2(changeDet(B,1,n)+1)] for a>0, B>=a bounds determinant error by a^n/2;
* a diagonal matrix with each diagonal entry +/- a has determinant exactly +/- a^n; if a perturbed base p is coordinate-wise delta-close to zero and vertices v_j coordinate-wise delta-close to +/- a e_j with 2 delta <= r and a+2 delta <= B, the determinant of the ACTUAL edge matrix v_j-p has magnitude at least a^n/2.

For the manuscript’s lower variance event one may replace the regular simplex of d existing points in the slice by the right simplex: b_0=0, b_i=e_i/4 for i<d, new x=-e_d/4. All centers lie strictly in the radius-1/2 ball and have pairwise distances >=1/4. Small real Euclidean balls of radius below min(1/32,r/2) satisfy all entry perturbation and height premises. This is an explicit quantitative replacement of the determinant continuity claim, not a stronger CLT. Actual Euclidean ball geometry, equality of Laplace-recursion determinant to Lebesgue volume times d!, and affine change-of-variables/homothetic volume law still require standard analytic library or independent formalization. Poisson event probabilities also external. The complete theorem is not Lean-verified.

AI assisted in mathematical research, writing and verification. No publication or historical-priority assertion.
