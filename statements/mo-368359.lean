import Mathlib
/-! # Projective Jacobian matrix and determinant
https://mathoverflow.net/questions/368359

Work in source and target charts with leading coordinate nonzero, choosing the source representative (1,u,v). Write f,g,h for the dehomogenized forms. Their values and first partials are the rows (a,b,c),(p,q,r),(s,t,w). The cone map on this chart is X^d (f,g,h)(Y/X,Z/X). The two tangent coordinates of a lift are its variations of Y/X,Z/X. -/
namespace OMA.S_mo_368359
open Matrix

theorem main : ∀ (K : Type*) [Field K] (d : ℕ) (u v a b c p q r s t w : K), a ≠ 0 →
 let J : Matrix (Fin 3) (Fin 3) K := !![(d:K)*a-u*b-v*c,b,c; (d:K)*p-u*q-v*r,q,r; (d:K)*s-u*t-v*w,t,w]
 let D : Matrix (Fin 2) (Fin 2) K := !![(a*q-p*b)/a^2,(a*r-p*c)/a^2; (a*t-s*b)/a^2,(a*w-s*c)/a^2]
 (∀ (i j k : K), let z := J.mulVec ![i,j,k];
 D.mulVec ![j-u*i,k-v*i] = ![(a*z 1-p*z 0)/a^2,(a*z 2-s*z 0)/a^2]) ∧
 J.det = (d:K)*a^3*D.det := by sorry
end OMA.S_mo_368359
