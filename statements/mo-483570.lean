import Mathlib

namespace OMA.S_mo_483570

/-- The matrix of two-forms in a local coframe. The coefficients may include
any normalization convention, such as the factor 1/2 for real coordinates.
For holomorphic coordinates choose u = dz and v = dbar z. -/
def curvature {R V n d : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype d] (u v : d → V) (c : n → n → d → d → R) :
    Matrix n n (ExteriorAlgebra R V) :=
  fun i j => ∑ a, ∑ b, c i j a b • (ExteriorAlgebra.ι R (u a) * ExteriorAlgebra.ι R (v b))

/-- Wedge of curvature and subsequent trace.
Source: https://mathoverflow.net/questions/483570
Multiplication in the exterior algebra is wedge; matrix multiplication composes
endomorphism indices. This gives both the entries of R wedge R and their trace,
and expands that trace in a local coframe. For (1,1) curvature, u and v are the
holomorphic and antiholomorphic coframes, respectively. V is the cotangent
space, so this is the pointwise formula for differential forms. The endomorphism
indices are i,j,k, whereas a,b,p,q are cotangent-coordinate indices. The same
formula applies to R and F independently, with their respective bundle ranks;
the RHS of the source equation is the difference of these scalar 4-forms. -/
theorem main : ∀ {R V n d : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype n] [DecidableEq n] [Fintype d],
    ∀ (u v : d → V) (c : n → n → d → d → R),
    let A := curvature u v c
    (∀ i j, (A * A) i j = ∑ k, A i k * A k j) ∧
    Matrix.trace (A * A) = ∑ i, ∑ k, A i k * A k i ∧
    Matrix.trace (A * A) = ∑ i, ∑ k, ∑ a, ∑ b, ∑ p, ∑ q,
      (c i k a b * c k i p q) •
        ((ExteriorAlgebra.ι R (u a) * ExteriorAlgebra.ι R (v b)) *
         (ExteriorAlgebra.ι R (u p) * ExteriorAlgebra.ι R (v q))) := by
  sorry

end OMA.S_mo_483570
