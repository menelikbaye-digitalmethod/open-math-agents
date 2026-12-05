import Mathlib

/-!
# On a variant of Eidelheit's theorem

Source: https://mathoverflow.net/questions/194167 (J.D. Bright, 17 January 2015)
Credit: @sobrien032

Question (MathOverflow 194167, J.D. Bright, 2015).
Can one relax this to prove that if $L(X)$ is isomorphic to a subalgebra of $L(Y)$ then $X$ is isomorphic to a subspace of $Y$?

`main` states the affirmative answer.

Conventions:
* The Banach spaces are arbitrary complete normed spaces over the same real or complex scalar
  field, represented by Mathlib's `RCLike`. This includes the zero space and all dimensions.
  `X →L[𝕜] X` is the full algebra of bounded linear operators, with composition and the operator
  norm, and likewise for `Y`.
* The Banach-algebra isomorphism is a continuous linear equivalence preserving multiplication.
  The subalgebra has the inherited norm. Closedness follows from completeness and the continuous
  inverse. `NonUnitalSubalgebra` permits an internal identity, the image of the identity of
  `L(X)`, which may differ from the identity of `L(Y)`.
* The subspace is a linear subspace with the inherited norm. The isomorphism is a continuous
  linear equivalence. Such a subspace is closed by completeness of `X`, so closedness is explicit.
* The historical reference and the original Eidelheit theorem motivate the question. The
  declaration states the proposed implication.
-/

namespace OMA.S_mo_194167

/-- A Banach-algebra copy of the operator algebra yields a Banach-space copy of the space. -/
theorem main : ∀ (𝕜 X Y : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
    (∃ A : NonUnitalSubalgebra 𝕜 (Y →L[𝕜] Y), IsClosed (A : Set (Y →L[𝕜] Y)) ∧
      ∃ e : (X →L[𝕜] X) ≃L[𝕜] A, ∀ a b, e (a * b) = e a * e b) →
    ∃ Z : Submodule 𝕜 Y, IsClosed (Z : Set Y) ∧ Nonempty (X ≃L[𝕜] Z) := by
  sorry

end OMA.S_mo_194167
