import Mathlib

/-!
# Is this structure a Banach bundle?

Source: https://mathoverflow.net/questions/198269
Credit: @xor2k

The question (MathOverflow 198269) reads:
  Let X be a Banach space. Put Y = { phi in X^* : ||phi|| <= 1 and phi /= 0 } which is a locally
  compact Hausdorf space with the weak star topology.
  Is there a well known Banach bundle structure over Y with the disjoint union of ker phi,
  phi in Y? In particular are all ker phi, phi in Y mutually isomorphic Banach spaces?

What is stated: the answer YES to the second, precise question: for any two functionals phi, psi
in Y, the kernels ker phi and ker psi (closed subspaces of X with the induced norm, hence Banach
spaces) are isomorphic Banach spaces. The first question (existence of a well known Banach bundle
structure) is not a precise claim and is not stated.

Reading choices:
* The scalar field is the real or the complex numbers (`RCLike 𝕜`); the statement covers both.
* X^* is the space of continuous linear functionals `X →L[𝕜] 𝕜` with the operator norm.
* Isomorphic Banach spaces means: there is a linear homeomorphism (a continuous linear
  equivalence `≃L[𝕜]`), the usual meaning of isomorphism of Banach spaces; it is not required to
  be an isometry.

The page (data dump of April 2024; later edits and answers were not seen) has one answer
(score 1), which writes down local trivializations y ↦ y - phi_x(y) x of the family of kernels;
the same kind of map, restricted to a kernel, gives the isomorphism.
-/

namespace OMA.S_mo_198269

/-- Any two kernels `ker φ`, `ker ψ` of nonzero functionals of norm at most `1` on a Banach space
are isomorphic Banach spaces. -/
theorem main :
    ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      (φ ψ : X →L[𝕜] 𝕜), φ ≠ 0 → ‖φ‖ ≤ 1 → ψ ≠ 0 → ‖ψ‖ ≤ 1 →
      Nonempty (LinearMap.ker (φ : X →ₗ[𝕜] 𝕜) ≃L[𝕜] LinearMap.ker (ψ : X →ₗ[𝕜] 𝕜)) := by
  sorry

end OMA.S_mo_198269
