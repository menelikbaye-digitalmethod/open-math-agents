import Mathlib

/-!
# Dimensional curvature identities
Source: https://mathoverflow.net/questions/138406

A third-order example is ∇Ric = (dr ⊗ g)/2 on surfaces. We give its pointwise orthonormal-frame formulation: A d i j k l denotes (∇_d R)_{ijkl}. Only the inherited skew symmetries in the two curvature pairs are needed. The single and double contractions are the components of ∇Ric and dr by metric compatibility.
-/

namespace OMA.S_mo_138406

theorem main : ∀ (A : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ),
    (∀ d i j k l, A d i j k l = -A d j i k l) →
    (∀ d i j k l, A d i j k l = -A d i j l k) →
    ∀ d j l, 2 * (∑ i, A d i j i l) =
      (∑ k, ∑ i, A d i k i k) * (if j = l then 1 else 0) := by
  sorry

end OMA.S_mo_138406
