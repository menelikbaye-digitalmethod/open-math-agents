import Mathlib

/-!
# Extensions of symmetric unbounded operators

Source: https://mathoverflow.net/questions/387075
Credit: @marcusbuffett

For a spectral projection P on the larger Hilbert space and the
orthogonal projection Q onto the original space, the compressed
operator is QPQ, extended by zero on the orthogonal complement.
It is a projection precisely when P preserves the original subspace.
This is the condition needed to apply the spectral theorem to the
compressed operator-valued measure.
-/

open scoped InnerProductSpace

namespace OMA.S_mo_387075

universe u v

theorem main :
    ∀ {𝕜 : Type u} [RCLike 𝕜] {K : Type v}
      [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
      (P Q : K →ₗ[𝕜] K),
      (∀ x, P (P x) = P x) → (∀ x y, ⟪P x, y⟫_𝕜 = ⟪x, P y⟫_𝕜) →
      (∀ x, Q (Q x) = Q x) → (∀ x y, ⟪Q x, y⟫_𝕜 = ⟪x, Q y⟫_𝕜) →
      let C := fun x => Q (P (Q x))
      (∀ x y, ⟪C x, y⟫_𝕜 = ⟪x, C y⟫_𝕜) ∧
      ((∀ x, C (C x) = C x) ↔ ∀ x, Q x = x → Q (P x) = P x) := by
  sorry

end OMA.S_mo_387075
