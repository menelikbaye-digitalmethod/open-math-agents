import Mathlib

/-!
# When a normalized product of chord lengths has a unique maximum

Source: https://mathoverflow.net/questions/134762
Credit: @strickvl

Rotate the distinguished point to (1,0). The other n points have coordinates
(u i, v i). On the unit circle, half the squared distance from (x,y) to the
i-th point is 1 - u i * x - v i * y. All denominators in the original product
are nonzero. The strict inequality is therefore equivalent to comparing these
products with their value at (1,0). The source asks for conditions, giving
separation and discrepancy as examples. We give a necessary and sufficient
polynomial condition. On the literal closed interval the distinguished
parameter must also lie in (0,1), since the endpoints have the same image.
-/

namespace OMA.S_mo_134762

noncomputable def productAt {n : ℕ} (u v : Fin n → ℝ) (x y : ℝ) : ℝ :=
  ∏ i, (1 - (u i * x + v i * y))

noncomputable def polynomialTest {n : ℕ} (u v : Fin n → ℝ) (s : ℝ) : Prop :=
  (∏ i, ((1 - u i) * s^2 - 2 * v i * s + (1 + u i))) <
    (s^2 + 1)^n * productAt u v 1 0

theorem main : ∀ n : ℕ, 0 < n → ∀ u v : Fin n → ℝ,
    (∀ i, u i ^ 2 + v i ^ 2 = 1) → (∀ i, u i ≠ 1) →
    ((∀ x y : ℝ, x^2 + y^2 = 1 → (x ≠ 1 ∨ y ≠ 0) →
      productAt u v x y < productAt u v 1 0) ↔
    ∀ s : ℝ, polynomialTest u v s) := by
  sorry

end OMA.S_mo_134762
