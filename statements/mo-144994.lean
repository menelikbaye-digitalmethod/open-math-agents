import Mathlib

/-!
# Elements of minimal norm of an affine subset of a Banach space

Source: https://mathoverflow.net/questions/144994

Let `v₁` and `v₂` be unit vectors in a real normed space (in particular, a real Banach space)
`X`. MathOverflow 144994 asks for an explicit function `f(v₁, v₂)` satisfying
`0 ≤ f(v₁, v₂) ≤ ⨅ t : ℝ, ‖v₁ + t • v₂‖` such that `f(v₁, v₂) = 0` only when `v₁` and `v₂`
are parallel.

We take `lowerBound v₁ v₂ := (1 / 2 : ℝ) * min ‖v₁ - v₂‖ ‖v₁ + v₂‖`. For every real normed space
`X` and unit vectors `‖v₁‖ = ‖v₂‖ = 1`:
1. `0 ≤ lowerBound v₁ v₂` and `lowerBound v₁ v₂ ≤ ⨅ t : ℝ, ‖v₁ + t • v₂‖`;
2. `lowerBound v₁ v₂ = 0` if and only if `v₁` and `v₂` are parallel (`v₁ = v₂ ∨ v₁ = -v₂`,
   equivalently `∃ c : ℝ, v₁ = c • v₂`);
3. Sharpness: in `Fin 2 → ℝ` equipped with the `ℓ^∞` norm, `v₁ = ![1, 1]` and `v₂ = ![1, -1]`
   satisfy `‖v₁‖ = 1`, `‖v₂‖ = 1`, `lowerBound v₁ v₂ = 1`, and `⨅ t : ℝ, ‖v₁ + t • v₂‖ = 1`,
   so the constant `1 / 2` cannot be improved.
-/

namespace OMA.S_mo_144994

/-- Explicit universal lower bound `(1 / 2) * min ‖v₁ - v₂‖ ‖v₁ + v₂‖` for `⨅ t, ‖v₁ + t • v₂‖`
on unit vectors. -/
noncomputable def lowerBound {X : Type*} [NormedAddCommGroup X] (v₁ v₂ : X) : ℝ :=
  (1 / 2 : ℝ) * min ‖v₁ - v₂‖ ‖v₁ + v₂‖

/-- Universal lower bound, parallel-vanishing characterization, and sharpness in `ℓ^∞_2` for
MathOverflow 144994. -/
theorem main :
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (v₁ v₂ : X),
      ‖v₁‖ = 1 → ‖v₂‖ = 1 →
        0 ≤ lowerBound v₁ v₂ ∧
        lowerBound v₁ v₂ ≤ ⨅ t : ℝ, ‖v₁ + t • v₂‖ ∧
        (lowerBound v₁ v₂ = 0 ↔ v₁ = v₂ ∨ v₁ = -v₂) ∧
        (lowerBound v₁ v₂ = 0 ↔ ∃ c : ℝ, v₁ = c • v₂)) ∧
    (∃ v₁ v₂ : Fin 2 → ℝ, ‖v₁‖ = 1 ∧ ‖v₂‖ = 1 ∧
      lowerBound v₁ v₂ = 1 ∧ (⨅ t : ℝ, ‖v₁ + t • v₂‖) = 1) := by
  sorry

end OMA.S_mo_144994
