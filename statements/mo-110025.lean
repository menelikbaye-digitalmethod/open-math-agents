import Mathlib

/-!
# Isometric automorphism of c₀ different than coordinate permutation

Source: https://mathoverflow.net/questions/110025
Credit: @robibok

Question: does there exist an isometric automorphism of `c₀` which is not a permutation of
coordinates?

Formalization notes:
* `c₀` (real sequences tending to `0`, with the sup norm) is modeled as
  `ZeroAtInftyContinuousMap ℕ ℝ`: continuous functions on the discrete space `ℕ` vanishing at
  infinity, with Mathlib's sup norm.
* An isometric automorphism is a surjective linear isometry, i.e. a `LinearIsometryEquiv`.
* A permutation of coordinates is a map of the form `x ↦ (n ↦ x (σ n))` for a bijection
  `σ : ℕ → ℕ`.
* The claim formalized is the affirmative answer: such an isometric automorphism exists.
-/

namespace OMA.S_mo_110025

/-- There is a linear isometric automorphism of `c₀` that is not a permutation of coordinates. -/
theorem main : ∃ T : ZeroAtInftyContinuousMap ℕ ℝ ≃ₗᵢ[ℝ] ZeroAtInftyContinuousMap ℕ ℝ,
    ¬ ∃ σ : Equiv.Perm ℕ, ∀ (f : ZeroAtInftyContinuousMap ℕ ℝ) (n : ℕ), T f n = f (σ n) := by
  sorry

end OMA.S_mo_110025
