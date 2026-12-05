import Mathlib

/-! # Kähler form on the quaternionic unit ball?
Source: https://mathoverflow.net/questions/489749

The Riemannian premise fails even after taking the real part of the tensor.
We use the ambient quaternionic coordinates for the tangent spaces of the open ball.
-/
namespace OMA.S_mo_489749

open scoped Quaternion

def radiusSq {n : ℕ} (q : Fin n → ℍ) : ℝ :=
  ∑ j, Quaternion.normSq (q j)

/-- Real part of the proposed tensor evaluated on two tangent vectors. -/
noncomputable def g {n : ℕ} (q u v : Fin n → ℍ) : ℝ :=
  let a := 1 - radiusSq q
  (-4 / a) * (a • (∑ j, u j * star (v j)) +
    ∑ i, ∑ j, star (q i) * q j * u i * star (v j)).re

/-- In every positive quaternionic dimension the proposed metric fails the
positive-definiteness condition necessary for the requested Riemannian construction. -/
theorem main : ∀ n : ℕ, 0 < n →
    ¬ (∀ q : Fin n → ℍ, radiusSq q < 1 → ∀ u : Fin n → ℍ, u ≠ 0 → 0 < g q u u) := by
  sorry

end OMA.S_mo_489749
