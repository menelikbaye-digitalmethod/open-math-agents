import Mathlib

/-! # Symplectic Runge–Kutta for a matrix differential equation

Source: https://mathoverflow.net/questions/383780

The implicit midpoint rule has the one-stage Butcher coefficients
`a₁₁ = 1/2`, `c₁ = 1/2`, and `b₁ = 1`. The stage state `Y` can be
computed by solving the linear system with coefficient matrix `I - A`.
-/

namespace OMA.S_mo_383780

abbrev Mat (N : ℕ) := Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ

def J (N : ℕ) : Mat N := Matrix.fromBlocks 0 1 (-1) 0

theorem main :
    ∀ (N : ℕ) (H : ℝ → Mat N),
      (∀ i j, ContDiff ℝ ⊤ (fun t => H t i j)) →
      (∀ t : ℝ, 0 ≤ t → (H t).conjTranspose = -H t ∧
        (H t).transpose * J N + J N * H t = 0) →
      ∀ (t h : ℝ), 0 ≤ t → 0 < h → ∀ U : Mat N,
        let A : Mat N := (↑(h / 2) : ℂ) • H (t + h / 2)
        let Y := (1 - A)⁻¹ * U
        let V := (1 + A) * Y
        IsUnit (1 - A) ∧
        (∃! W : Mat N, W = U + A * W) ∧
        Y = U + A * Y ∧
        V = U + (↑h : ℂ) • (H (t + h / 2) * Y) ∧
        V.conjTranspose * V = U.conjTranspose * U ∧
        V.transpose * J N * V = U.transpose * J N * U := by
  sorry

end OMA.S_mo_383780
