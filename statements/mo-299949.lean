import Mathlib

/-!
# Diagonal elements of Hermitian matrices with given eigenvalues

Source: https://mathoverflow.net/questions/299949

Fix an orthonormal frame `B` for the prescribed column space. A
Hermitian matrix with the prescribed nonzero spectrum has the spectral
form `W diag(λ) Wᴴ`, where `W` is an orthonormal frame with column-space
projection `B Bᴴ`. The possible diagonals are obtained from a unitary
matrix acting in that fixed column space alone.
-/

namespace OMA.S_mo_299949

open Matrix

theorem main :
    ∀ (n r : ℕ) (B : Matrix (Fin n) (Fin r) ℂ) (lam : Fin r → ℝ) (d : Fin n → ℝ),
      Bᴴ * B = 1 → (∀ j, lam j ≠ 0) →
      ((∃ W : Matrix (Fin n) (Fin r) ℂ,
          Wᴴ * W = 1 ∧ W * Wᴴ = B * Bᴴ ∧
          ∀ i, (W * diagonal (fun j => (lam j : ℂ)) * Wᴴ) i i = (d i : ℂ)) ↔
        ∃ U : Matrix (Fin r) (Fin r) ℂ,
          Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
          ∀ i, d i = ∑ j : Fin r, lam j * Complex.normSq ((B * U) i j)) := by
  sorry

end OMA.S_mo_299949
