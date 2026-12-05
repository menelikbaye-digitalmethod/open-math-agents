import Mathlib

/-!
# Traces of symmetric Hadamard matrices

Source: https://mathoverflow.net/questions/472842

An `n × n` Hadamard matrix is a matrix with entries `±1` whose rows are mutually orthogonal,
that is `H * Hᵀ = n • 1`. If `H` is a symmetric Hadamard matrix, which values can `|trace H|`
take?

The answer: if `n` is not a perfect square then `trace H = 0`. In general
`trace H = e * √n` for an integer `e` with `e ≡ n (mod 2)`, and `|trace H| ≤ n`. So for
`n = s²` (with `n` divisible by `4`, the only case beyond `n ≤ 2`) the only candidates are
`0, 2s, 4s, …, n`.
-/

namespace OMA.S_mo_472842

open Matrix

theorem main :
    ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ),
      (∀ i j, H i j = 1 ∨ H i j = -1) → H * Hᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) →
      Hᵀ = H →
        (¬ IsSquare n → H.trace = 0) ∧
        (∃ e : ℤ, H.trace ^ 2 = e ^ 2 * n ∧ e ≡ (n : ℤ) [ZMOD 2]) ∧
        |H.trace| ≤ n := by
  sorry

end OMA.S_mo_472842
