import Mathlib

namespace OMA.S_mo_485162

def B (n : ℕ) : ℚ := (Nat.choose (2 * n) n : ℚ)

theorem main :
    (∀ n : ℕ,
      8 * B n * B (2 * n)
        - 6 * B (n + 1) * B (2 * n)
        + B (n + 1) * B (2 * n + 1) = 0) ∧
    (∀ n k : ℕ,
      8 * B n * B (n + k) * (k : ℚ)
        - 2 * B (n + 1) * B (n + k) * (k : ℚ)
        - 2 * B n * B (n + k + 1) * (k : ℚ)
        + (1 / 2 : ℚ) * B (n + 1) * B (n + k + 1) * (k : ℚ)
        + B (n + 1) * B (n + k)
        - B n * B (n + k + 1) = 0) := by
  sorry

end OMA.S_mo_485162
