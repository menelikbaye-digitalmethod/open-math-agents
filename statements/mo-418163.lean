import Mathlib

/-!
# Unreachable values of the middle-square map

For `k ≥ 1` the question defines the map `H_k` on the integer interval `[0, 2^(2k))` by
`H_k(n) = ⌊n² / 2^k⌋ mod 2^(2k)` (keeping the middle `2k` bits of the square of a `2k`-bit number).
It observes that `H_k(n) = 0` for `n < 2^(k/2)` and that, by a counting argument, several `h` in
`[0, 2^(2k))` are reached by no `H_k(n)`.

This file formalizes that counting consequence in a concrete form: for every `k ≥ 3` there are two
distinct values `h₁ ≠ h₂` in `[0, 2^(2k))` that are not of the form `H_k(n)` with `n < 2^(2k)`.
The question's actual ask (exhibiting an unreachable `h` for large `k` such as 64 or 128) is not
formalized.

Source: https://mathoverflow.net/questions/418163
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_418163

/-- The middle-square map `H_k(n) = ⌊n² / 2^k⌋ mod 2^(2k)`. -/
def H (k n : ℕ) : ℕ := (n ^ 2 / 2 ^ k) % 2 ^ (2 * k)

theorem main : ∀ k : ℕ, 3 ≤ k → ∃ h₁ h₂ : ℕ, h₁ < 2 ^ (2 * k) ∧ h₂ < 2 ^ (2 * k) ∧ h₁ ≠ h₂ ∧
    ∀ n : ℕ, n < 2 ^ (2 * k) → H k n ≠ h₁ ∧ H k n ≠ h₂ := by
  sorry

end OMA.S_mo_418163
