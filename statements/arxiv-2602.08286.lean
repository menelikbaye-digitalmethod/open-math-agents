import Mathlib

/-!
# Sun's x^2 + n y^2 conjecture

Source: https://arxiv.org/abs/2602.08286
Credit: @max-otc

Sun's conjecture (2015): every integer n > 1 can be written as n = x + y with
integers x, y > 0 such that x + n*y and x^2 + n*y^2 are both prime.
Conventions: x, y are natural numbers with x > 0 and y > 0.
Not stated here: the almost-prime partial results for large n proved in the paper.
-/

namespace OMA.S_arxiv_2602_08286

theorem main : ∀ n : ℕ, 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
    Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2) := by
  sorry

end OMA.S_arxiv_2602_08286
