import Mathlib

/-!
# p^2+a^2 can be a squarefree number with all prime divisors less than p?

Source: https://mathoverflow.net/questions/443850
Credit: @JeremyDevs

Question (MathOverflow 443850, 2023). Let `p` be a prime `≥ 31`. Is there an integer `a < p`
such that `p^2 + a^2` is squarefree and all of its prime divisors are less than `p`? For example,
for `p = 31`, `31^2 + 5^2 = 986 = 2 × 17 × 29`. (Checked up to `3 × 10^6`.)

`main` states the affirmative answer.

Conventions:
* `a` is a natural number with `a < p` (the sign of `a` is irrelevant, and `a = 0` is impossible
  since `p^2` is not squarefree).
-/

namespace OMA.S_mo_443850

/-- For every prime `p ≥ 31` there is `a < p` such that `p^2 + a^2` is squarefree with all prime
divisors less than `p`. -/
theorem main : ∀ p : ℕ, p.Prime → 31 ≤ p → ∃ a : ℕ, a < p ∧ Squarefree (p ^ 2 + a ^ 2) ∧
    ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + a ^ 2 → q < p := by
  sorry

end OMA.S_mo_443850
