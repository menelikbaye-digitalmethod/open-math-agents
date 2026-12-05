import Mathlib

/-!
# Does the diophantine equation prod_{k=1}^n (p_k^{x_k}-1)=y^2 have always at least a solution for n>2?

Source: https://mathoverflow.net/questions/379789
Credit: @JeremyDevs

Question (MathOverflow 379789, 2020). P. G. Walsh proved that `(2^{x_1} - 1)(3^{x_2} - 1) = y^2`
has no solution in positive integers. For the generalization
`∏_{k=1}^n (p_k^{x_k} - 1) = y^2` (`p_k` being the prime of index `k`) positive integer solutions
appear, e.g. `n = 3`: `(2,2,2)`, `y = 24`; `n = 4`: `(2,1,1,1)`, `y = 12`. Does the equation
always have (at least) a solution for `n > 2`?

`main` states the affirmative answer.

Conventions:
* `p_k` is `Nat.nth Nat.Prime k` for `k : Fin n` (0-based), exponents `x k ≥ 1`; each factor is
  at least `1`, so `y` is automatically positive.
-/

namespace OMA.S_mo_379789

/-- For every `n > 2` there are positive exponents `x_k` such that
`∏_{k ≤ n} (p_k^{x_k} - 1)` over the first `n` primes is a perfect square. -/
theorem main : ∀ n : ℕ, 2 < n → ∃ (x : Fin n → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
    ∏ k : Fin n, (Nat.nth Nat.Prime k ^ x k - 1) = y ^ 2 := by
  sorry

end OMA.S_mo_379789
