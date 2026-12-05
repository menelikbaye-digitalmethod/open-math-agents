import Mathlib

/-!
# The radical kernel 1/rad(ab(a+b)/gcd(a,b)^3) is positive definite on the natural numbers

Source: https://mathoverflow.net/questions/361894

Credit: Sudharsan Rajendiran

For the Frey–Hellegouarch curve attached to natural numbers `a, b`, the question notes that
`1/Δ(a,b)` (with `Δ(a,b) = 16 (ab(a+b)/gcd(a,b)^3)^2`) is a positive definite kernel, and states:
it is conjectured that `k(a,b) = 1 / rad(ab(a+b)/gcd(a,b)^3)` is a positive definite kernel over
the natural numbers. (The bold follow-up question about `1/j(a,b)` was answered positively in
the thread; the radical conjecture was not addressed, and is what we state.)

Formalization conventions.
* Natural numbers are the positive integers `a ≥ 1`.
* `rad n` is the product of the distinct primes dividing `n`; the quotient
  `ab(a+b)/gcd(a,b)^3` is an exact natural-number division.
* Positive definite kernel (in the sense used in the question, i.e. every Gram matrix is
  positive semidefinite): for every finite set `s` of positive integers and all real weights
  `c`, `∑_{a,b ∈ s} c(a) c(b) k(a,b) ≥ 0`.
-/

namespace OMA.S_mo_361894

/-- The radical of `n`: the product of its distinct prime factors. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The kernel `k(a,b) = 1 / rad(ab(a+b)/gcd(a,b)^3)`. -/
noncomputable def k (a b : ℕ) : ℝ :=
  1 / (rad (a * b * (a + b) / Nat.gcd a b ^ 3) : ℝ)

theorem main :
    ∀ (s : Finset ℕ) (c : ℕ → ℝ), (∀ a ∈ s, 1 ≤ a) →
      0 ≤ ∑ a ∈ s, ∑ b ∈ s, c a * c b * k a b := by
  sorry

end OMA.S_mo_361894
