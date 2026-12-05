import Mathlib

/-!
# OEIS A342321: irreducibility of Luschny's Eulerian-Bernoulli polynomials

Source: https://oeis.org/A342321
Credit: Sudharsan Rajendiran

A342321 is the triangle `T(n, k) = A343277(n) * [x^k] p(n, x)`, where
`p(n, x) = (1/(n+1)) * Sum_{k=0..n} (-1)^k * E1(n, k) * x^(n - k) / binomial(n, k)` and `E1(n, k)`
are the Eulerian numbers (Maple `combinat:-eulerian1`, OEIS A173018). Peter Luschny conjectured
(Mar 2021): for even `n >= 6` the polynomial `p(n, x)/x`, and for odd `n >= 3` the polynomial
`p(n, x)/(x^2 - x)`, is irreducible.

Conventions: irreducibility is over `ℚ`, so the positive integer scaling factor `A343277(n)` is
irrelevant and we work with `p(n, x)` itself in `ℚ[X]`. The Eulerian numbers are given by the
standard recurrence `E1(0, 0) = 1`, `E1(0, k) = 0` for `k > 0`,
`E1(n+1, k) = (k+1) E1(n, k) + (n+1-k) E1(n, k-1)` (number of permutations of `n` letters with
exactly `k` ascents). We state that `x` (resp. `x^2 - x`) divides `p(n, x)` with an irreducible
quotient.
-/

namespace OMA.S_oeis_a342321

open Polynomial

/-- The Eulerian numbers `E1(n, k)` (A173018): the number of permutations of `n` letters with
exactly `k` ascents, via the standard recurrence. -/
def eulerian : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => eulerian n 0
  | n + 1, k + 1 => (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k

/-- Luschny's polynomial
`p(n, x) = (1/(n+1)) * Sum_{k=0..n} (-1)^k * E1(n, k) * x^(n - k) / binomial(n, k)` over `ℚ`. -/
noncomputable def p (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C ((-1 : ℚ) ^ k * (eulerian n k : ℚ) / ((n + 1 : ℚ) * (n.choose k : ℚ))) * X ^ (n - k)

theorem main :
    (∀ n : ℕ, 6 ≤ n → Even n → ∃ q : ℚ[X], p n = X * q ∧ Irreducible q) ∧
      (∀ n : ℕ, 3 ≤ n → Odd n → ∃ q : ℚ[X], p n = (X ^ 2 - X) * q ∧ Irreducible q) := by
  sorry

end OMA.S_oeis_a342321
