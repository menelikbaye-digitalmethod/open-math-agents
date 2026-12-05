import Mathlib

/-!
# OEIS A275786: `a(n) = Π_{d ∣ n} T(d)`, `T` the triangular numbers

Source: https://oeis.org/A275786
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n) = Π_{d ∣ n} T(d)`, where `T(x) = x (x + 1) / 2` is the `x`-th triangular number (offset 1:
`1, 3, 6, 30, 15, 378, 28, 1080, …`; e.g. the divisors of `4` are `1, 2, 4`, so
`a(4) = T(1) T(2) T(4) = 1·3·10 = 30`). The entry states the conjecture: the sequence is injective
(all terms occur only once).

Conventions:
* Divisors are positive divisors, Mathlib's `Nat.divisors n`; `x (x + 1)` is even, so
  `x * (x + 1) / 2` is exact.
* Injective is meant on the domain of the sequence, `n ≥ 1`.
-/

namespace OMA.S_oeis_a275786

/-- The `x`-th triangular number `x (x + 1) / 2`. -/
def T (x : ℕ) : ℕ :=
  x * (x + 1) / 2

/-- A275786: the product of `T(d)` over the divisors `d` of `n`. -/
def a (n : ℕ) : ℕ :=
  ∏ d ∈ n.divisors, T d

/-- The conjecture stated in the entry: `a` is injective on `n ≥ 1`. -/
theorem main : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a m = a n → m = n := by
  sorry

end OMA.S_oeis_a275786
