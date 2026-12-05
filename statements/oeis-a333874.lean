import Mathlib

/-!
# A333874: numbers `k` such that A173557(k) = A173557(k+1)

Source: https://oeis.org/A333874
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

`A173557(n) = Product_{primes p dividing n} (p-1)`. A333874 lists the numbers `k` such that
`A173557(k) = A173557(k+1)`: 1, 168, 194, 350, 1368, 1628, 3705, 5186, 5328, ...

Conjecture (Kim et al., 2019, as reported in the entry): `A173557(k) = A173557(k+1)` is
divisible by 12 for all the terms `k > 1`.

Formalization notes:
* `f n` is the product of `p - 1` over the distinct prime factors of `n` (`f 1 = 1`).
* The statement: if `k > 1` and `f k = f (k+1)` then 12 divides this common value.
-/

namespace OMA.S_oeis_a333874

/-- A173557(n): the product of `p - 1` over the primes `p` dividing `n`. -/
def f (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (p - 1)

/-- For `k > 1` with `f k = f (k+1)`, the common value is divisible by 12. -/
theorem main : ∀ k : ℕ, 1 < k → f k = f (k + 1) → 12 ∣ f k := by
  sorry

end OMA.S_oeis_a333874
