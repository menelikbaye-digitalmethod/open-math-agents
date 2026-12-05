import Mathlib

/-!
# OEIS A353757: a(n) = A353750(n) - A353749(n)

Source: https://oeis.org/A353757
Credit: Sudharsan Rajendiran

A353749(n) = phi(n) * A064989(n), where A064989 shifts the prime factorization one step towards
lower primes (it is multiplicative with `A064989(p^e) = q^e`, `q` the largest prime below `p`, and
`A064989(2^e) = 1`). A353750(n) = A353749(sigma(n)), and A353757(n) = A353750(n) - A353749(n).
The entry conjectures that there are no zeros after `a(1) = 0`, i.e. that
`A353749(sigma(n)) = A353749(n)` only for `n = 1`.

Conventions: offset 1; the previous prime of a prime `p ≥ 3` is `Nat.nth Nat.Prime (π(p) - 2)`,
where `π = Nat.primeCounting` (so `π(p) - 1` is the index of `p` itself, with `nth Prime 0 = 2`).
-/

namespace OMA.S_oeis_a353757

/-- A064989: replace each prime `p ≥ 3` in the factorization by the previous prime, drop the 2s. -/
noncomputable def shiftDown (n : ℕ) : ℕ :=
  n.factorization.prod fun p e =>
    (if p = 2 then 1 else Nat.nth Nat.Prime (Nat.primeCounting p - 2)) ^ e

/-- A353749(n) = phi(n) * A064989(n). -/
noncomputable def f (n : ℕ) : ℕ := Nat.totient n * shiftDown n

/-- A353757(n) = A353749(sigma(n)) - A353749(n), in `ℤ`. -/
noncomputable def a (n : ℕ) : ℤ := (f (ArithmeticFunction.sigma 1 n) : ℤ) - f n

/-- A353757 has no zeros at indices `n > 1`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a353757
