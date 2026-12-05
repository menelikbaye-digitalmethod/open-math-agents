import Mathlib

/-!
# A155973: smallest x making a prime-coefficient polynomial an odd prime

Source: https://oeis.org/A155973
Credit: @jarrettbranch

A155973: `a(n)` is the smallest `x` such that
`prime(2n) x^(2n-1) + prime(2n-1) x^(2n-2) + ... + prime(2) x + 2` evaluates to an odd prime:
`1, 1, 1, 11, 23, 1, 1, 75, ...` (offset 1). The entry records:
*Conjecture: The number of 1's in this sequence is infinite.*

Conventions:
* `prime(i)` is `Nat.nth Nat.Prime (i - 1)`, so the coefficient of `x^i` is `Nat.nth Nat.Prime i`
  for `0 ≤ i < 2n` (`Nat.nth Nat.Prime 0 = 2`).
* `x` ranges over the natural numbers (`x = 0` gives the value `2`, which is not an odd prime, so
  allowing it changes nothing). If no `x` works, `sInf` gives `0`, which is not `1`. The
  conjecture is that `a(n) = 1` for infinitely many `n ≥ 1`.
-/

namespace OMA.S_oeis_a155973

/-- The polynomial `prime(2n) x^(2n-1) + ... + prime(2) x + 2`, evaluated at `x`. -/
noncomputable def poly (n x : ℕ) : ℕ := ∑ i ∈ Finset.range (2 * n), Nat.nth Nat.Prime i * x ^ i

/-- `a n`: the smallest `x` for which `poly n x` is an odd prime. -/
noncomputable def a (n : ℕ) : ℕ := sInf {x | (poly n x).Prime ∧ Odd (poly n x)}

/-- OEIS A155973 conjecture: `a(n) = 1` for infinitely many `n ≥ 1`. -/
theorem main : {n : ℕ | 1 ≤ n ∧ a n = 1}.Infinite := by
  sorry

end OMA.S_oeis_a155973
