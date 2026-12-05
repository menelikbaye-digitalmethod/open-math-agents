import Mathlib

/-!
# OEIS A227920: n = x + y + z with Sophie Germain and twin prime conditions

Source: https://oeis.org/A227920
Credit: Sudharsan Rajendiran

A227920(n) is the number of ways to write `n = x + y + z` with `y` and `z` distinct and greater
than `x` such that `6x-1`, `6y-1`, `6xy-1` are Sophie Germain primes and `{6x-1, 6x+1}`,
`{6z-1, 6z+1}`, `{6xz-1, 6xz+1}` are twin prime pairs. Zhi-Wei Sun states:
1. (by part (i) of the conjecture in A227923) for any integer `n > 5` not equal to 14 we have
   `a(n) > 0`;
2. any integer `n > 2` can be written as `x + y + z` (`x, y, z > 0`) such that `6x-1`, `6y-1`,
   `6xy-1`, `6z-1` are Sophie Germain primes, and `{6x-1, 6x+1}` and `{6y-1, 6y+1}` are twin
   prime pairs.
We state both, as a conjunction.

Conventions: `x, y, z` are positive integers (`x ≥ 1`; in 1 also `y, z > x`, `y ≠ z`). `SG q`
means `q` and `2q + 1` are prime; `TP x` means `6x - 1` and `6x + 1` are both prime.
`a(n) > 0` is stated as the existence of a representation.
-/

namespace OMA.S_oeis_a227920

/-- `q` is a Sophie Germain prime. -/
def SG (q : ℕ) : Prop := q.Prime ∧ (2 * q + 1).Prime

/-- `{6x - 1, 6x + 1}` is a twin prime pair. -/
def TP (x : ℕ) : Prop := (6 * x - 1).Prime ∧ (6 * x + 1).Prime

theorem main :
    (∀ n : ℕ, 5 < n → n ≠ 14 → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ x < z ∧ y ≠ z ∧ n = x + y + z ∧
      SG (6 * x - 1) ∧ SG (6 * y - 1) ∧ SG (6 * x * y - 1) ∧ TP x ∧ TP z ∧ TP (x * z)) ∧
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = x + y + z ∧
      SG (6 * x - 1) ∧ SG (6 * y - 1) ∧ SG (6 * x * y - 1) ∧ SG (6 * z - 1) ∧ TP x ∧ TP y) := by
  sorry

end OMA.S_oeis_a227920
