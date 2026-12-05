import Mathlib

/-!
# Twin Fortune Conjecture (OEIS A326228)

Conjecture of A. Dinculescu recorded at https://oeis.org/A326228:
for every prime `p ≥ 5`, letting `x = p# / 6` (where `p#` is the primorial `primorial p`,
OEIS A034386), at least one of the two distances `m - x` or `x - n` is again a twin rank
(an element of OEIS A002822, i.e., a positive integer `k` such that `6 * k - 1` and `6 * k + 1`
are both prime), where `m` is the least twin rank strictly greater than `x` and `n` is the
greatest twin rank strictly less than `x`.
-/

namespace OMA.S_oeis_a326228

/-- A natural number `k` is a twin rank (OEIS A002822) if `6 * k - 1` and `6 * k + 1` are both
prime. Note that this automatically implies `1 ≤ k`. -/
def IsTwinRank (k : ℕ) : Prop :=
  (6 * k - 1).Prime ∧ (6 * k + 1).Prime

/-- `m` is the least twin rank strictly greater than `x`. -/
def IsNextLargerTwinRank (x m : ℕ) : Prop :=
  x < m ∧ IsTwinRank m ∧ ∀ k : ℕ, x < k → k < m → ¬ IsTwinRank k

/-- `n` is the greatest twin rank strictly less than `x`. -/
def IsNextSmallerTwinRank (x n : ℕ) : Prop :=
  n < x ∧ IsTwinRank n ∧ ∀ k : ℕ, n < k → k < x → ¬ IsTwinRank k

/-- Twin Fortune Conjecture (A. Dinculescu, OEIS A326228): for every prime `p ≥ 5`, letting
`x = primorial p / 6`, either the distance from `x` to the next larger twin rank or the distance
from `x` to the next smaller twin rank is again a twin rank. -/
theorem main :
    ∀ p : ℕ, p.Prime → 5 ≤ p →
      let x := primorial p / 6
      (∃ m : ℕ, IsNextLargerTwinRank x m ∧ IsTwinRank (m - x)) ∨
      (∃ n : ℕ, IsNextSmallerTwinRank x n ∧ IsTwinRank (x - n)) := by
  sorry

end OMA.S_oeis_a326228
