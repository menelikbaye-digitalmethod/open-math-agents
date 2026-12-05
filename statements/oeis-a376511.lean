import Mathlib.Data.Nat.Factors
import Mathlib.Order.Bounds.Defs

/-!
# OEIS A376511: occurrence of entries in the prime-factor-sum table

Sources: https://oeis.org/A376511 and https://oeis.org/A064364

Start with 2. On the first occurrence of a value, append the sum of its
prime factors counted with multiplicity. On its (k)-th occurrence for
(k > 1), append the least unused positive integer whose prime-factor
sum is (k) times that value.

The conjecture as stated in A376511 asks whether every entry in every
row (r > 1) of A064364 eventually appears. Row (r) consists of the
positive integers whose prime factors sum to (r), including multiplicity.
We use index zero for the initial term.
-/

namespace OMA.S_oeis_a376511

/-- Sum of prime factors with multiplicity (A001414). -/
def sopfr (m : ℕ) : ℕ := m.primeFactorsList.sum

/-- The initial value and the two rules for extending A376511. -/
def followsRule (a : ℕ → ℕ) : Prop :=
  a 0 = 2 ∧ ∀ n : ℕ,
    let k := ((List.range (n + 1)).map a).count (a n)
    (k = 1 ∧ a (n + 1) = sopfr (a n)) ∨
      (1 < k ∧ IsLeast {m : ℕ |
        0 < m ∧ sopfr m = k * a n ∧ ∀ i ≤ n, a i ≠ m} (a (n + 1)))

theorem main : ∃ a : ℕ → ℕ, followsRule a ∧
    ∀ r : ℕ, 1 < r → ∀ m : ℕ, 0 < m → sopfr m = r → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a376511
