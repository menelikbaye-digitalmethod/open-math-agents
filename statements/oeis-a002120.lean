import Mathlib

/-!
# OEIS A002120

Source: https://oeis.org/A002120
Credit: @JensFred

The source sequence has offset 1, with a(1) = 0 and a(2) = -2. To make
the sequence a unique function on all of ℕ, this statement explicitly extends
it by a(0) = 0. For n > 2 the left side is
a(n) + a(n-2) - sum_{q odd prime, q < n} a(n-q).
It equals (-1)^(n+1) * n when n is prime and 0 otherwise.
Every index inside the sum is positive, so the padding does not affect
the recurrence. With the stated initial terms this recurrence reproduces
the published values for indices 1 through 1000 (OEIS b002120.txt).
-/

namespace OMA.S_oeis_a002120

def IsA002120 (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 0 ∧ a 2 = -2 ∧
    ∀ n : ℕ, 2 < n →
      a n + a (n - 2) -
          (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), a (n - q)) =
        if Nat.Prime n then (-1 : ℤ) ^ (n + 1) * n else 0

theorem main : ∃! a : ℕ → ℤ, IsA002120 a := by
  sorry

end OMA.S_oeis_a002120
