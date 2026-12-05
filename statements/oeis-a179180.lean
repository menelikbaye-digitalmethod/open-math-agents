import Mathlib

/-!
# OEIS A179180: partial sums of A007895 (Zeckendorf summand counts)

Source: https://oeis.org/A179180
Credit: @max-otc

Claim: a(n), the partial sum of A007895 over 0..n, equals the total number of summands in the
Zeckendorf representations of 1, 2, ..., n.
Conventions: offset 0; A007895(k) is the length of Mathlib's `Nat.zeckendorf k`, so A007895(0) = 0;
a(0) = 0 (empty sum over 1..0).
Not stated here: the asymptotic a(n) ~ c n log n.
-/

namespace OMA.S_oeis_a179180

/-- A007895: number of terms in the Zeckendorf representation of n. -/
def b (n : ℕ) : ℕ := (Nat.zeckendorf n).length

/-- A179180: partial sums of A007895, offset 0. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), b k

theorem main : ∀ n : ℕ, a n = ∑ k ∈ Finset.Icc 1 n, (Nat.zeckendorf k).length := by
  sorry

end OMA.S_oeis_a179180
