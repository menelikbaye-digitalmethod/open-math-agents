import Mathlib

/-!
# A308471: Lowest outliers for A057660

Source: https://oeis.org/A308471
Author of the entry: Charlie Neder, May 29 2019.

The entry: A057660(n) is a multiplicative function bounded above by n*(n-1)+1. The terms
are the n such that the ratio between A057660(n) and the upper bound reaches a record low.
It says: "Motivated by Daniel Forgues's conjecture that this sequence consists of 4 and
A051451."

Formalization notes.
* `A057660 n = Sum_{k=1..n} n/gcd(n,k)` (the definition in A057660; the division is exact).
* `ratio n = A057660 n / (n*(n-1)+1)` as a rational number.
* `IsTerm n`: n is positive and its ratio is strictly smaller than the ratio of every
  positive m < n (a record low). This gives 1, 4, 6, 12, 24, 30, 60, ... as in the data.
* A051451 (offset 1) is lcm(1, ..., k) for k >= 1: 1, 2, 6, 12, 60, 420, ...
* The conjecture is stated as: n is a term if and only if n = 4 or n is in A051451.
-/

namespace OMA.S_oeis_a308471

/-- A057660(n) = Sum_{k=1..n} n/gcd(n,k). -/
def A057660 (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, n / Nat.gcd n k

/-- Ratio of A057660(n) to its upper bound n*(n-1)+1. -/
def ratio (n : ℕ) : ℚ := (A057660 n : ℚ) / ((n : ℚ) * ((n : ℚ) - 1) + 1)

/-- n is a term of A308471: the ratio reaches a record low at n. -/
def IsTerm (n : ℕ) : Prop := 0 < n ∧ ∀ m : ℕ, 0 < m → m < n → ratio n < ratio m

/-- A051451(k) = lcm(1, ..., k). -/
def A051451 (k : ℕ) : ℕ := (Finset.Icc 1 k).lcm id

theorem main : ∀ n : ℕ, IsTerm n ↔ (n = 4 ∨ ∃ k : ℕ, 1 ≤ k ∧ n = A051451 k) := by
  sorry

end OMA.S_oeis_a308471
