import Mathlib

/-!
# A000698: A problem of configurations: a(0) = 1; for n>0, a(n) = (2n-1)!! - Sum_{k=1..n-1} (2k-1)!! a(n-k). Also the number of shellings of

Source: https://oeis.org/A000698
Credit: @toddthorne

Statement formalized: Peter Bala's recurrence (Dec 22 2011),
  a(n+1) = (2*n-1)*a(n) + Sum_{k=1..n} a(k)*a(n+1-k),  with a(1) = 1,
for the sequence defined by the OEIS name.

Note for the reviewer: the source says "for n >= 0", but at n = 0 the right side is
(2*0-1)*a(0) + (empty sum) = -1, not a(1) = 1. The source gives a(1) = 1 separately,
so the recurrence is stated here for n >= 1, the only range where it can hold.
The Riccati equation and Edgar's operator factorization (Problem 4.32) are not stated here.
-/

namespace OMA.S_oeis_a000698

/-- `a` satisfies the defining recurrence of A000698 (the OEIS name). This determines `a`
uniquely, by strong induction on `n`. -/
def IsA000698 (a : ℕ → ℤ) : Prop :=
  a 0 = 1 ∧
  ∀ n : ℕ, 0 < n →
    a n = (Nat.doubleFactorial (2 * n - 1) : ℤ) -
      ∑ k ∈ Finset.Ico 1 n, (Nat.doubleFactorial (2 * k - 1) : ℤ) * a (n - k)

theorem main :
    ∀ a : ℕ → ℤ, IsA000698 a →
    a 1 = 1 ∧
    ∀ n : ℕ, 1 ≤ n →
      a (n + 1) = (2 * (n : ℤ) - 1) * a n + ∑ k ∈ Finset.Icc 1 n, a k * a (n + 1 - k) := by
  sorry

end OMA.S_oeis_a000698
