import Mathlib

/-!
# OEIS A092951: largest prime in the partial sums n + (n+1) - (n-1) + (n+2) - (n-2) + ... 

Source: https://oeis.org/A092951
Credit: @max-otc

Conjecture: no term of A092951 is zero, i.e. for every n ≥ 1 some partial sum of
n + (n+1) - (n-1) + (n+2) - (n-2) + ... + (2n) - 0 is prime.
Conventions: offset 1. The process runs through k = 1..n, adding n+k then subtracting n-k
(the last subtraction is of 0). The partial sums are n + k(k+1) for k = 0..n (after each
pair, and the start) and 2n + k^2 for k = 1..n (after each addition). a(n) is the largest
prime among them, or 0 if none (this matches the data for n = 1..4).
-/

namespace OMA.S_oeis_a092951

/-- The set of all partial sums occurring in the process starting at n. -/
def sums (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).image (fun k => n + k * (k + 1)) ∪
  (Finset.Icc 1 n).image (fun k => 2 * n + k ^ 2)

/-- a(n): the largest prime among the partial sums, or 0 if there is none. -/
def a (n : ℕ) : ℕ := ((sums n).filter Nat.Prime).sup id

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a092951
