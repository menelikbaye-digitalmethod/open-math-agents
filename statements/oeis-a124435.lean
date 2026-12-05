import Mathlib

/-!
# A124435: Number of effective multiple alignments of three equal-length sequences.

Source: https://oeis.org/A124435
Credit: @jsnider3

Formalizes the conjecture of Peter Bala (Mar 16 2023) recorded in A124435: the supercongruence
a(n*p^r) == a(n*p^(r-1)) (mod p^(2*r)) holds for positive integers n and r and all primes p >= 5.

Conventions:
* The sequence is a(n) = A(n, n, n), where A(i, j, k) counts the effective alignments of three
  sequences of lengths i, j and k and is given in the entry by the recurrence (symmetric in its
  three arguments): A(i, j, 0) = (i+j)!/(i! j!), and
  A(i, j, k) = A(i-1, j, k) + A(i, j-1, k) + A(i, j, k-1) - A(i-1, j-1, k-1) for i, j, k >= 1.
  By symmetry the boundary values are binomial coefficients whenever one argument is 0.
* This recurrence reproduces the 14 listed terms 1, 5, 67, 1109, 20251, ... (checked with a separate
  program), and the congruence was checked there for p = 5, 7, 11 wherever n*p^r < 60; it fails for
  p = 3 (e.g. a(3) - a(1) = 1104 is not divisible by 9), consistent with the condition p >= 5.
* The congruence is in the integers.
-/

namespace OMA.S_oeis_a124435

/-- The number of effective alignments of three sequences of lengths i, j, k. -/
def A : ℕ → ℕ → ℕ → ℤ
  | i, j, 0 => ((i + j).choose i : ℤ)
  | i, 0, k + 1 => ((i + (k + 1)).choose i : ℤ)
  | 0, j + 1, k + 1 => (((j + 1) + (k + 1)).choose (j + 1) : ℤ)
  | i + 1, j + 1, k + 1 =>
    A i (j + 1) (k + 1) + A (i + 1) j (k + 1) + A (i + 1) (j + 1) k - A i j k

/-- A124435: a(n) = A(n, n, n). -/
def a (n : ℕ) : ℤ := A n n n

/-- Bala's supercongruence conjecture recorded in A124435. -/
theorem main : ∀ n r p : ℕ, 0 < n → 0 < r → p.Prime → 5 ≤ p →
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (2 * r)] := by
  sorry

end OMA.S_oeis_a124435
