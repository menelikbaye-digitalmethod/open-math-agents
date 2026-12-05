import Mathlib

namespace OMA.S_oeis_a298856

/-!
# OEIS A298856

Triangular numbers k for which A240542(k) = A240542(k-1).

Here A235791(n, k) is the irregular triangle with row n, column k (1 <= k <= A003056(n))
listing k copies of every positive integer starting at row k*(k+1)/2, i.e.,
A235791(n, k) = (n - k*(k+1)/2) / k + 1 for k*(k+1)/2 <= n (and 0 otherwise).
A240542(n) = Sum_{k=1..A003056(n)} (-1)^(k+1) * A235791(n, k) is the alternating row sum
of A235791 (with A240542(0) = 0).
A033676(m) is the largest divisor of m less than or equal to sqrt(m), and
A033677(m) = m / A033676(m) is the smallest divisor of m greater than or equal to sqrt(m).

OEIS Comment (Omar E. Pol, Feb 07 2026):
  Conjecture 1: Numbers m such that 2*A033676(m) = A033677(m) - 1.
-/

/-- OEIS A235791(n, k): `k` copies of each positive integer starting at row `k*(k+1)/2`. -/
def a235791 (n k : ℕ) : ℕ :=
  if k = 0 then 0
  else if k * (k + 1) / 2 ≤ n then (n - k * (k + 1) / 2) / k + 1
  else 0

/-- OEIS A240542(n): alternating row sum of A235791 (0 at n = 0). -/
def a240542 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (if k % 2 = 1 then (1 : ℤ) else -1) * (a235791 n k : ℤ)

/-- OEIS A033676(m): largest divisor of `m` with `d^2 <= m` (0 at m = 0). -/
def a033676 (m : ℕ) : ℕ :=
  (m.divisors.filter (fun d => d * d ≤ m)).sup id

/-- OEIS A033677(m): smallest divisor of `m` with `d^2 >= m` (0 at m = 0). -/
def a033677 (m : ℕ) : ℕ :=
  if m = 0 then 0 else m / a033676 m

/-- Predicate for positive triangular numbers. -/
def IsTriangular (m : ℕ) : Prop :=
  ∃ j : ℕ, m = j * (j + 1) / 2

/-- Membership predicate for OEIS A298856: positive triangular numbers `m`
satisfying `A240542(m) = A240542(m - 1)`. -/
def IsA298856 (m : ℕ) : Prop :=
  1 ≤ m ∧ IsTriangular m ∧ a240542 m = a240542 (m - 1)

/-- Conjecture 1 (OEIS A298856, Omar E. Pol): a positive integer `m` belongs to A298856
if and only if `2 * A033676(m) = A033677(m) - 1`. -/
theorem main :
    ∀ m : ℕ, 1 ≤ m → (IsA298856 m ↔ 2 * a033676 m = a033677 m - 1) := by
  sorry

end OMA.S_oeis_a298856
