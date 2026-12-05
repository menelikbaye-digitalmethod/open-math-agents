import Mathlib

/-!
# OEIS A002125

`a(n) = Sum_{k=0..n} f(k)*f(n-k)` where `f(k) = A002124(k)`, the number of
partitions of `k` into odd primes.

Arises in studying the Goldbach conjecture.
-/

namespace OMA.S_oeis_a002125

/-- Partitions of `n` into parts from the list, with fuel. -/
def cc : ℕ → List ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, [], n => if n = 0 then 1 else 0
  | k + 1, p :: ps, n => cc k ps n + (if p ≤ n then cc k (p :: ps) (n - p) else 0)

/-- Number of partitions of `n` into odd primes. -/
def f (n : ℕ) : ℕ :=
  cc (2 * n + 2) ((List.range (n + 1)).filter (fun p => p.Prime ∧ p ≠ 2)) n

def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), f k * f (n - k)

theorem main : ∀ n : ℕ, a n = ∑ k ∈ Finset.range (n + 1), f k * f (n - k) := by
  sorry

end OMA.S_oeis_a002125
