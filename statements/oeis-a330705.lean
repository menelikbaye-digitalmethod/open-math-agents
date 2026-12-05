import Mathlib

/-!
# A330705: Numbers k such that A173419(k) < A173419(k-1)

Source: https://oeis.org/A330705
Author of the entry: Dmitry Kamenetsky, Dec 26 2019.

Conjecture (from the entry): "Conjecture: there are no primes in this sequence. This
conjecture is directly related to the conjecture in A173419."

Formalization notes.
* A173419(n) (offset 1) is the length of the shortest computation yielding n using
  addition, subtraction and multiplication starting from 1: x_0 = 1 and x_m = n, with each
  x_k = x_i + x_j, x_k = x_i * x_j or x_k = x_i - x_j for some 0 <= i, j < k; A173419(n)
  is the least such m. `Computes m n` says that such a computation of length m exists
  (values are integers, the sequence `x` is only constrained at indices 0..m), and
  `cost n` is the least such m, written as `sInf`.
* A330705 lists the k (k >= 2, since A173419 starts at n = 1) with
  A173419(k) < A173419(k-1). The conjecture says that no such k is prime.
-/

namespace OMA.S_oeis_a330705

/-- There is a computation x_0 = 1, ..., x_m = n where each later term is the sum,
product or difference of two earlier terms. -/
def Computes (m : ℕ) (n : ℤ) : Prop :=
  ∃ x : ℕ → ℤ, x 0 = 1 ∧ x m = n ∧
    ∀ k, 0 < k → k ≤ m → ∃ i < k, ∃ j < k,
      x k = x i + x j ∨ x k = x i * x j ∨ x k = x i - x j

/-- A173419(n): length of the shortest such computation of n. -/
noncomputable def cost (n : ℕ) : ℕ := sInf {m : ℕ | Computes m (n : ℤ)}

theorem main : ∀ k : ℕ, 2 ≤ k → cost k < cost (k - 1) → ¬ Nat.Prime k := by
  sorry

end OMA.S_oeis_a330705
