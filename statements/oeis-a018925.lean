import Mathlib

/-!
# A018925: Number of isotropic subspaces of a 2n-dimensional unitary space over GF(4).

Source: https://oeis.org/A018925

Formalizes the OEIS conjecture: a(n) = Product_{k=1..n} (4^k + 1).

Conventions: offset 1. The definition uses the product form from the conjecture.
The combinatorial count of isotropic subspaces is not formalized here.
-/

namespace OMA.S_oeis_a018925

/-- `a(n) = Product_{k=1..n} (4^k + 1)`. -/
def a (n : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n, (4 ^ k + 1)

/-- `a(n) = Product_{k=1..n} (4^k + 1)` for `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = ∏ k ∈ Finset.Icc 1 n, (4 ^ k + 1) := by
  sorry

end OMA.S_oeis_a018925
