import Mathlib

/-!
# Is the set of power matrices decidable?

Source: https://mathoverflow.net/questions/319036
Credit: @max-otc

Claim (as asked): for every positive integer n, the set of n×n integer matrices M such that
M = A^k for some integer k > 1 and some integer n×n matrix A is computable (decidable).
Conventions: matrices are encoded as functions Fin n → Fin n → ℤ, so that the Primcodable
instance gives the notion of computability. Positive n is required.
-/

namespace OMA.S_mo_319036

/-- `M` is a power matrix: `M = A^k` for some integer `k > 1` and integer matrix `A`. -/
def IsPow (n : ℕ) (M : Fin n → Fin n → ℤ) : Prop :=
  ∃ k : ℕ, 1 < k ∧ ∃ A : Matrix (Fin n) (Fin n) ℤ, A ^ k = Matrix.of M

theorem main : ∀ n : ℕ, 0 < n → ComputablePred (IsPow n) := by
  sorry

end OMA.S_mo_319036
