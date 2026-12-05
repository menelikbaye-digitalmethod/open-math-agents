import Mathlib

namespace OMA.S_mo_345359

/-- Question 2: for a nontrivial commutative ring `R` of positive characteristic and `n ≥ 2`, is
there always a solution of `a_1 + ⋯ + a_n = a_1 ⋯ a_n` with every `a_i ≠ 0`? -/
theorem main :
    ∀ (R : Type) [CommRing R] [Nontrivial R], ringChar R ≠ 0 →
      ∀ n : ℕ, 2 ≤ n → ∃ a : Fin n → R, (∀ i, a i ≠ 0) ∧ ∑ i, a i = ∏ i, a i := by
  sorry

end OMA.S_mo_345359
