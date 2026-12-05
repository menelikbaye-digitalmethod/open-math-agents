import Mathlib

open scoped BigOperators

namespace OMA.S_mo_54588

/-- Does a finite Markov chain with exactly one absorbing state necessarily admit
a strict upper bound below one on the second-largest eigenvalue modulus, with
eigenvalues counted with algebraic multiplicity?
Source: https://mathoverflow.net/questions/54588 -/
theorem main :
    ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
      (∃! i, P i i = 1) →
      ∃ bound : ℝ, bound < 1 ∧
        ∀ z ∈ ((P.map Complex.ofReal).charpoly.roots).erase 1, ‖z‖ ≤ bound := by
  sorry

end OMA.S_mo_54588
