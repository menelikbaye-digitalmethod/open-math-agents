import Mathlib

namespace OMA.S_mo_260618

noncomputable def initialCount (A : Set ℤ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin N)).filter fun j => (j.val : ℤ) + 1 ∈ A).card

/-- A set of positive upper density has a nontrivial progression of every
finite length starting at zero in its difference set. Positive upper density
is expressed by a lower bound of 1/q for the density at arbitrarily large N.
Source: https://mathoverflow.net/questions/260618 -/
theorem main :
    ∀ A : Set ℤ,
      (∃ q : ℕ, 0 < q ∧ ∀ lower : ℕ, ∃ N ≥ lower, N ≤ q * initialCount A N) →
      ∀ n : ℕ, ∃ b : ℤ, b ≠ 0 ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ x ∈ A, ∃ y ∈ A, x - y = (k : ℤ) * b := by
  sorry

end OMA.S_mo_260618
