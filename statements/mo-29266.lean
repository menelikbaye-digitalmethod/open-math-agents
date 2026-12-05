import Mathlib

open scoped BigOperators

namespace OMA.S_mo_29266

/-- The adjacent-swap recursion has an explicit solution given by the permutation
sign times the exponential of a position-weighted sum.
Source: https://mathoverflow.net/questions/29266 -/
theorem main :
    ∀ (n : ℕ) (k : Fin n → ℂ),
      let A : Equiv.Perm (Fin n) → ℂ := fun P =>
        ((P.sign : ℤ) : ℂ) *
          Complex.exp (-Complex.I * ∑ t : Fin n, (t.val : ℂ) * k (P t))
      ∀ (P : Equiv.Perm (Fin n)) (i j : Fin n), j.val = i.val + 1 →
        A (P * Equiv.swap i j) / A P =
          -Complex.exp (-Complex.I * (k (P i) - k (P j))) := by
  sorry

end OMA.S_mo_29266
