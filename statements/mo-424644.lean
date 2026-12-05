import Mathlib

namespace OMA.S_mo_424644

open scoped unitInterval

theorem main : ∀ k : ℕ → ℕ, ∃ f : C(I, ℝ),
    {x : I | IsLocalExtr f x}.Finite ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : Polynomial ℝ,
      ‖f - p.toContinuousMapOn (Set.Icc 0 1)‖ < 1 / (n : ℝ) →
      k n ≤ p.natDegree := by
  sorry

end OMA.S_mo_424644
