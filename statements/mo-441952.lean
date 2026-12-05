import Mathlib

open Filter Topology
open scoped Matrix

namespace OMA.S_mo_441952

theorem main :
    ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ), A.IsSymm →
    (∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) →
    ∀ (c : ℝ), 0 < c →
    (∀ x : n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ c * (x ⬝ᵥ x)) →
    ∀ x : n → ℝ,
      ∃ y : n → ℝ,
        A *ᵥ y = 0 ∧
        Tendsto (fun k : ℕ => ((1 : Matrix n n ℝ) - (1 / c) • A) ^ k *ᵥ x)
          atTop (𝓝 y) := by
  sorry

end OMA.S_mo_441952
