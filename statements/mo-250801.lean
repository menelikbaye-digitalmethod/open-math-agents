import Mathlib

/-!
# Entangled Diophantine equations a(x₁² + k x₂²) + b(x₃² + k x₄²) + c(x₅² + k x₆²) = abc

Source: https://mathoverflow.net/questions/250801
Credit: @jarrettbranch

For `k = 1` the equation `a(x₁²+kx₂²) + b(x₃²+kx₄²) + c(x₅²+kx₆²) = abc` is solvable for all positive
integers `a, b, c`, and the asker's method also handles `k = 2, 3`. The asker verified solvability
for `1 ≤ abc ≤ 10^5` when `k = 4, 5, 6, 7, 8, 10`, found easy counterexamples for `k = 9` and
`k ≥ 11`, and asks: *Does this type of equation has a solution for other k? ... Can you solve it?*

Conventions:
* The unknowns `x₁, …, x₆` are integers.
* `main` states the conjecture suggested by the search: for `k ∈ {4, 5, 6, 7, 8, 10}` the equation
  is solvable for all positive `a, b, c`.
-/

namespace OMA.S_mo_250801

/-- The question of mo-250801, in the affirmative for `k = 4, 5, 6, 7, 8, 10`. -/
theorem main : ∀ k ∈ ({4, 5, 6, 7, 8, 10} : Finset ℤ), ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c →
    ∃ x : Fin 6 → ℤ, a * (x 0 ^ 2 + k * x 1 ^ 2) + b * (x 2 ^ 2 + k * x 3 ^ 2) +
      c * (x 4 ^ 2 + k * x 5 ^ 2) = a * b * c := by
  sorry

end OMA.S_mo_250801
