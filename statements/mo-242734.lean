import Mathlib

/-!
# Symmetry of a function defined by an integral

Source: https://mathoverflow.net/questions/242734

For `α, β ∈ (-1, 1)` let
`f(α, β) = ∫_0^∞ x^α / (1 + 2 x cos(π β) + x^2) dx`.
The post records (obtained, it says, by using for example the Residue Theorem) the closed form
`f(α, β) = π sin(π α β) / (sin(π α) sin(π β))`, from which `f(α, β) = f(β, α)` is clear, and
asks whether the symmetry can be seen directly from the integral.

We state: the integral converges absolutely for all `α, β ∈ (-1, 1)`; the closed form holds
whenever `α β ≠ 0` (at `α = 0` or `β = 0` the right side is a removable `0/0`); and
`f(α, β) = f(β, α)` for all `α, β ∈ (-1, 1)`. The closed form itself is already given in the post;
the formal statement records it together with the symmetry on the whole square.
-/

namespace OMA.S_mo_242734

open Real

/-- The integrand `x^α / (1 + 2 x cos(π β) + x^2)`. -/
noncomputable def integrand (α β x : ℝ) : ℝ :=
  x ^ α / (1 + 2 * x * Real.cos (π * β) + x ^ 2)

/-- `f(α, β) = ∫_0^∞ x^α / (1 + 2 x cos(π β) + x^2) dx`. -/
noncomputable def f (α β : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), integrand α β x

theorem main :
    (∀ α β : ℝ, α ∈ Set.Ioo (-1 : ℝ) 1 → β ∈ Set.Ioo (-1 : ℝ) 1 →
      MeasureTheory.IntegrableOn (integrand α β) (Set.Ioi 0)) ∧
    (∀ α β : ℝ, α ∈ Set.Ioo (-1 : ℝ) 1 → β ∈ Set.Ioo (-1 : ℝ) 1 → α ≠ 0 → β ≠ 0 →
      f α β = π * Real.sin (π * α * β) / (Real.sin (π * α) * Real.sin (π * β))) ∧
    (∀ α β : ℝ, α ∈ Set.Ioo (-1 : ℝ) 1 → β ∈ Set.Ioo (-1 : ℝ) 1 → f α β = f β α) := by
  sorry

end OMA.S_mo_242734
