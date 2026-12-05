import Mathlib

/-!
# Smoothing continuous functions in a metric space (MathOverflow 361044)

Source: https://mathoverflow.net/questions/361044
Credit: Sudharsan Rajendiran

For a metric space `(X, ρ)` and `f : X → ℝ` let
`Λ_f(x) = sup_{x' ≠ x} |f(x) - f(x')| / ρ(x, x')` (a value in `[0, ∞]`).
The asker conjectures: for every continuous `f : X → [0, 1]` and every `η > 0` there is
`h : X → [-1, 1]` such that `f̄ = f + η h` satisfies `Λ_f̄(x) ≤ Λ_f(x)` for all `x`, and
`|Λ_f̄(x) - Λ_f̄(x')| ≤ η⁻¹ ρ(x, x') max(Λ_f(x), Λ_f(x'))^2` whenever at least one of
`Λ_f̄(x)`, `Λ_f̄(x')` is finite.

Conventions: `Λ` takes values in `ℝ≥0∞` (the supremum over an empty set is `0`); the absolute
difference in `ℝ≥0∞` is `max (a - b) (b - a)` with truncated subtraction, so it is `∞` when
exactly one of the two values is infinite. No regularity of `h` is required, as in the source.
-/

namespace OMA.S_mo_361044

open scoped ENNReal

/-- The local Lipschitz constant `Λ_f(x) = sup_{x' ≠ x} |f x - f x'| / ρ(x, x')`. -/
noncomputable def lipConst {X : Type} [MetricSpace X] (f : X → ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ (x' : X) (_ : x' ≠ x), ENNReal.ofReal (|f x - f x'| / dist x x')

theorem main :
    ∀ (X : Type) [MetricSpace X] (f : X → ℝ), Continuous f → (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ η : ℝ, 0 < η →
        ∃ h : X → ℝ, (∀ x, h x ∈ Set.Icc (-1 : ℝ) 1) ∧
          (∀ x, lipConst (fun y => f y + η * h y) x ≤ lipConst f x) ∧
          (∀ x x' : X,
            (lipConst (fun y => f y + η * h y) x < ∞ ∨
              lipConst (fun y => f y + η * h y) x' < ∞) →
            max (lipConst (fun y => f y + η * h y) x - lipConst (fun y => f y + η * h y) x')
                (lipConst (fun y => f y + η * h y) x' - lipConst (fun y => f y + η * h y) x) ≤
              ENNReal.ofReal (η⁻¹ * dist x x') * (max (lipConst f x) (lipConst f x')) ^ 2) := by
  sorry

end OMA.S_mo_361044
