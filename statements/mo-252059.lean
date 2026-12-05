import Mathlib

/-!
# What is the set of quotients of arguments of algebraic numbers?

Source: https://mathoverflow.net/questions/252059
Credit: @yhay81

Let `X` be the set of quotients `θ / φ` with `θ, φ ∈ (-π, π]`, `φ ≠ 0`, such that `e^{iθ}`
and `e^{iφ}` are algebraic numbers (elements of the algebraic closure of `ℚ`, here taken
inside `ℂ`). The question asks for a description of `X` and says: "I can show that
`ℚ ⊊ X ⊊ ℝ`". That claim is stated here: the rationals form a proper subset of `X`, and `X`
is a proper subset of `ℝ`.

Not stated here: the open-ended request for a description of `X`.
-/

namespace OMA.S_mo_252059

open Real

theorem main :
    ∀ X : Set ℝ,
      X = {r : ℝ | ∃ θ φ : ℝ, IsAlgebraic ℚ (Complex.exp (θ * Complex.I)) ∧
        IsAlgebraic ℚ (Complex.exp (φ * Complex.I)) ∧ θ ∈ Set.Ioc (-π) π ∧
        φ ∈ Set.Ioc (-π) π ∧ φ ≠ 0 ∧ r = θ / φ} →
      Set.range ((↑) : ℚ → ℝ) ⊂ X ∧ X ⊂ Set.univ := by
  sorry

end OMA.S_mo_252059
