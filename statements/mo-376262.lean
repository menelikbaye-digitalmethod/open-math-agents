import Mathlib

/-!
# Existence of a distinguished continuous version of the logarithm of a continuous function

Source: https://mathoverflow.net/questions/376262
Credit: @joaonevess

The question: Let `E` be an `ℝ`-Banach space and `φ ∈ C⁰(E, ℂ \ {0})` with `φ(0) = 1`.
I want to show that there is an unique `ψ ∈ C⁰(E, ℂ)` with `ψ(0) = 0` and `φ = e^ψ`.
(The title asks for the same thing: the existence of a distinguished continuous version of
the logarithm of `φ`.)

The rest of the question asks how this claim could be derived from results of Dieudonné
(Appendix IX.2 of Foundations of Modern Analysis); that is a request for a method, not a further
mathematical claim, so it is not stated. The claim itself is stated, as the question gives it.

The answer by the user who replied (score 1) settles it: `E` is path connected, locally path
connected and simply connected, so the lifting criterion for covering maps (Hatcher,
Proposition 1.33) gives a unique continuous lift through the covering map
`exp : ℂ → ℂ \ {0}` with a prescribed value at `0`.

Reading of the notions:
* an `ℝ`-Banach space is a real normed space `E` that is complete
  (`NormedAddCommGroup E`, `NormedSpace ℝ E`, `CompleteSpace E`);
* `φ ∈ C⁰(E, ℂ \ {0})` is a continuous map `φ : E → ℂ` that never takes the value `0`;
* `e^ψ` is the complex exponential `Complex.exp`, and `φ = e^ψ` means `φ x = exp (ψ x)` for all `x`;
* there is a unique `ψ` is `∃!` over continuous maps `ψ : E → ℂ` with `ψ 0 = 0`.
-/

namespace OMA.S_mo_376262

universe u

/-- Every continuous nowhere vanishing `φ : E → ℂ` on a real Banach space with `φ 0 = 1` has a
unique continuous logarithm `ψ` with `ψ 0 = 0`. -/
theorem main :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (φ : E → ℂ),
      Continuous φ → (∀ x, φ x ≠ 0) → φ 0 = 1 →
        ∃! ψ : E → ℂ, Continuous ψ ∧ ψ 0 = 0 ∧ ∀ x, φ x = Complex.exp (ψ x) := by
  sorry

end OMA.S_mo_376262
