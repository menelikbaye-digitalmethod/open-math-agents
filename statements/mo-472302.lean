import Mathlib

/-!
# Algebraically independent real numbers with rational real power

Source: https://mathoverflow.net/questions/472302
Credit: @harryxo

The question asks whether two algebraically independent irrational real numbers
can have a rational power when one is used as the base and the other as the exponent.

Formalization notes:
* The two numbers form a family indexed by `Fin 2`. Algebraic independence is over
  `ℚ`, and both irrationality conditions are stated explicitly.
* The base is positive so that its power at an irrational real exponent is defined
  in the usual real sense. The power is represented by `Real.rpow`, and the rational
  value is represented by a rational number cast into the reals.

`main` states the affirmative answer.
-/

namespace OMA.S_mo_472302

theorem main : ∃ α β : ℝ, 0 < α ∧ Irrational α ∧ Irrational β ∧
    AlgebraicIndependent ℚ (![α, β] : Fin 2 → ℝ) ∧
    ∃ q : ℚ, α ^ β = (q : ℝ) := by
  sorry

end OMA.S_mo_472302
