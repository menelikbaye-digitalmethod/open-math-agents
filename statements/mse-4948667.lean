import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Set.Finite.Basic

/-!
# Parities of integer parts of powers of a non-Pisot number

Source: https://math.stackexchange.com/questions/4948667

This states the universal non-Pisot assertion in the title. A negative answer
does not settle its separate rational and non-Pisot algebraic subquestions.
All natural exponents are included; exponent zero contributes only the value 1.

A real number is Pisot precisely when it is greater than 1 and is a root of
a monic integer polynomial whose other complex roots have modulus less than 1.
This is equivalent to the usual definition using the minimal polynomial:
the minimal polynomial divides any monic integer annihilating polynomial.
The original answer by pzq_alex (2024) supplies a nested-interval construction.
-/

open scoped Polynomial

namespace OMA.S_mse_4948667

def IsPisot (α : ℝ) : Prop :=
  1 < α ∧ ∃ p : ℤ[X], p.Monic ∧ Polynomial.aeval α p = 0 ∧
    ∀ z : ℂ, Polynomial.aeval z p = 0 → z ≠ (α : ℂ) → ‖z‖ < 1

theorem main :
    ∀ α : ℝ, 1 < α → ¬ IsPisot α →
      Set.Infinite {m : ℤ | Even m ∧ ∃ n : ℕ, ⌊α ^ n⌋ = m} ∧
      Set.Infinite {m : ℤ | Odd m ∧ ∃ n : ℕ, ⌊α ^ n⌋ = m} := by
  sorry

end OMA.S_mse_4948667
