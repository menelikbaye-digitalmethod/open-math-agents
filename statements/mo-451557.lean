import Mathlib

namespace OMA.S_mo_451557

open Filter

private def isModularPrime (n p : ℕ) : Prop :=
  1 < p ∧ ∀ a b : ℕ, 1 < a → a < p → 1 < b → b < p → ¬ Nat.ModEq n (a * b) p

private noncomputable def modularPrimeCount (n : ℕ) : ℕ :=
  {p : ℕ | isModularPrime n p}.ncard

/-- MathOverflow 451557 (https://mathoverflow.net/questions/451557/).
The proposed order of growth of the number of modular primes is the
square root of the modulus. The source also asks finer limit questions. -/
theorem main :
    ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧
      ∀ᶠ n : ℕ in atTop,
        lower * Real.sqrt (n : ℝ) ≤ (modularPrimeCount n : ℝ) ∧
        (modularPrimeCount n : ℝ) ≤ upper * Real.sqrt (n : ℝ) := by
  sorry

end OMA.S_mo_451557
