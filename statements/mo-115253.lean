import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Shifted primes that are norms of algebraic integers

Source: https://mathoverflow.net/questions/115253/which-integer-polynomials-represent-fewer-primes-in-terms-of-order-of-magnitude

This file states the quantitative conclusion in Question 2, for nontrivial
number fields. It does not claim a classification from Question 1.
The degree-one exception is essential: the norm of an element of ℚ is itself.
-/

open Filter
open scoped Topology NumberField

namespace OMA.S_mo_115253

/-- Number of primes at most X whose predecessor is a norm of an algebraic integer. -/
noncomputable def shiftedNormPrimeCount (K : Type*) [Field K] [NumberField K]
    (X : ℕ) : ℕ := by
  classical
  exact ((Finset.range (X + 1)).filter fun (p : ℕ) =>
    p.Prime ∧ ∃ x : 𝓞 K, Algebra.norm ℤ x = Int.ofNat p - 1).card

theorem main :
∀ (K : Type*) [Field K] [NumberField K] (_hK : 1 < Module.finrank ℚ K),
    Tendsto (fun X : ℕ =>
      (shiftedNormPrimeCount K X : ℝ) / ((X : ℝ) / Real.log (X : ℝ))) atTop (𝓝 0) := by

  sorry

end OMA.S_mo_115253
