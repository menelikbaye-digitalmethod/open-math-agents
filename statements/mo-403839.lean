import Mathlib

/-!
# Asymptotic bounds for integrals of the prime-counting error

Source: https://mathoverflow.net/questions/403839
Credit: @sjengelbrecht

Jesse Elliott asks whether both displayed big-O bounds hold unconditionally as x tends
to positive infinity. The logarithmic integral uses the Cauchy principal value at 1.
-/

namespace OMA.S_mo_403839

open Filter MeasureTheory
open scoped Asymptotics

/-- The logarithmic integral. Above 1, first evaluate the principal value at 2 by
pairing points at equal distances from 1, then integrate from 2 to x. The value at
the single point 1 is immaterial to both outer integrals. -/
noncomputable def logarithmicIntegral (x : ℝ) : ℝ :=
  if x < 1 then ∫ t in (0 : ℝ)..x, 1 / Real.log t
  else if x = 1 then 0
  else
    (∫ u in Set.Ioo (0 : ℝ) 1, (1 / Real.log (1 + u) + 1 / Real.log (1 - u))) +
      ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- Difference between the logarithmic integral and the number of primes at most x. -/
noncomputable def primeCountingError (x : ℝ) : ℝ :=
  logarithmicIntegral x - (Nat.primeCounting ⌊x⌋₊ : ℝ)

theorem main :
    (∀ᶠ x : ℝ in atTop,
      IntervalIntegrable (fun t => primeCountingError t / t) volume 0 x ∧
      IntegrableOn (fun t => primeCountingError t / t ^ 2) (Set.Ioi x)) ∧
    (fun x : ℝ => ∫ t in (0 : ℝ)..x, primeCountingError t / t)
      =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (Real.log (Real.log x)) / Real.log x) ∧
    (fun x : ℝ => ∫ t in Set.Ioi x, primeCountingError t / t ^ 2)
      =O[atTop] (fun x : ℝ => Real.log (Real.log (Real.log x)) / (Real.sqrt x * Real.log x)) := by
  sorry

end OMA.S_mo_403839
