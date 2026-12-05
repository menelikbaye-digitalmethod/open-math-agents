import Mathlib

namespace OMA.S_mo_294173

open Filter
open scoped Topology

private noncomputable def primeCount (a : ℝ) (n : ℕ) : ℕ :=
  ((Finset.Icc n (n + ⌊a * Real.log (n : ℝ)⌋₊)).filter Nat.Prime).card

private noncomputable def proportion (a : ℝ) (m N : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter (fun n => primeCount a n = m)).card : ℝ) / (N : ℝ)

/-- MathOverflow 294173 (https://mathoverflow.net/questions/294173/).
Fix the desired number of primes and suppose the corresponding
short-interval proportions have limits for all nonnegative length
parameters. The limiting proportion is maximal when the parameter
equals the desired number of primes. -/
theorem main :
    ∀ (m : ℕ) (c : ℝ → ℝ),
      (∀ a : ℝ, 0 ≤ a →
        Tendsto (fun N : ℕ => proportion a m N) atTop (𝓝 (c a))) →
      ∀ a : ℝ, 0 ≤ a → c a ≤ c (m : ℝ) := by
  sorry

end OMA.S_mo_294173
