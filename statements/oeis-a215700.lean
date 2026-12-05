import Mathlib

/-!
# A215700: Number of primes of the form 1 + b^1024 for 1 < b < 10^n.

Source: https://oeis.org/A215700
Credit: @stoyanov-x

Here li is the logarithmic integral, with the conventional base point 2.
-/

namespace OMA.S_oeis_a215700

noncomputable def li (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / Real.log t

noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc 2 (10 ^ n - 1)).filter fun b => (1 + b ^ 1024).Prime).card

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 0.00783139 * li ((10 : ℝ) ^ n)) := by
  sorry

end OMA.S_oeis_a215700
