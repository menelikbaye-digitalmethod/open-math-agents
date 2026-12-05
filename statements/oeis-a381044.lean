import Mathlib

/-!
# OEIS A381044: density of primes followed by small gaps

[Source](https://oeis.org/A381044)

A prime qualifies when its gap to the next prime is below its natural logarithm
divided by `exp γ`, where `γ` is the Euler–Mascheroni constant. The entry
gives a proposed limiting fraction of qualifying primes.
-/

namespace OMA.S_oeis_a381044

/-- The zero-based list of primes. -/
noncomputable def primeAt (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime i

/-- The strict gap criterion in the entry. -/
def SmallGap (i : ℕ) : Prop :=
  (primeAt (i + 1) : ℝ) - primeAt i <
    Real.log (primeAt i) / Real.exp Real.eulerMascheroniConstant

/-- The number of qualifying primes among the first `n` primes. -/
noncomputable def count (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter SmallGap).card

/-- The predicted density relative to all primes. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (count n : ℝ) / n) Filter.atTop
      (nhds (1 - Real.exp (-1 / Real.exp Real.eulerMascheroniConstant))) := by
  sorry

end OMA.S_oeis_a381044
