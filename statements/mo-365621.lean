import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Does Goldbach's conjecture imply the Hardy–Littlewood counting asymptotic?

Source: https://mathoverflow.net/questions/365621
Credit: @ianlucas1

The source's dots count each pair once, so the leading constant below is `C₂`,
where the ordered-pair counting function would have leading constant `2 * C₂`.
-/

namespace OMA.S_mo_365621

open scoped BigOperators

/-- Unordered representations of `n` as a sum of two primes. -/
def representationCount (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun p => p.Prime ∧ (n - p).Prime ∧ p ≤ n - p).card

/-- The twin prime constant `C₂`. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)

/-- Hardy–Littlewood's predicted count for unordered pairs at an even argument. -/
noncomputable def predictedCount (n : ℕ) : ℝ :=
  twinPrimeConstant * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 *
    ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n) →
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (representationCount (2 * n) : ℝ))
      (fun n : ℕ => predictedCount (2 * n)) := by
  sorry

end OMA.S_mo_365621

