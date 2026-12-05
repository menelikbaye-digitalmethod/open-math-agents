import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# OEIS A402173: a four-prime pattern

Source: https://oeis.org/A402173

Henri Lifchitz's entry records the Hardy–Littlewood prediction for the four
linear forms p, p + 2, 2p + 1 and 2p + 3. The count bounds p strictly by
10^n, as in the definition. The predicted constant is expressed by its
prime-local factors, since the decimal in the entry is an approximation.
-/

namespace OMA.S_oeis_a402173

def count (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter fun p =>
    p.Prime ∧ (p + 2).Prime ∧ (2 * p + 1).Prime ∧ (2 * p + 3).Prime).card

/-- Residue classes in which at least one of the four forms vanishes. -/
def forbiddenCount (q : ℕ) : ℕ :=
  ((Finset.range q).filter fun r =>
    r % q = 0 ∨ (r + 2) % q = 0 ∨ (2 * r + 1) % q = 0 ∨ (2 * r + 3) % q = 0).card

noncomputable def partialConstant (N : ℕ) : ℝ :=
  ∏ q ∈ (Finset.range (N + 1)).filter Nat.Prime,
    (1 - (forbiddenCount q : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ 4

noncomputable def estimate (C : ℝ) (n : ℕ) : ℝ :=
  C * (10 : ℝ) ^ n / Real.log ((10 : ℝ) ^ n) ^ 4

theorem main :
    ∃ C : ℝ, 0 < C ∧ Filter.Tendsto partialConstant Filter.atTop (nhds C) ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (count n : ℝ)) (estimate C) := by
  sorry

end OMA.S_oeis_a402173
