import Mathlib

/-!
# OEIS A364837: initial digit of 2^(2^n)

Source: https://oeis.org/A364837
Credit: @max-otc

Claim: the sequence of leading decimal digits of 2^(2^n) obeys Benford's law.
Formalized as: for each digit d in 1..9, the natural density of {n : a n = d} exists and equals log10(1 + 1/d).
Conventions: offset 0, a n = 2^(2^n) / 10^(Nat.log 10 (2^(2^n))), the leading digit.
Not stated here: any weaker or alternative notion of obeying Benford's law (e.g. logarithmic density or only the first digit distribution over other bases).
-/

namespace OMA.S_oeis_a364837

/-- Leading decimal digit of 2^(2^n). -/
def a (n : ℕ) : ℕ := 2 ^ (2 ^ n) / 10 ^ (Nat.log 10 (2 ^ (2 ^ n)))

theorem main : ∀ d : ℕ, 1 ≤ d → d ≤ 9 →
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun n => a n = d)).card : ℝ) / (N : ℝ))
      Filter.atTop
      (nhds (Real.logb 10 (1 + 1 / (d : ℝ)))) := by
  sorry

end OMA.S_oeis_a364837
