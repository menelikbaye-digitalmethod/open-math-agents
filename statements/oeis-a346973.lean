import Mathlib

/-!
# OEIS A346973: a(n) = a(n-1) mod a(n-8) + a(n-2) mod a(n-7) + a(n-3) mod a(n-6) + a(n-4) mod a(n-5)

Source: https://oeis.org/A346973

Credit: @max-otc

Claim: the sequence never reaches 0 (so it is infinite), and a(n)^(1/n) tends to a limit c with 1.11675 < c < 1.11690.
Conventions: offset 1, with a(1..8) = 1..8. Here `a n = b (n-1)`, and the claim is stated for n ≥ 1.
The positivity of all terms is the implicit presupposition of the conjecture, since the sequence stops at a 0 term.
Not stated here: nothing else.
-/

namespace OMA.S_oeis_a346973

/-- Zero-indexed version of the recurrence: `b k = a (k+1)`. -/
def b : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 8
  | n + 8 => b (n + 7) % b n + b (n + 6) % b (n + 1) + b (n + 5) % b (n + 2)
      + b (n + 4) % b (n + 3)

/-- The OEIS sequence A346973 with offset 1. -/
def a (n : ℕ) : ℕ := b (n - 1)

theorem main : (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧
    ∃ c : ℝ, 1.11675 < c ∧ c < 1.11690 ∧
      Filter.Tendsto (fun n : ℕ => ((a n : ℝ)) ^ ((1 : ℝ) / (n : ℝ)))
        Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a346973
