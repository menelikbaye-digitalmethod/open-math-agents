import Mathlib

/-!
# A078613: Same numbers of distinct prime factors of forms 4*k+1 and 4*k+3.

Source: https://oeis.org/A078613
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture: a(n) is asymptotic to c*n where c is around 4.
-/

namespace OMA.S_oeis_a078613

/-- Positive integers with equally many distinct prime factors `≡ 1 (mod 4)` and `≡ 3 (mod 4)`. -/
def termSet : Set ℕ :=
  { m : ℕ | 1 ≤ m ∧
    (m.primeFactors.filter (fun p => p % 4 = 1)).card =
      (m.primeFactors.filter (fun p => p % 4 = 3)).card }

/-- The `n`-th term of A078613 (0-indexed). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (· ∈ termSet) n

theorem main :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n + 1 : ℝ)) Filter.atTop (nhds c) := by sorry

end OMA.S_oeis_a078613
