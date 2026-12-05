import Mathlib

/-!
# A078671: Number of times the n-th prime appears among the decimal digits of 2^(2^n) + 1, the Fermat numbers.

Source: https://oeis.org/A078671
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Conjectures: Is a(n) monotonically increasing for n > 4?
Does lim_{n->inf} a(n)/a(n+1) = 0.5?
-/

namespace OMA.S_oeis_a078671

/-- Number of contiguous occurrences of `pat` in `s`. -/
def countSublist (pat s : List ℕ) : ℕ :=
  ((List.range (s.length + 1)).filter (fun i => pat.isPrefixOf (s.drop i))).length

/-- Number of times the `n`-th prime (1-indexed) appears in the decimal digits of `2^(2^n) + 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  countSublist
    (Nat.digits 10 (Nat.nth Nat.Prime (n - 1))).reverse
    (Nat.digits 10 (2 ^ (2 ^ n) + 1)).reverse

theorem main :
    (∀ n : ℕ, 4 < n → a n ≤ a (n + 1)) ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (a (n + 1) : ℝ))
      Filter.atTop (nhds ((1 : ℝ) / 2)) := by sorry

end OMA.S_oeis_a078671
