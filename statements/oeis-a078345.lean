import Mathlib

/-!
# A078345: Numbers k such that F(k) mod k divides F(F(k) mod k) where F(k) denotes the k-th Fibonacci number.

Source: https://oeis.org/A078345
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture: a(n) is asymptotic to c*n*log(n) with c > 0.7.
-/

namespace OMA.S_oeis_a078345

/-- The set of positive integers `k` such that `F(k) % k` divides `F(F(k) % k)`. -/
def termSet : Set ℕ :=
  { k : ℕ | 1 ≤ k ∧ (Nat.fib k % k) ∣ Nat.fib (Nat.fib k % k) }

/-- The `n`-th term of A078345 (0-indexed). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (· ∈ termSet) n

theorem main :
    ∃ c : ℝ, (7 : ℝ) / 10 < c ∧
      Filter.Tendsto
        (fun n : ℕ => (a n : ℝ) / ((n + 1 : ℝ) * Real.log (n + 1 : ℝ)))
        Filter.atTop (nhds c) := by sorry

end OMA.S_oeis_a078345
