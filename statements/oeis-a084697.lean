import Mathlib

/-!
# OEIS A084697: a(1) = 2; for n >= 1, k >= 1, a(n+1) = a(n) + k*n is the smallest such prime.

Source: https://oeis.org/A084697
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture: a(n) ~ c n^2 log(n) for some positive constant c.
-/

namespace OMA.S_oeis_a084697

open Filter Topology

noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 =>
    let prev := a (n + 1)
    sInf {p : ℕ | p.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧ p = prev + k * (n + 1)}

theorem main :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) atTop (𝓝 c) := by
  sorry

end OMA.S_oeis_a084697
