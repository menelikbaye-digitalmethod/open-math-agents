import Mathlib

/-!
# The series `∑ e^{-an}(n+1)^{-s}` is within `e^{-a}/(1-e^{-a})` of `1`

Source: https://mathoverflow.net/questions/224713, question body: for `a > 0` and complex `s`,
`φ(s, a) = ∑_{n ≥ 0} e^{-an}(n+1)^{-s}`; "if the number `a` is very large, then it is easy to see
that for any `s` with `Re s > 0`, `φ(s, a) = 1 + error` with `|error| ≤ e^{-a}/(1 - e^{-a})`,
thereby `φ(s, a) ≠ 0` for `a` very large."

Stated here: for every real `a > 0` and complex `s` with `Re s > 0` the series converges
(it is summable in `ℂ`), its sum `φ` satisfies `‖φ - 1‖ ≤ e^{-a}/(1 - e^{-a})`, and `φ ≠ 0`
whenever `a > log 2` (this is the precise range in which that bound is below `1`, which makes
"`a` very large" concrete). `(n+1)^{-s}` is the principal complex power `cpow`, which for a
positive real base is `exp(-s log(n+1))`, as in the question.

Not stated: the question proper (methods for small `a`), and the asker's conjecture that
`φ(s, a) ≠ 0` for every `a > 0`, which the asker withdraws in a comment.

Credit: @yhay81
-/

namespace OMA.S_mo_224713

/-- For `a > 0` and `Re s > 0`, `φ(s,a) = ∑ e^{-an}(n+1)^{-s}` converges, `‖φ - 1‖ ≤
e^{-a}/(1-e^{-a})`, and `φ ≠ 0` when `a > log 2`. -/
theorem main : ∀ a : ℝ, 0 < a → ∀ s : ℂ, 0 < s.re →
    Summable (fun n : ℕ => (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)) ∧
    ‖(∑' n : ℕ, (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)) - 1‖ ≤
      Real.exp (-a) / (1 - Real.exp (-a)) ∧
    (Real.log 2 < a → (∑' n : ℕ, (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)) ≠ 0) := by
  sorry

end OMA.S_mo_224713
