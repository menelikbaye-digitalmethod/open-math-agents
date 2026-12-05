import Mathlib

/-!
# Coupled sequences: does b converge when a₀ > 1?

Source: https://mathoverflow.net/questions/387532
Credit: @t1c1

The question studies the coupled sequences `a_{n+1} = a_n + b_n + a_n / b_n` and
`b_{n+1} = b_n (1 + b_n / a_n)`. It reports: *Both sequences grow without bound if b₀ > 1 and if
a₀ = b₀ = 1 but if a₀ > 1 then sequence b approaches a limit*, with the examples `a₀ = 2` (limit
about 4.0894) and `a₀ = 3` (limit about 2.2109), both with `b₀ = 1`. This file states the last of
these claims: for `b₀ = 1` and every real `a₀ > 1`, the sequence `(b_n)` converges. The question's
other requests (whether the system is known, its name, literature) are not stated here.

Conventions: real starting values; `b₀ = 1`, as in the question's examples; convergence means
convergence to a real number.
-/

namespace OMA.S_mo_387532

/-- One step of the coupled sequences: `a ↦ a + b + a / b`, `b ↦ b (1 + b / a)`. -/
noncomputable def step (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2 + p.1 / p.2, p.2 * (1 + p.2 / p.1))

/-- The pair `(a_n, b_n)` started at `(a₀, b₀)`. -/
noncomputable def orbit (a₀ b₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a₀, b₀)
  | n + 1 => step (orbit a₀ b₀ n)

open Filter in
theorem main : ∀ a₀ : ℝ, 1 < a₀ →
    ∃ L : ℝ, Tendsto (fun n => (orbit a₀ 1 n).2) atTop (nhds L) := by
  sorry

end OMA.S_mo_387532
