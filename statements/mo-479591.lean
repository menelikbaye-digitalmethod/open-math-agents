import Mathlib

/-!
# Loop space, parametrization equivalence and the issue of giving a topology

Source: https://mathoverflow.net/questions/479591
Credit: @pankajarm

What is stated: the second question, answered in the negative. The asker calls two parametrised
loops `x, y` equivalent when they have the same image `{x(s)} = {y(s)}`, and asks whether loop
integrals are indeed invariant under this relation. They are not: there are two smooth closed
loops `x, y` in the plane (smooth and 1-periodic on the whole line, so smooth loops on the circle
`[0,1]` with endpoints identified, hence members of the asker's space `X` for `n = 2`), with the
same image `x([0,1]) = y([0,1])`, and a smooth 1-form `P dx₁ + Q dx₂` on the plane whose loop
integrals `∫₀¹ P(x(s)) x₁'(s) + Q(x(s)) x₂'(s) ds` along `x` and along `y` differ, even in
absolute value (so the failure is not just a matter of orientation). In particular no
reparametrisation argument via the chain rule can relate such `x` and `y`.
Reading choices: `n = 2` (the smallest dimension in which this can fail; for `n = 1` every smooth
loop integral vanishes). Membership in `X` (piecewise `C^1` loops with weak second derivative in
`L^2`) is guaranteed by asking for the stronger property that `x, y : ℝ → ℝ × ℝ` are `C^∞` and
1-periodic. The loop integral is the line integral of a smooth 1-form, written with coefficient
functions `P, Q`, parametrised over `[0,1]`; `deriv x s` is the velocity vector.
Asks left out: the first question (what the quotient topology is, and whether the quotient is a
separable complete metric space) is not addressed.
How it is settled: refuted by a concrete counterexample in the proof file: the unit circle traversed
once and twice, with the form `-x₂ dx₁ + x₁ dx₂`, giving integrals `2π` and `4π`.
-/

namespace OMA.S_mo_479591

theorem main : ∃ x y : ℝ → ℝ × ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) x ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y ∧
    (∀ s, x (s + 1) = x s) ∧ (∀ s, y (s + 1) = y s) ∧
    x '' Set.Icc 0 1 = y '' Set.Icc 0 1 ∧
    ∃ P Q : ℝ × ℝ → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Q ∧
      |∫ s in (0:ℝ)..1, (P (x s) * (deriv x s).1 + Q (x s) * (deriv x s).2)| ≠
      |∫ s in (0:ℝ)..1, (P (y s) * (deriv y s).1 + Q (y s) * (deriv y s).2)| := by sorry

end OMA.S_mo_479591
