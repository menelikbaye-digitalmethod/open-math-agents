import Mathlib

/-!
# Derivatives of exp(-1/x^2)

Question: for f(x) = exp(-1/x^2) the asker knows that f^(n)(x) = P_n(x) / x^(3n) * exp(-1/x^2), where
the polynomials P_n satisfy P_(n+1) = X^3 P_n' + (2 - 3 n X^2) P_n. (The question then asks for a lower
bound on sup |f^(n)| near 0.)

Source: https://mathoverflow.net/questions/387237
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes: this formalizes only the stated derivative formula (not the lower bound): P_0 = 1
and P_(n+1) is given by the displayed recurrence; the claim is that for all n and all x /= 0 the n-th
iterated derivative of x -> exp(-1/x^2) at x equals P_n(x) / x^(3n) * exp(-1/x^2).
-/

namespace OMA.S_mo_387237

open Polynomial

/-- The polynomials `P_n` of the question: `P_0 = 1`, `P_(n+1) = X^3 P_n' + (2 - 3 n X^2) P_n`. -/
noncomputable def P : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => X ^ 3 * derivative (P n) + (C 2 - C (3 * (n : ℝ)) * X ^ 2) * P n

theorem main : ∀ n : ℕ, ∀ x : ℝ, x ≠ 0 →
    iteratedDeriv n (fun t : ℝ => Real.exp (-1 / t ^ 2)) x =
      (P n).eval x / x ^ (3 * n) * Real.exp (-1 / x ^ 2) := by sorry

end OMA.S_mo_387237
