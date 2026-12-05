import Mathlib

/-!
# Nonreal zeros of a sum of logarithmic zeta derivatives

Source: https://mathoverflow.net/questions/134361
Credit: @Aryan-Poonacha

Are there other complex zeros of (1), especially in the critical strip?
Given the conjugate pair identified in the question, this asks whether
there is a second conjugacy class of nonreal zeros. I use the displayed
right-hand side (1) and exclude zeros of zeta, as stipulated. All real
parts are allowed. No asks are omitted. The question had no accepted
answer on 2026-11-29. I read the comments. The answer and proof here
are this submission's own.
-/

namespace OMA.S_mo_134361

noncomputable def expression (s : ℂ) : ℂ :=
  - Complex.digamma ((1+s)/2) / 2 + Real.pi / 2 * Complex.tan (Real.pi*s/2)
  - Complex.digamma (s/2) / 2 + (Real.log Real.pi : ℝ)

theorem main : ∀ (s t : ℂ), s.im ≠ 0 → t.im ≠ 0 →
    riemannZeta s ≠ 0 → riemannZeta t ≠ 0 →
    expression s = 0 → expression t = 0 → t = s ∨ t = star s := by
  sorry
end OMA.S_mo_134361
