import Mathlib

/-!
# The inner integral with denominator exp(s) − λ diverges

Source: MathOverflow question 300299 (https://mathoverflow.net/questions/300299).
For λ outside any positive-angle sector about the positive real axis and every
real t ≥ 0, the left-hand improper integral fails to converge. Thus the proposed
iterated integral has no value in the usual improper-integral sense.
-/

namespace OMA.S_mo_300299

open Filter
open scoped Topology

noncomputable def integrand (lam : ℂ) (t s : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) / ((Real.exp s : ℂ) - lam)

theorem main :
    ∀ (lam : ℂ) (α : ℝ), 0 < α → α ≤ |lam.arg| →
      ∀ t : ℝ, 0 ≤ t → ¬ ∃ z : ℂ,
        Tendsto (fun a : ℝ ↦ ∫ s in a..0, integrand lam t s) atBot (𝓝 z) := by
  sorry

end OMA.S_mo_300299
