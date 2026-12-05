import Mathlib

/-!
# Generalized Rademacher theorem for fractional derivatives

Source: https://mathoverflow.net/questions/476248
Credit: @Aryan-Poonacha
Suppose that $f$ is $\alpha$ Holder. Is $f$ $\alpha$ differentiable almost everywhere?
No. I read the question and displayed comments on 2026-11-29 UTC.
There was no accepted answer. In reply to Max Lonysa Muller, user479223
(2024-08-05) confirms the displayed Riemann–Liouville operator. For
0 < α < 1 its nonzero gamma factor does not affect existence. The
counterexample and proof are this submission's own.
-/

namespace OMA.S_mo_476248

open MeasureTheory

theorem main :
    ¬ (∀ (α : ℝ), 0 < α → α < 1 → ∀ f : ℝ → ℝ,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ),
        |f x - f y| ≤ C * |x - y| ^ α) →
      ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        DifferentiableAt ℝ
          (fun y : ℝ => ∫ t in (0 : ℝ)..y, f t / (y - t) ^ α) x) := by
  sorry

end OMA.S_mo_476248
