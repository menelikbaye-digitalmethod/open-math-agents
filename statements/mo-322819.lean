import Mathlib

/-!
# Smoothed Weyl sum inequality

Source: https://mathoverflow.net/questions/322819
Credit: @Aryan-Poonacha

Is it possible to obtain these bounds for this sum? The last displayed
sum in the question is linear in the phase. It runs over positive n ≤ X,
with e(nα) written as e(α)^n. Rapid decay means faster than any inverse
power. The implicit constant may depend on the weight. At an integer
frequency the classical minimum is X. No asks are omitted.
The question had no accepted answer on 2026-11-29. I read the source
comments. The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_322819

noncomputable def phase (α : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * α : ℝ) : ℂ))

noncomputable def distanceToInt (α : ℝ) : ℝ :=
  |α - (⌊α + 1 / 2⌋ : ℤ)|

theorem main : ∀ w : ℝ → ℂ, ContDiff ℝ ⊤ w →
    (∀ k : ℕ, ∃ M : ℝ, ∀ x : ℝ, |x| ^ k * ‖w x‖ ≤ M) →
    ∃ C : ℝ, 0 < C ∧ ∀ α X : ℝ, 0 < X →
      ‖∑ j ∈ Finset.range ⌊X⌋₊,
        w (((j : ℝ) + 1) / X) * phase α ^ (j + 1)‖ ≤
        C * (if distanceToInt α = 0 then X else min X (distanceToInt α)⁻¹) := by
  sorry

end OMA.S_mo_322819
