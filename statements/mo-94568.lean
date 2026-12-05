import Mathlib

/-!
# Bounding an integral with a small parameter by log

Source: https://mathoverflow.net/questions/94568
Credit: @lucataco

The question asks for a proof of a bound that Erdős and Yau call a simple estimate in their paper
on the linear Boltzmann equation as the weak coupling limit of a random Schrödinger equation:
for `d ≥ 2`,

  `sup_{z ∈ ℝ^d} sup_{α ∈ ℝ} ∫_{ℝ^d} 1 / |α - |w|^2 + iε| · 1 / [w - z]^{2d} dw ≤ C |log ε|`,

where `[x] = (1 + |x|^2)^{1/2}`. The asker works under the assumption that `ε` is small
(`ε << 1`, so that `1 ≤ |log ε|`).

Status on the page: no answer and no comment.

`main` states: for every `d ≥ 2` there is a constant `C` such that for every `ε` with
`0 < ε ≤ 1/2`, every `z ∈ ℝ^d` and every `α ∈ ℝ`, the integral above is at most `C |log ε|`.
Here `ℝ^d` is `EuclideanSpace ℝ (Fin d)` with Lebesgue measure, `|α - |w|^2 + iε|` is the
modulus of a complex number, and the integral is the Lebesgue integral of a nonnegative function
(`lintegral`), so it is not assigned a default value when it diverges. The constant depends only
on `d`, as the supremum over `z` and `α` requires. The range `ε ≤ 1/2` makes the smallness
assumption of the question precise: the bound cannot hold at `ε = 1`, where `|log ε| = 0`.
Nothing else in the question is left out.
-/

namespace OMA.S_mo_94568

/-- The bracket `[x] = (1 + |x|^2)^{1/2}`. -/
noncomputable def bracket {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2)

theorem main :
    ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∀ (z : EuclideanSpace ℝ (Fin d)) (α : ℝ),
        ∫⁻ w : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (1 / ‖((α - ‖w‖ ^ 2 : ℝ) : ℂ) + (ε : ℂ) * Complex.I‖ *
              (1 / bracket (w - z) ^ (2 * d))) ≤
          ENNReal.ofReal (C * |Real.log ε|) := by
  sorry

end OMA.S_mo_94568
